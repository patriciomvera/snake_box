import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35638 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277119) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 1053954473460334620) (lf 106113677910173) (lf 106113677910173)) (node (lf 864796144299327662) (lf 114358336749576) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14967070927) (lf 8781559983183671934988) (lf 14967070927) (lf 14967070927))) (node (node (lf 106507) (lf 819738704125280280) (lf 106507) (lf 106507)) (node (lf 15503646887) (lf 112162266251316) (lf 15503646887) (lf 15503646887)) (node (lf 7822338331541218279556) (lf 1103486373316771876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892553) (lf 738678305724858400) (lf 1892553) (lf 1892553))) (node (node (lf 14026940553) (lf 1117002667811340360) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 8412724209487914467392) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 134703462678598) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363537) (lf 7453376409769309945894) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416458905) (lf 7822230218754297856024) (lf 12416458905) (lf 12416458905)) (node (lf 1499191) (lf 126458065109076) (lf 1499191) (lf 1499191)) (node (lf 132505178579089) (lf 101164197281800) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227913) (lf 7453376426261984362564) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773784) (lf 7084369473998944649260) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 1103486371706159116) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709957996704) (lf 828753600967917590) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 112710479126669) (lf 10470088732) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351817) (lf 131953475846196) (lf 1351817) (lf 1351817)) (node (lf 15503777987) (lf 111061815083046) (lf 15503777987) (lf 15503777987)) (node (lf 130307900137643) (lf 7305793446681575456800) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10537345171) (lf 15705260043) (lf 10537345171) (lf 10537345171)) (node (lf 12819226791) (lf 8412670170690432434248) (lf 12819226791) (lf 12819226791)) (node (lf 936861435992506508) (lf 828744803935240200) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 7453367404769078444074) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 7527172385566955733016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651925158) (lf 16107913328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 8191264170624869285896) (lf 1728659) (lf 1728659)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 981901278542725164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1103489670912180246) (lf 14161584323) (lf 14161584323)) (node (lf 23891583012) (lf 7453367393773962166294) (lf 23891583012) (lf 23891583012))) (node (node (lf 1187979) (lf 954862086109429812) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 119860459159628) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101460473106039078920) (lf 1103492971191943216) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175177901) (lf 747687704002871332) (lf 16175177901) (lf 16175177901))) (node (node (lf 810733705035399300) (lf 15301640199) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16174686383) (lf 136352864600136) (lf 16174686383) (lf 16174686383)) (node (lf 14027448519) (lf 7453205256490795139080) (lf 14027448519) (lf 14027448519)) (node (lf 25233924184) (lf 891809489148756016) (lf 25233924184) (lf 25233924184))) (node (node (lf 1302559) (lf 8855392002071987912728) (lf 1302559) (lf 1302559)) (node (lf 106115288703129) (lf 136354743648356) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577519767) (lf 7231844329804901122060) (lf 16577519767) (lf 16577519767)) (lf 3277089))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 136350985551916) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853827) (lf 134702523744288) (lf 117111478853827) (lf 117111478853827)) (node (lf 16577847527) (lf 7453277323980437848090) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140957193) (lf 15704997899) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458404) (lf 1917114) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410282221763) (lf 134706147819630) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317913796782) (lf 7674737337554715590692) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282224791) (lf 16643981323) (lf 12282224791) (lf 12282224791)) (node (lf 12148170899) (lf 125358016593996) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 8191102041038283653128) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952513) (lf 999907981276201030) (lf 17248952513) (lf 17248952513))) (node (node (lf 12819095707) (lf 7084324429206577840156) (lf 12819095707) (lf 12819095707)) (node (lf 102816283967642) (lf 16443621486) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426767385) (lf 882806691430170636) (lf 66526426767385) (lf 66526426767385)) (lf 3522861)))) (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 8412724189696705167388) (lf 123708011454623) (lf 123708011454623)) (node (lf 860289795624386718) (lf 1103464381473275916) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018337) (lf 828750302432985110) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155211) (lf 954846693215076376) (lf 1155211) (lf 1155211)) (node (lf 11879637157) (lf 116560312827956) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167501956) (lf 111061680865316) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711983305) (lf 6494019613846566944800) (lf 16711983305) (lf 16711983305))) (node (node (lf 7674638256168252833928) (lf 1026932871938015243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 1053967670015983680) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920055308) (lf 134704133767248) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507057660081) (lf 7674755353052736733222) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404098780955983101962) (lf 98966247473176) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 170428463505430) (lf 9150666041026793046100) (lf 170428463505430) (lf 170428463505430)) (node (lf 8855446076609906966728) (lf 7674701293364533772296) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3178765) (lf 8781541999571487998020) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 119859251085356) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 1103492968776024076) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 7453250300183650320406) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552835717) (lf 918828887084204043) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515657) (lf 9150449851752004452406) (lf 1515657) (lf 1515657)) (node (lf 44535120453701) (lf 1103512761730449446) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 7453376406470775062560) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14295474323) (lf 1785991) (lf 14295474323) (lf 14295474323)) (node (lf 1450033) (lf 1080983770759037000) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 7674521149379438624776) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 909820589123387434) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1286173) (lf 8412616101106624823320) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 125359358771296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 186922882998340) (lf 8781650052977196253192) (lf 186922882998340) (lf 186922882998340)) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1008926174841929772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1103512760656707606) (lf 15235342531) (lf 15235342531)) (node (lf 15369789637) (lf 8191246163922941165590) (lf 15369789637) (lf 15369789637))) (node (node (lf 1695889) (lf 12080021515) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 128657089052756) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614601) (lf 1103503966308384816) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855504637150434525356) (lf 765702102512386084) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519223940) (lf 1117019160485757030) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16174686381) (lf 8855392030659290234956) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 6272631650169745866760) (lf 14966972619) (lf 14966972619)) (node (lf 17249018103) (lf 882809992917844030) (lf 17249018103) (lf 17249018103))) (node (node (lf 6375612447) (lf 8412724187497681911832) (lf 6375612447) (lf 6375612447)) (node (lf 12953526425) (lf 136355548954736) (lf 12953526425) (lf 12953526425)) (node (lf 135254024700054) (lf 7453223273088327909388) (lf 135254024700054) (lf 135254024700054)) (lf 3211559))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 119859251150900) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 1103490771094913056) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781927) (lf 7453340374375221149722) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214731785) (lf 1523847) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 8855337980866691924032) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509461699) (lf 111063425695806) (lf 129206509461699) (lf 129206509461699)) (node (lf 1076488969238724782) (lf 999889283538681892) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 48930482233367) (lf 8412417942723020161048) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824099) (lf 1117021364139524172) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 7674611221371986198536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3187075) (lf 114361558040656) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 1053941279320604700) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 87970057289736) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410684874907) (lf 101164465717260) (lf 120410684874907) (lf 120410684874907)) (lf 3260721)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 1053967667600064540) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028256) (lf 1103472078054785036) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457315872) (lf 8191075027137100775446) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1155085) (lf 1080947482513244184) (lf 1155085) (lf 1155085)) (node (lf 1450151) (lf 14631206964) (lf 1450151) (lf 1450151)) (node (lf 12027628456416746422278) (lf 1103503965503078436) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040049) (lf 855785095008075808) (lf 2040049) (lf 2040049))) (node (node (lf 1269907) (lf 1080976069815566412) (lf 1269907) (lf 1269907)) (node (lf 7449468967) (lf 9150666030031676768320) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871749) (lf 5903588682303826657288) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419117745) (lf 828759099868315690) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 102815008792731) (lf 128655343943704) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505339063) (lf 15034171488) (lf 135802505339063) (lf 135802505339063)) (node (lf 8855446076609906933904) (lf 7453367386077380771848) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162383) (lf 1071964470836396100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 1053947877464211500) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231053472) (lf 134699570364428) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772475619) (lf 855785094336987158) (lf 15772475619) (lf 15772475619))) (node (node (lf 7527046280383705464964) (lf 128654403534855) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994466657705893576714) (lf 8855464076158700388406) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120453641) (lf 1103490771766001706) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062978719843958954) (lf 909815091565248544) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14295474329) (lf 128657893621771) (lf 14295474329) (lf 14295474329)) (node (lf 62126769446957) (lf 9150593976835685220424) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 7453178234893030866952) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 891813893100847152) (lf 2007221) (lf 2007221))) (node (node (lf 1279039888305635340) (lf 109961363914776) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 136901614297269) (lf 15705309280) (lf 136901614297269) (lf 136901614297269)) (node (lf 14295916741) (lf 6493929530858903093260) (lf 14295916741) (lf 14295916741)) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 9150593961442522431532) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 111061009776666) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 999881586957287446) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302663) (lf 1116992772206690358) (lf 1302663) (lf 1302663)) (node (lf 8633913991695816810634) (lf 1786042) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936859236700815496) (lf 13154844740) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1648379043718479918) (lf 792723700276658212) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 84022336846697872777953286) (lf 136355146424440) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460881) (lf 1080983771027472460) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 7453223270889304653832) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 1071961177267748926) (lf 2105589) (lf 2105589))) (node (node (lf 4228112407) (lf 123155503644696) (lf 4228112407) (lf 4228112407)) (node (lf 9150449853405433594008) (lf 16443031590) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 66526963769429) (lf 828755799320117260) (lf 66526963769429) (lf 66526963769429)) (lf 3162411))) (node (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 10847144912192639614982) (lf 9150449850652492824628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377215173) (lf 134700912541728) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 7674755346455666966554) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 1080969472745799744) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 9150503900445091135552) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 1103492972534120516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317723713584) (lf 882806693175001126) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1261056276323049480) (lf 7084324427007554584600) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 20669964324) (lf 136353133035596) (lf 20669964324) (lf 20669964324)) (node (lf 132505178595533) (lf 7305703361494888349704) (lf 132505178595533) (lf 132505178595533)) (node (lf 3318163) (lf 7453367415764194721854) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 12483526684) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691405495) (lf 134702523547656) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410617757850) (lf 7453367388276404027404) (lf 120410617757850) (lf 120410617757850)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 131951865233436) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389089) (lf 1103478675124649996) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 828752501456273430) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555403) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 9150611980239078457396) (lf 11879620745) (lf 11879620745)) (node (lf 13490512067) (lf 1103486373450989606) (lf 13490512067) (lf 13490512067)) (node (lf 131407546245347) (lf 936849888300892192) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 12013723795) (lf 1026937272333533268) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 8265060189303468556360) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 7453115184498247565320) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 909828291207708714) (lf 2007251) (lf 2007251))) (node (node (lf 120409073885339) (lf 1053947876122034200) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 15302606948) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916739) (lf 7674737322161552801800) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 999910174259609674) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 9150485875051465343020) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 1103472078725873686) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 101165136805910) (lf 15772442787) (lf 15772442787))) (node (node (lf 647179) (lf 11543085063) (lf 647179) (lf 647179)) (node (lf 96218878664867) (lf 9150666024534118629430) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933166948361) (lf 134702523875376) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726093) (lf 999887084515426336) (lf 15906726093) (lf 15906726093))) (node (node (lf 12147990661) (lf 15033524320) (lf 12147990661) (lf 12147990661)) (node (lf 11879702701) (lf 1117021363871088712) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 6272613635771236352008) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 7305793455477668479024) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397517) (lf 112160387203096) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639129) (lf 1080992568731107428) (lf 12416639129) (lf 12416639129)) (node (lf 14161600663) (lf 6272586616372495335436) (lf 14161600663) (lf 14161600663)) (lf 3522845))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 126455380754476) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 91270202834976) (lf 55531042054213) (lf 55531042054213)) (node (lf 196819494158374) (lf 7453223280784909303834) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 1695903) (lf 109963646132296) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 128658162794596) (lf 26941055131685) (lf 26941055131685)) (node (lf 1486230763019452426) (lf 13960151120) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 132507192090799) (lf 7453340379872779288612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268893331) (lf 1917067) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320592) (lf 9150593979034708475980) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750412361) (lf 7305658325498614562824) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249018097) (lf 107764488273988) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805829783) (lf 1117021360649863192) (lf 10805829783) (lf 10805829783)) (node (lf 102816351084699) (lf 16443277380) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865689) (lf 7453277316283856453644) (lf 66526426865689) (lf 66526426865689)) (lf 3309867))) (node (node (node (lf 13490069641) (lf 100064618266635) (lf 13490069641) (lf 13490069641)) (node (lf 12282290339) (lf 9150485879449511854132) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289221) (lf 1103473179177041956) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023753) (lf 6125057710773940551712) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879456909) (lf 954873081225707592) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907620) (lf 116561118134336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 13154058308) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 7453340380972290916390) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929289) (lf 1053936881005592600) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622771) (lf 9150593983432754987092) (lf 12416622771) (lf 12416622771)) (node (lf 132505178579145) (lf 882806691161735176) (lf 132505178579145) (lf 132505178579145)) (node (lf 3514795) (lf 8191246185913173721150) (lf 3514795) (lf 3514795))) (node (node (lf 87045020344130017658339344) (lf 105563585773596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691372703) (lf 108860778528776) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195727) (lf 891789697939456012) (lf 123710025195727) (lf 123710025195727)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 9150503880653881835548) (lf 123705863954589) (lf 123705863954589)) (node (lf 864796144299327646) (lf 134699301928968) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967070879) (lf 936825694213242892) (lf 14967070879) (lf 14967070879))) (node (node (lf 221195) (lf 102264783069208) (lf 221195) (lf 221195)) (node (lf 127005338427555) (lf 981901279079596084) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412634141899923931268) (lf 1103489671851704356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081637) (lf 6272640670563140157472) (lf 16712081637) (lf 16712081637))) (node (node (lf 11879587985) (lf 1117002668079775816) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 1053965470992695360) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 1103503967784779846) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 141303419363505) (lf 7674737338654227218470) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715631349897) (lf 981883685014241304) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 1080992567657365588) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353737) (lf 1071957875511640072) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260681) (lf 7674737355146901635140) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 981884785868062764) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 1103489670241091596) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589668512) (lf 7453232285785140805654) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 112711552868493) (lf 10469212171) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589961) (lf 136351522422836) (lf 12416589961) (lf 12416589961)) (node (lf 15503843527) (lf 1103496269055787046) (lf 15503843527) (lf 15503843527)) (node (lf 131407411962059) (lf 7453367399271520305184) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12147957907) (lf 131956025982987) (lf 12147957907) (lf 12147957907)) (node (lf 16040452263) (lf 1053958874459701320) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027697804) (lf 7231799291609604079624) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859795) (lf 882798991359115306) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 7822320290746845429784) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925142) (lf 16644784248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569923) (lf 8781559980984648679432) (lf 14698569923) (lf 14698569923)) (lf 3293463))) (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 1351717) (lf 8265096202707324796972) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 1103496267982045206) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 882787996242837526) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1187975) (lf 1026919680147488820) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 128656552181836) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 111062486171696) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 828755800930730020) (lf 15906676941) (lf 15906676941))) (node (node (lf 954848893111255172) (lf 15301927012) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132504104607919) (lf 8265096220299510841420) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966989007) (lf 7674566185375712411656) (lf 14966989007) (lf 14966989007)) (node (lf 3080313) (lf 8191246178216592326704) (lf 3080313) (lf 3080313))) (node (node (lf 2214846491) (lf 9150539907251877609496) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 136354877866086) (lf 136902151184565) (lf 136902151184565)) (node (lf 135254830104774) (lf 7305631306099873546252) (lf 135254830104774) (lf 135254830104774)) (lf 3195173))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 8412535051706494795828) (lf 15369281669) (lf 15369281669)) (node (lf 125907571876035) (lf 12349341728) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911047) (lf 909828290133966874) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214731789) (lf 131953878499339) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458380) (lf 16107651184) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129206375243971) (lf 1103489673596534846) (lf 129206375243971) (lf 129206375243971)) (node (lf 8855513644349823500462) (lf 891802892078989348) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6715326495144419672198) (lf 16644137080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550856883) (lf 1053968770332934220) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395921) (lf 6494019600652427411464) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248821441) (lf 1071965575314260038) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 8264916049926136627228) (lf 14966579355) (lf 14966579355)) (node (lf 855786745484361882) (lf 1103458883646619656) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 891813890684928012) (lf 122610245066955) (lf 122610245066955)) (lf 3178801)))) (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 88521223381137) (lf 1053965468576776220) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581121) (lf 84671790792716) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 7305631311597431685142) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1269899) (lf 1008889888475185176) (lf 1269899) (lf 1269899)) (node (lf 11208532105) (lf 1008926175378800692) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 1103496268921569316) (lf 1630279) (lf 1630279)) (node (lf 2040037) (lf 7453250305681208459296) (lf 2040037) (lf 2040037))) (node (node (lf 1204243) (lf 1026932874555457612) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 9150611986836148224064) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 13959364688) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248952529) (lf 8191264187117543702566) (lf 17248952529) (lf 17248952529))) (node (node (lf 10404098780955983101962) (lf 7084369463003828371480) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015777091763) (lf 131955623329876) (lf 105015777091763) (lf 105015777091763)) (node (lf 8265082710607389065360) (lf 855758701897170952) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195149) (lf 909834882774548548) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 128655344107564) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 111060070252556) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772459235) (lf 828759098526138390) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552966797) (lf 119858310512651) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099600830600) (lf 9150503894947532996662) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964805) (lf 1103478677137915946) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690250) (lf 7674737335355692335136) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14295670931) (lf 1785867) (lf 14295670931) (lf 14295670931)) (node (lf 35737416622125) (lf 14631370824) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465227) (lf 675614716802023432) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 8191264189316566958122) (lf 2040053) (lf 2040053))) (node (node (lf 18143888236557) (lf 1053952274168610840) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719541) (lf 126458870415456) (lf 106115288719541) (lf 106115288719541)) (node (lf 22817734741) (lf 6051207673089068548108) (lf 22817734741) (lf 22817734741)) (lf 3244315))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 128657491591212) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161633475) (lf 93468823470106) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 7674755344256643710998) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302667) (lf 12080734260) (lf 1302667) (lf 1302667)) (node (lf 129205167022243) (lf 14228602964) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027399365) (lf 1103512762401538096) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 8191120070829955956772) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519273092) (lf 15436144742) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 106114751766673) (lf 9150539935839179931724) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 6493992579054663139336) (lf 16040714443) (lf 16040714443)) (node (lf 141303956299961) (lf 891817192172601406) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2080595991) (lf 1053965468308340760) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 16442785800) (lf 16711688377) (lf 16711688377)) (node (lf 135254830006422) (lf 738667310608580620) (lf 135254830006422) (lf 135254830006422)) (lf 3227943))) (node (node (node (lf 9740205138888510980100) (lf 3473785) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 12483723316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1103492970118201376) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 7305793443383040573466) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473609) (lf 1523723) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577771) (lf 109964048269376) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314800843) (lf 134702925807678) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 7453250308979743342630) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346057) (lf 1053928084912439320) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824083) (lf 15705145420) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 765686709349597192) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195139) (lf 122058139484248) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 98966515908636) (lf 1318945) (lf 1318945)) (node (lf 11732417495893667069982) (lf 1103472077786349576) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244874) (lf 1071957875780075532) (lf 122060489244874) (lf 122060489244874)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 9150611967044938924060) (lf 123705863938193) (lf 123705863938193)) (node (lf 1441187619047604256) (lf 90169349013516) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 6125057705276382412822) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 42334217805837) (lf 1116976279532273688) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515687) (lf 1053965470187388980) (lf 1515687) (lf 1515687)) (node (lf 98531217785703672605851654) (lf 1103512761596231716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974473) (lf 882806692772347936) (lf 1974473) (lf 1974473))) (node (node (lf 1466515) (lf 1117004867103031372) (lf 1466515) (lf 1466515)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107209818288) (lf 7453277332776530870314) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120407194837147) (lf 1116994972370796568) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 128658163056740) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609772716176) (lf 7674728314962298044424) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3211535) (lf 936857580050448454) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 105564659515436) (lf 12013838499) (lf 12013838499)) (node (lf 1153027619828400288) (lf 1103503963892465676) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007363) (lf 891813891356016662) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980976582794) (lf 128654403534859) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1342097980676988938) (lf 9150611981338590085174) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 48933166964745) (lf 1103492970789290026) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 8191264183819008819232) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12147957893) (lf 1117015862219309152) (lf 12147957893) (lf 12147957893)) (node (lf 11215908654132681342992) (lf 123158724870216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 7674539163777948139528) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 909828291610361904) (lf 16712130791) (lf 16712130791))) (node (node (lf 156132597514252) (lf 8265060162915189489688) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953526455) (lf 9150666047623862812768) (lf 12953526455) (lf 12953526455)) (node (lf 134154714497220) (lf 828744804203675660) (lf 134154714497220) (lf 134154714497220)) (lf 3440925))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 123156845821996) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336097181763) (lf 134700509888538) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892455) (lf 7453205266386399789082) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 12214255623) (lf 1433735) (lf 1433735)) (node (lf 8633913990596238000266) (lf 128657894359136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 134703463465030) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 855785095276511268) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10256524826167014998022) (lf 136355146457208) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174817457) (lf 14631403596) (lf 16174817457) (lf 16174817457)) (node (lf 1712209) (lf 738665111585325064) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 891820490707484740) (lf 2105581) (lf 2105581))) (node (node (lf 6375596055) (lf 1053967667331629080) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276715) (lf 16443113520) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332377) (lf 7453250294686092181516) (lf 53332287332377) (lf 53332287332377)) (lf 3195179))) (node (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912193109417990) (lf 105565196386356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111478853765) (lf 10738139168) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805189808295) (lf 909811793030365210) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 1116998269764829248) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577741) (lf 112163071557696) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478226456714) (lf 1103496271069052996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 202317723467824) (lf 891813892429758502) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10805780631) (lf 7379472332187444281368) (lf 10805780631) (lf 10805780631)) (node (lf 2523189) (lf 14631469140) (lf 2523189) (lf 2523189)) (node (lf 123709085573321) (lf 7453277314084833198088) (lf 123709085573321) (lf 123709085573321)) (node (lf 3350935) (lf 7453376422963449479230) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 8412580074508629049372) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405487) (lf 1103486371437723656) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 882782498684698636) (lf 1826911) (lf 1826911)) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 136349911810076) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744825) (lf 96766418878476) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490593) (lf 7453223278585886048278) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 95117487743109) (lf 128653329661963) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450149) (lf 125356405981236) (lf 1450149) (lf 1450149)) (node (lf 13893181639) (lf 1103489671985922086) (lf 13893181639) (lf 13893181639)) (node (lf 131407546245323) (lf 101165807894560) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 9150503904843137646664) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 7674476113383164837896) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 101166478983210) (lf 2007219) (lf 2007219))) (node (node (lf 120407194820755) (lf 8855301930079440338968) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322647) (lf 131957100593264) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 891787498916200456) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 1071967769371279434) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 1103473178237517846) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 1071957876451164182) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647199) (lf 11543830572) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 12886425664) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852041) (lf 1103486374122078256) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 828753601907441700) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295474309) (lf 128658162089995) (lf 14295474309) (lf 14295474309)) (node (lf 106114751783085) (lf 15705112648) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 828750301493461000) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7674728336952530599984) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361549) (lf 8265096191712208519192) (lf 10537361549) (lf 10537361549)) (node (lf 16711622839) (lf 15705342052) (lf 16711622839) (lf 16711622839)) (node (lf 16577716423) (lf 7453178237092054122508) (lf 16577716423) (lf 16577716423)) (lf 3178785))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 1117021361992040492) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1103475377931894816) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 7453232287984164061210) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695919) (lf 116560715898964) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 1117018064396681316) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 16443179096) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994831) (lf 7453367401470543560740) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10671562903) (lf 16107233392) (lf 10671562903) (lf 10671562903)) (node (lf 12282405043) (lf 123158993305676) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434569) (lf 7453232278088559411208) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018081) (lf 1071964475802632260) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819112095) (lf 15704719384) (lf 12819112095) (lf 12819112095)) (node (lf 104466155454634) (lf 16443375696) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769417) (lf 7674638245168773726220) (lf 66526963769417) (lf 66526963769417)) (lf 3391789))) (node (node (node (lf 13490135177) (lf 105562176487435) (lf 13490135177) (lf 13490135177)) (node (lf 15503515811) (lf 109963242962996) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311429) (lf 1103475378200330276) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 6272631663363885400096) (lf 1892581) (lf 1892581))) (node (node (lf 14026940557) (lf 1026930675532202056) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693907596) (lf 128657491755072) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388921925) (lf 1103503967650562116) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248952559) (lf 7305793449980110340134) (lf 17248952559) (lf 17248952559))) (node (node (lf 101715631349911) (lf 9150359763266782461976) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170917) (lf 123159530176596) (lf 12148170917) (lf 12148170917)) (node (lf 114912724066449) (lf 891813890416492552) (lf 114912724066449) (lf 114912724066449)) (node (lf 3547567) (lf 7674755366246876266558) (lf 3547567) (lf 3547567))) (node (node (lf 87046200935750735069642768) (lf 8265042150715703230492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309487) (lf 1103492968507588616) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195679) (lf 7674755338759085572108) (lf 123710025195679) (lf 123710025195679)) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3326271) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 1053958871506911260) (lf 106113677910169) (lf 106113677910169)) (node (lf 864796144299262110) (lf 1103503963624030216) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708908190) (lf 999876089399148556) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 352267) (lf 900803497418096664) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 8265096207105371308084) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670170696942895236) (lf 1103490771363348516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175112393) (lf 7453232291282698944544) (lf 16175112393) (lf 16175112393))) (node (node (lf 14027071633) (lf 13422878792) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 9150593972437638709312) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104460) (lf 114362765934666) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507191877809) (lf 891803991590617126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 828750302635278472) (lf 8264952076524132401176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1396149973036613654) (lf 1117021364676395092) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 123709085524113) (lf 7305766411889671651336) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293449) (lf 891820484265033796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3244363) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624741008) (lf 9150404810258172526636) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197695665) (lf 107761535320076) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564843680) (lf 8781397859094644441110) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 95118293049477) (lf 810742499986800684) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515697) (lf 128655344189494) (lf 1515697) (lf 1515697)) (node (lf 8486430125394151096454) (lf 134701315194918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962027) (lf 7674728328156437577760) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14295441555) (lf 136354072682616) (lf 14295441555) (lf 14295441555)) (node (lf 16040583343) (lf 9150539933640156676168) (lf 16040583343) (lf 16040583343)) (node (lf 1062962225558880396) (lf 7305586267904576503816) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 891806190613872682) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 981894680130682904) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076626847213796245654) (lf 1053967672163467360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569875) (lf 936823495189987336) (lf 14698569875) (lf 14698569875)) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 9150539918246993887276) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 134700241453078) (lf 13624729795) (lf 13624729795)) (node (lf 195719848296484) (lf 7674737329858134196246) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1302673) (lf 1116991672695062580) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 13691732044) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490512069) (lf 1103496269726875696) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 7231889378995314442276) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087519273106) (lf 15301640203) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953460909) (lf 8486457149184428113996) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 720650713075810312) (lf 16040730831) (lf 16040730831)) (node (lf 25233924184) (lf 936845485422542896) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214846487) (lf 116558433779736) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 16108044400) (lf 12416622745) (lf 12416622745)) (node (lf 122059885166742) (lf 7453205258689818394636) (lf 122059885166742) (lf 122059885166742)) (lf 3227941))) (node (node (node (lf 40133852209157) (lf 3408249) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 1103486373048336416) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911015) (lf 936849887898239002) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 136351925231736) (lf 3288473613) (lf 3288473613)) (node (lf 1351104630041640972) (lf 16644522104) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314784459) (lf 1103490773108179006) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080995317913600174) (lf 7674755351953225105444) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 126457528238156) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 7231889363602151653384) (lf 62128917192777) (lf 62128917192777)) (node (lf 1157561459784024256) (lf 936859785516154954) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12819095703) (lf 1053936881274028060) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 1103464381204840456) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 909828289194442764) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 106113677893785) (lf 9150593952646429409308) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356162593) (lf 1103469879031496716) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 7453205264187376533526) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1400971) (lf 128653062103064) (lf 1400971) (lf 1400971)) (node (lf 1368229) (lf 128657491656756) (lf 1368229) (lf 1368229)) (node (lf 43435608825923) (lf 114360215797796) (lf 43435608825923) (lf 43435608825923)) (node (lf 1876169) (lf 7453277327278972731424) (lf 1876169) (lf 1876169))) (node (node (lf 1812127763) (lf 128656551280647) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 125357211287616) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323595) (lf 134705073340504) (lf 130306155323595) (lf 130306155323595)) (node (lf 17248952497) (lf 936839987864404006) (lf 17248952497) (lf 17248952497))) (node (node (lf 1270031589472165898) (lf 9150404799263056248856) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 101717107957911) (lf 136353669906516) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855378520966094717072) (lf 8191210127429340741640) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3244301) (lf 936856480538820676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 12483657772) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119024) (lf 1103496267310956556) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 7453277321781414592534) (lf 15369789635) (lf 15369789635))) (node (node (lf 6346382602072256233604) (lf 1008900880973791243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 8412670160794827784246) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 12349423658) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690218) (lf 891800693055733792) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10537345157) (lf 1785995) (lf 10537345157) (lf 10537345157)) (node (lf 62126769446959) (lf 8412724213885960978504) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 8191029983444245594120) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 855785096081817648) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305635340) (lf 8855337958876459368472) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12416639157) (lf 1080992568462671968) (lf 12416639157) (lf 12416639157)) (node (lf 22817710148) (lf 6124994649384040972300) (lf 22817710148) (lf 22817710148)) (lf 3277083))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (node (lf 11611185315) (lf 14631141420) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 1103486372645683226) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 909809594007109654) (lf 15906676933) (lf 15906676933))) (node (node (lf 1433739) (lf 954863185621057590) (lf 1433739) (lf 1433739)) (node (lf 6862972516324592599178) (lf 123159933567072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490495625) (lf 134702926594110) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897071) (lf 7231916400593078714404) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 131957099913328) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 116561923440716) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972615) (lf 7231862342004387381256) (lf 14966972615) (lf 14966972615)) (node (lf 17249018041) (lf 909831590682116158) (lf 17249018041) (lf 17249018041))) (node (node (lf 4228112411) (lf 8855446045267516456984) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184537) (lf 16442982432) (lf 136902151184537) (lf 136902151184537)) (node (lf 1108007568218308758) (lf 828753600296828940) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260711))) (node (node (node (lf 9740205143286557491204) (lf 3506553) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 8412580087702768582708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840344261) (lf 111061412429856) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008828350631) (lf 7674737332057157451802) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957257) (lf 1523851) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 8412634137495366893632) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314768067) (lf 1103512763341062206) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 828759099599880230) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48930482233353) (lf 9150287705672744402968) (lf 48930482233353) (lf 48930482233353)) (node (lf 6863008549520194945170) (lf 9150666036628746534988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 8191120055436793167880) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227907) (lf 130854232637528) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293663) (lf 9150404801462079504412) (lf 53330676293663) (lf 53330676293663)) (node (lf 1432179870104141854) (lf 1103473177297993736) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 122060489244826) (lf 7453340366678639755276) (lf 122060489244826) (lf 122060489244826)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 125354795368476) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926222913568) (lf 1103473177566429196) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401054597152) (lf 6272631657866327261206) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 80999653353768227677749252) (lf 10201653272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368201) (lf 9150593965840568942644) (lf 1368201) (lf 1368201)) (node (lf 12027736542807803314182) (lf 1103478676869480486) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2040009) (lf 891813892027105312) (lf 2040009) (lf 2040009))) (node (node (lf 1728659) (lf 13690830859) (lf 1728659) (lf 1728659)) (node (lf 11879702699) (lf 7822338331533634011208) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871693) (lf 7231754255613330292744) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023669) (lf 792726998811541546) (lf 2023669) (lf 2023669))) (node (node (lf 102814874558611) (lf 12483493912) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 1080989269525135460) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745107) (lf 882780299661443080) (lf 1745107) (lf 1745107)) (node (lf 3244303) (lf 8191291226307494019142) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3391829) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 1103512759985618956) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 909828289865531414) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980775231620) (lf 1080958476085461003) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1342096881098178570) (lf 125356540198966) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 48933703852101) (lf 111062083518506) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177963) (lf 8781559994178788212768) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295441541) (lf 15033491552) (lf 14295441541) (lf 14295441541)) (node (lf 11216124826914795126800) (lf 9150611991234194735176) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989323) (lf 693629115311538184) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 101166881636400) (lf 2040055) (lf 2040055))) (node (node (lf 156132798865420) (lf 1053954473191899160) (lf 156132798865420) (lf 156132798865420)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967005383) (lf 7453160222693544607756) (lf 14967005383) (lf 14967005383)) (lf 3473693))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 1053967668673806380) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 1103472079396962336) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 8191075029336124031002) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 12214919222) (lf 1695879) (lf 1695879)) (node (lf 8633913991695749628042) (lf 1117015865373425760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175202411205714526218) (lf 134703731900490) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507192090855) (lf 909828290805055524) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10256632915856673923078) (lf 1917063) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16174686353) (lf 8412724216084984234060) (lf 16174686353) (lf 16174686353)) (node (lf 44535523156041) (lf 828753600028393480) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007277) (lf 909834889216999492) (lf 2007277) (lf 2007277))) (node (node (lf 6375858207) (lf 9150611964845915668504) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276699) (lf 2007224) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 765688908372852748) (lf 66526426865737) (lf 66526426865737)) (lf 3244331))) (node (node (node (lf 13490004101) (lf 3416479) (lf 13490004101) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 7822320306140008218676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 1103503965234642976) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 8191264180520473935898) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 12886007872) (lf 9731940489) (lf 9731940489)) (node (lf 130303739076749) (lf 1053958873922830400) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634058123378647646346) (lf 114362363281476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194349) (lf 909828290939273254) (lf 16175194349) (lf 16175194349))) (node (node (lf 10268893321) (lf 7822194189957278826520) (lf 10268893321) (lf 10268893321)) (node (lf 20669964324) (lf 8412724220483030745172) (lf 20669964324) (lf 20669964324)) (node (lf 132506252353743) (lf 7674638242969750470664) (lf 132506252353743) (lf 132506252353743)) (node (lf 3449251) (lf 7674737351848366751806) (lf 3449251) (lf 3449251))) (node (node (lf 53328528744465) (lf 1053947876390469660) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691405471) (lf 1103489669972656136) (lf 106115691405471) (lf 106115691405471)) (node (lf 192420910841886) (lf 7453376395475658784780) (lf 192420910841886) (lf 192420910841886)) (lf 3506485)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 7084274890716363292816) (lf 981883686356418604) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691323553) (lf 134702523580428) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345375905) (lf 738672808166719510) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112709673787525) (lf 1080949679992307723) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416491657) (lf 1117021362528911412) (lf 12416491657) (lf 12416491657)) (node (lf 15503794375) (lf 1103490771497566246) (lf 15503794375) (lf 15503794375)) (node (lf 131407546245291) (lf 1071957877122252832) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 112163608428616) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 630578720528236552) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 7453340383171314171946) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 9150449835259330035736) (lf 120409073901723) (lf 120409073901723)) (node (lf 135801968320663) (lf 136355147104376) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794259) (lf 7674755336560062316552) (lf 1794259) (lf 1794259)) (node (lf 3162391) (lf 999913472794493008) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 7822338316140471222316) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1103478675795738646) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7453340372176197894166) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 11543085067) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 13423296584) (lf 129204361732267) (lf 129204361732267)) (node (lf 12101460473106039095364) (lf 1103489672657010736) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175177957) (lf 7231871364596804927524) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295670941) (lf 1080989262411497483) (lf 14295670941) (lf 14295670941)) (node (lf 132503030849709) (lf 9150666034429723279432) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862223) (lf 7231844327605877866504) (lf 7449862223) (lf 7449862223)) (node (lf 2023607) (lf 882802289893998640) (lf 2023607) (lf 2023607))) (node (node (lf 10805813389) (lf 8412670144302153367576) (lf 10805813389) (lf 10805813389)) (node (lf 136901614297241) (lf 9150666049822886068324) (lf 136901614297241) (lf 136901614297241)) (node (lf 14966907031) (lf 7674539165976971395084) (lf 14966907031) (lf 14966907031)) (lf 3211553))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 15704883244) (lf 15369347237) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 1103478676466827296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007367) (lf 7453250302382673575962) (lf 15504007367) (lf 15504007367))) (node (node (lf 7600842271574581133446) (lf 14631256203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 15302344804) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 1507416) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994799) (lf 882795692824231972) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12282175639) (lf 16107044875) (lf 12282175639) (lf 12282175639)) (node (lf 12550840499) (lf 1053967670821290060) (lf 12550840499) (lf 12550840499)) (node (lf 53331750395977) (lf 7674593206973476683784) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018049) (lf 936857586492899398) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966595743) (lf 131951596797976) (lf 14966595743) (lf 14966595743)) (node (lf 104466155454618) (lf 2007128) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287234073) (lf 792710506137124876) (lf 53332287234073) (lf 53332287234073)) (lf 3440941))) (node (node (node (lf 7379382255801213173892) (lf 1105931) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282355879) (lf 7822338320538517733428) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182341) (lf 1103478676735262756) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974503) (lf 6493992592248802672672) (lf 1974503) (lf 1974503))) (node (node (lf 10805715081) (lf 128656283328584) (lf 10805715081) (lf 10805715081)) (node (lf 1062944631225090188) (lf 1080983770222166080) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921869) (lf 1103512763743715396) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194321) (lf 7674728331454972461094) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715094462601) (lf 94568200896536) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622757) (lf 9150611997831264501844) (lf 12416622757) (lf 12416622757)) (node (lf 132506252353741) (lf 909828288926007304) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178761) (lf 909831584239665214) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972919787536) (lf 9150485866255372320796) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 105015911309471) (lf 111059801817096) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321423) (lf 909804096448970764) (lf 15101321423) (lf 15101321423)) (lf 3162431))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 123705863954585) (lf 116558702215196) (lf 123705863954585) (lf 123705863954585)) (node (lf 864796144030826654) (lf 1103512759717183496) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 7453178242589612261398) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 954846692946640920) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 9150539922645040398388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 1103492970386636836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974501) (lf 747685504979615776) (lf 1974501) (lf 1974501))) (node (node (lf 14027202705) (lf 13422911560) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (node (lf 1495237412451287052) (lf 134703731114058) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177937) (lf 8191246172719034187814) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269787) (lf 8412526029114077249560) (lf 1269787) (lf 1269787)) (node (lf 170428463505446) (lf 15705210964) (lf 170428463505446) (lf 170428463505446)) (node (lf 132506252353681) (lf 7453340364479616499720) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326217) (lf 8191246189211708604484) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3293515) (lf 1335435) (lf 1335435)) (node (lf 8265006124671490523280) (lf 100067101294636) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197695649) (lf 1103490769752735756) (lf 141300197695649) (lf 141300197695649)) (node (lf 140752589553824) (lf 6494019608349008805910) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 112710479093893) (lf 102266124468235) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450121) (lf 12483739702) (lf 1450121) (lf 1450121)) (node (lf 1646665) (lf 1103503965637296166) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 882793493800976416) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12147990675) (lf 136354072715384) (lf 12147990675) (lf 12147990675)) (node (lf 8781505959783715651750) (lf 116561655005256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027648652) (lf 7453160220494521352200) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1728691) (lf 7674755355251759988778) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539877081226) (lf 8265042148516679974936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651826838) (lf 9150612004428334268512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 1071931485487562760) (lf 1744981) (lf 1744981)) (lf 3162395))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 10773132750418740527108) (lf 116559775957036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 1103503964563554326) (lf 14161600707) (lf 14161600707)) (node (lf 195719848296484) (lf 891795195497594902) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433745) (lf 12080701492) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 119860996030548) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027399367) (lf 134701986283568) (lf 14027399367) (lf 14027399367)) (node (lf 15906480301) (lf 7453250307880231714852) (lf 15906480301) (lf 15906480301))) (node (node (lf 954862087250788484) (lf 15301959780) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11879686289) (lf 1053958874728136780) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 6125057697579801018376) (lf 13893198023) (lf 13893198023)) (node (lf 25233924184) (lf 999895880608448560) (lf 25233924184) (lf 25233924184))) (node (node (lf 4228128799) (lf 14630977560) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 16644915320) (lf 16711622837) (lf 16711622837)) (node (lf 135254830104726) (lf 720652912099065868) (lf 135254830104726) (lf 135254830104726)) (lf 3162407))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 864793395116638260) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 1103489671583268896) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577781959) (lf 101165405241370) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 1523719) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 1053952276852965440) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416439491) (lf 1103492972131467326) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317645164718) (lf 909817290588504100) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143619768329) (lf 7379400274593406222360) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388627) (lf 1080992567120494668) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 7453250292487068925960) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162371) (lf 111063023157322) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 94568469331996) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 1103469878763061256) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 936849886958714892) (lf 122610245001371) (lf 122610245001371)) (lf 3244337)))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 123705863938201) (lf 123155772080156) (lf 123705863938201) (lf 123705863938201)) (node (lf 175926223028272) (lf 87970325725196) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 720658409657204758) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1663115) (lf 128653062135832) (lf 1663115) (lf 1663115)) (node (lf 11879637129) (lf 1080983769416859700) (lf 11879637129) (lf 11879637129)) (node (lf 56630151028807) (lf 134701180977188) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081609) (lf 792721501253402656) (lf 16712081609) (lf 16712081609))) (node (node (lf 1237139) (lf 128656551280651) (lf 1237139) (lf 1237139)) (node (lf 4228243495) (lf 15705047104) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 134706147213400) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 999890383050309670) (lf 16174948529) (lf 16174948529))) (node (node (lf 1270031589404983306) (lf 954865385785163800) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015777091735) (lf 128657894621280) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966672) (lf 7305793433487435923464) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293453) (lf 999906875724726340) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3539277) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 8265006130714777223212) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231119008) (lf 114358605185036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369789603) (lf 792716003695263766) (lf 15369789603) (lf 15369789603))) (node (node (lf 7526974222789667537028) (lf 1026915282369413164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994466657705893576714) (lf 9150593966940080570422) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933703852103) (lf 1103489672254357546) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458493610) (lf 7674755349754201849888) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12147990681) (lf 1026943867054456843) (lf 12147990681) (lf 12147990681)) (node (lf 35737416605713) (lf 1053965471529566280) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376005711) (lf 7305604282303086018568) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 882806693846089776) (lf 2007253) (lf 2007253))) (node (node (lf 156132798865434) (lf 9150485864056349065240) (lf 156132798865434) (lf 156132798865434)) (node (lf 101717107974297) (lf 1117021365481701472) (lf 101717107974297) (lf 101717107974297)) (node (lf 186922882998340) (lf 6272568601973985820684) (lf 186922882998340) (lf 186922882998340)) (lf 3293467))) (node (node (node (lf 1613957) (lf 3506533) (lf 1613957) (lf 1613957)) (node (lf 12148056227) (lf 1053965469650518060) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 1103492969715548186) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 936831191771381782) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 1695883) (lf 1695883)) (node (lf 8633859947400709554314) (lf 15705260218) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 134703329247300) (lf 14027399305) (lf 14027399305)) (node (lf 13503521126143398363182) (lf 7453277329477995986980) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 30238650343447) (lf 131957099724811) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833297) (lf 128657491853388) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714439) (lf 7305649318299359805448) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315284664) (lf 104465953390654) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6375596059) (lf 9150593950447406153752) (lf 6375596059) (lf 6375596059)) (node (lf 16711622809) (lf 16443015204) (lf 16711622809) (lf 16711622809)) (node (lf 53332287332425) (lf 7453232280287582666764) (lf 53332287332425) (lf 53332287332425)) (lf 3309863))) (node (node (node (lf 9740205143287027277830) (lf 3539321) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 1053947878001082420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 1103496268653133856) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941383) (lf 891797394520850458) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288604689) (lf 128655745875979) (lf 3288604689) (lf 3288604689)) (node (lf 130303739125901) (lf 1053954475876253760) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043708269824413548682) (lf 1103490773510832196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317723713616) (lf 7453277330577507614758) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1261056276323049494) (lf 85772107743256) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 7231916385199915925512) (lf 123709085573325) (lf 123709085573325)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732825) (lf 1116994972639232028) (lf 35736342732825) (lf 35736342732825)) (node (lf 1432179319744348190) (lf 1103478674856214536) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122060489179290) (lf 7305793435686459179020) (lf 122060489179290) (lf 122060489179290)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 15704752156) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691389105) (lf 93467883945996) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 6493992586751244533782) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000833945388945089052676) (lf 774704900767711243) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 123157382692916) (lf 12416589989) (lf 12416589989)) (node (lf 12027736546106338197510) (lf 12349390886) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664420122824) (lf 909828290536620064) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10403111059) (lf 119860995194891) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 981896882375196744) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323589) (lf 7305541231908302716936) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 891813892698193962) (lf 2007267) (lf 2007267))) (node (node (lf 120407060603027) (lf 8412580072309605793816) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 1117018066544164964) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698586323) (lf 8191237149027105013768) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 999907975236354118) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 8265042159511796252716) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1103469879702585366) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 936849887629803542) (lf 15772442819) (lf 15772442819))) (node (node (lf 385041) (lf 1116987274648551468) (lf 385041) (lf 385041)) (node (lf 1342097980609806346) (lf 15704965174) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 44535120437257) (lf 134701583630378) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726117) (lf 936836689329520672) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295670937) (lf 15033171979) (lf 14295670937) (lf 14295670937)) (node (lf 11216124835161333678096) (lf 125357748158536) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731147) (lf 8191047997842755108872) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7453340386469849055280) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805813403) (lf 8855355973274968883224) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005335) (lf 675616915825278988) (lf 14967005335) (lf 14967005335)) (lf 3490077))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 125355869110316) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 1103473178908606496) (lf 55530505183301) (lf 55530505183301)) (node (lf 196819964190790) (lf 6272631660065350516762) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 1433759) (lf 105565599039499) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 15033909344) (lf 1417261) (lf 1417261)) (node (lf 1486230763086635018) (lf 13557497930) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 132507192090831) (lf 101166076330020) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10256632915856606773254) (lf 1916939) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607889) (lf 1053965471798001740) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412365) (lf 7231871349203642138632) (lf 53331750412365) (lf 53331750412365)) (node (lf 17181868268) (lf 936856486981271620) (lf 17181868268) (lf 17181868268))) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (node (lf 105015911211163) (lf 16443228222) (lf 105015911211163) (lf 105015911211163)) (node (lf 48933972287513) (lf 828759097855049740) (lf 48933972287513) (lf 48933972287513)) (lf 3260715))) (node (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (node (lf 11745419427) (lf 8265042163909842763828) (lf 11745419427) (lf 11745419427)) (node (lf 125908377247941) (lf 1103512761327796256) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999717) (lf 936833390794637338) (lf 16711999717) (lf 16711999717))) (node (node (lf 10805715085) (lf 12885426187) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 8855392024062220468288) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478159274122) (lf 134703328460868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107217) (lf 101166210547750) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416393367) (lf 8264916047727113371672) (lf 12416393367) (lf 12416393367)) (node (lf 20669964324) (lf 1053965472334872660) (lf 20669964324) (lf 20669964324)) (node (lf 123709085556937) (lf 792708307113869320) (lf 123709085556937) (lf 123709085556937)) (node (lf 3482023) (lf 891817185730150462) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293657) (lf 9150449837458353291292) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691372719) (lf 1103490769484300296) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321435) (lf 7674737324360576057356) (lf 15101321435) (lf 15101321435)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 8264866511433774596240) (lf 98967589650476) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197744817) (lf 12349177868) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668560) (lf 6272640665065582018582) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95118293082253) (lf 1116978478555529244) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515685) (lf 15704948788) (lf 1515685) (lf 1515685)) (node (lf 13893165251) (lf 1103492970520854566) (lf 13893165251) (lf 13893165251)) (node (lf 130307900334283) (lf 7453340377673756033056) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14161240211) (lf 125358956118027) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 8265096218100487585864) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027697860) (lf 6493929528659879837704) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023635) (lf 7305793452179133595690) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 105563317338136) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 1917146) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 909801897425715208) (lf 1728707) (lf 1728707)) (lf 3227927))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 112161729380396) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1103486372377247766) (lf 13624713411) (lf 13624713411)) (node (lf 23891583044) (lf 7305793441184017317910) (lf 23891583044) (lf 23891583044))) (node (node (lf 81605370723245044590002182) (lf 900818890580885556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 954875283671515212) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101460473106039095304) (lf 1103490772168654896) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175177933) (lf 7453232293481722200100) (lf 16175177933) (lf 16175177933))) (node (node (lf 14295670917) (lf 1117018060974129252) (lf 14295670917) (lf 14295670917)) (node (lf 12953460911) (lf 131954818023496) (lf 12953460911) (lf 12953460911)) (node (lf 14027448523) (lf 7305631303900850290696) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7674737344151785357360) (lf 2039929) (lf 2039929))) (node (node (lf 87971467575436) (lf 1053958871238475800) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526453) (lf 131956697071716) (lf 12953526453) (lf 12953526453)) (node (lf 16577716375) (lf 6272613637970259607564) (lf 16577716375) (lf 16577716375)) (lf 3244321))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 131952938975276) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342723) (lf 96767761055776) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007335) (lf 7674611231267590848538) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187857) (lf 125356808634379) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 131957100331120) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206509478091) (lf 14899675230) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080995317913796814) (lf 7453376408669798318116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159251) (lf 16644104312) (lf 12282159251) (lf 12282159251)) (node (lf 12148170915) (lf 9150611993433217990732) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418185) (lf 747672310840082440) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952545) (lf 108863999901766) (lf 17248952545) (lf 17248952545))) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (node (lf 104466155389082) (lf 16443490398) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769369) (lf 855785093665898508) (lf 66526963769369) (lf 66526963769369)) (lf 3506477))) (node (node (node (lf 1138699) (lf 774702707851493400) (lf 1138699) (lf 1138699)) (node (lf 15503581351) (lf 8412634130898297126964) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 12349374500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040039) (lf 7453223284083444187168) (lf 2040039) (lf 2040039))) (node (node (lf 11879456905) (lf 128656283361352) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693858444) (lf 14631305280) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 42336231399437) (lf 1103496271203270726) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 882796792335859750) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805780617) (lf 7379508360984463310872) (lf 10805780617) (lf 10805780617)) (node (lf 1098979476296319140) (lf 125358553464916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085556881) (lf 936849886690279432) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 936853182003937342) (lf 3211529) (lf 3211529))) (node (node (lf 88521357631641) (lf 109961632350236) (lf 88521357631641) (lf 88521357631641)) (node (lf 7084410014100092207262) (lf 1103496267042521096) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321375) (lf 8191264172823892541452) (lf 15101321375) (lf 15101321375)) (lf 3211583))))))
set_option maxRecDepth 524288 in
private def p35638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ae77a83831c691e9e43887a6a253020407282df00760252893c02d090d449604581e32225448e0888030a243076406e511f893a1722855d0ab056d447618f86e884df0164137511b81e614bc05f51198f2e02fa88bc1a90311437e02c90dea22b041c2a080dca227041c888c54301b91f1e3e38098a21f08ac136510d867e03721a0c34101b920c6408877c8ee3015404387711061442e0d4821ca2131df4037510788761362882c30b2091204e409882390e6208a40ac08d062a0372279c08f09e50d3e1a780dc8f2b040c10f4007817e1e443ca887110c21df440a80070921440e1cc840889ef023c27b510180de428c0fe5093839a020c8494007800e01aa87fc38320a1424e0868383212543f615b800d031143ee01a8098a1f342843ea48318a56015421d84b1092515a64188568a1ef02fc3c888710efa01aa87ac05502ce054a879c791017d43c61a984308f471f3c41f87a302ad43a602a90e8a0a7414c3ea50efa1421f9a876c16701d243ae02a806ea1d300dc03350e782ce03a41829050a1cb015482150e3881a0cda83fc60b0ad5414602a907f107e1f3c136800d000a414283fc0550f0a1e8c83f50e180aa059c0aa480190aa200286fc10d039602141c1818902a2417683987aa8ed7004405f905d0ed5437641f87d8a0bf023482f50d9839a020c86c50db84620bea857c10f215d20664038818a1b30fac0c4880321af20fc3d747c78f8e02fa86ac793017d434e8618414a1a3428c0fc50cfa1421e320a8c10d02a10abe04282aea19b21543eb50cb812a43263ec883f0f1d431e04480f905e24242862c2190c4d430e43388089ff3164c308486790d2219a3ccc799017d20d643a88348fa31f447fc8332a1830a241d050bf842a10c285ec1e1081142ee21990b981ee41b285bc40903b610ca85ac54501b942ce2a88604a16303d43b95041818a032c82050af80be07941c78162a15b060c20c80fd043942ae05f905d0fa542a643887d0a14f059c03350a590c21f2a851c7bf214321843c0509f82ce07e2849c057212542761d98408a13703642045099881207a42e6509786e242568168742a12702fc3ca876f8ede1e7c0ab50798fa641e419a4ff180863fc23c5c8730f1541168228334a1230124056508f810a01641179081056242363e4908b90e61f4a837c2150865205e02c90808f8f1e4443887888f37039416f83348ee7022402080ac8ee3206405f87730f351da63e387cf0ed21dc43be881720dd42263ca80bea0df41bc035508790c22052842c6050b85420e3e7883f102d4206117826ea0ff019c0018150a0fb0254199907b8f1641e643987e4a0ef023c83ac53f01b941c683880bea0e721843cf50718f3e21843ca47eb8ee21faa837c007092541b604481bd208141ae438879ca0af015c82b506980ae00dc07481672087019c05f90430ef9419e42a87aca09f413c3e3506583960542831c3210749418643887c6a0bf08c416a481190e2204282ec8730f25416e20e8404a0b31eec0fd41a58116069282bc10d20ab02fc3ca90538ede1e7c0a947cd821e058a3d0c7a110aa1f32828c15100ce1e74827c8710ef9413607790469fc7023c7f1504b8f9e02fc3b88798834f022c0d35049845e09b20d3c117034d411e1999045817e1f8c821c8710f21410602380aca07f031442ec0c708111dde3bb885ca07b098480044038116069a200c40301ae100281dc5db0aca40323fdc72f08d616ca3bdc77b0ff540e6397874ea06f08e411d8728a06b01dc0c2503383e21842818c15d074940be0508526a05b21943f7c8750fdd40ae0828222a0533f94018487783ee10423fcc8770ff11fc60f984108eeb1fc4208877510111e9639583cb0e9d1de63bc87a4a04f0854313502587ba0f7c1b482cea047407c39450218f660d5e43487f086870d5c1a180dc8deb1bd43ab501f805600b431d501d8142084c0df501b847e0c7c1675019842202840df50178e2e1d5a80ac31d0599404e18d82cea0231b0c23b851ea01f1ae4272851ea01b1d04307859390ce21a442145898b1203242c9500b802e00b42405009846608c41f0500787ba0f840468231063a0b3a802c37b022605027e7c4451f9d400e0478547088a13da800c731077e0dfa7ffc1731ffb043c0a04ffb8cba1ca27fcc8710fc53fde06280c90c091ff643887fc9feb032406c821e9fe7018c39c84a49fe3017407e817f00f93fbe2528fed8cba199c3944feb86ba0dfa7f4c1dd0c093f9e06780d500613f9611982350e51171639c85c500c6151c2524fe38a9213da7f0c0fd03b205e410e4fdf8aa203727eec71d0e46171a7edc173044f043c0a14221844e03141104fd98c323f5e2a185909fab035c1114fd382060d627e8c3190dcd3f3e047854709dd172e2e5871f0b893f3630e87569f97185c3ab4fc98a86164406286049f8f1d8c3ab4fc58b8e171439c8fc29f7f023c21f8fbe9f87150403184c3087a12927dec5411f793f062a186049f7f142c29f84ee9f7b13242c84fbb8b3e1684393871906fe3ee6134825700613ede2ef87449f6b1c643ab4fb3846e0b327d8c7431f5f19047d6c865109321d44244fab8d8e1d5a7d4c7270e3e0ee414083a48ae715cc2c280dc9f4f047c0d14fa58b32166c0184fa386621bca7d0c23706360a1a170c33105c13e7e2af856516b1) (ReplayFast.packedGroup 6 0x63c0378e611dde3c4c04181cd061e08bc15b87d9107e1ebc7998177021e020c02f81630f9606a40c6406f82fa063c1588e5d1dd6359c04181cd00b214e4745806f02ee3c623ddc60d097644023d4c637006101be087805f02c601bc3cbc16d1e5101be0f38f2b01b2031420680eb00de07f43048f2880df03ac18387bf0f82218442a87810f2e1fa403780672236438c25380391e4e1bac79085190b1914e63e6817b1e310ac60be818f211a0ac429c879102ee398a3c8c22f010a0c1c0e682b70fa621cc3ff817721223a5a29cc1771de90ac602f87a900b208bc29c8d311ca6043c0b18e6303ce39d4062810f008e10340e380eb010a0c1c04487cb03523a8c43987d305620b5c16c80b11cb20df40a38c4f017e1e4443887bb1ce5313e2ca8c4f0a5e39c428c85b29d471ef4739c1f902da39ca3e5c0c5008e02240a09041015e0df476c4539845e0164042830700be073415b87d50fa6218443987810f961e4c3ff810f02c6079c85380eb017e420432990cb081a3acc88d85391d5e3aa47e18eb11d4600e425c806aa197073418383eca14f07341838d41212310341f647a9810a0c1c02f8e5b1d0a0734206810f02c6031484888730f521f4c15b87ad001a445a848c7ff07d942360c7906d82e61f32829c51b1f9941460bd8ef48f9b07643b9c05f0f991dbe07b8089015e02b410f876f043905f60be87728fa3017c0ec817902c51dce1548f3282fb063c3e8817d0ee53b6636382f88ee70aa478c417d860e02141178ed90ee605f46dd8e5305b6412615887d310e61f947b8417d845e0c1c0be8de51d2e3dce07282db03563df2785cf7305b637920bec22f02fa0b6c16c829d1b9105f60be8307010a0adc3e988730fca1f5443087c51ee237140728f7d00863c2a7bec085056e1f6441f878f0312000c04a4f71860e3dc2785c1a91b8a043c0a0836f06fa39fc01d82468ee73c2c1178085060e073415b87d9107e1ebc0c680f503521dcc16b82a91ee71f4c43987e5060e3a5c7b8c0ef081a0cca78ec2b10fa61f64439883f0fca1e3c19980950816442a785c2a91cc5062604281cd226206223e8ceeb1db23a1420680ef060e1f4477a4f01810a1f043de885510e61f5c3d490fc8fa3021414e8ebf045a0b643e882b69db3017c0ec81790f991e8e86582b28edf1d8c7d5418f831e1dbc3d14e699db20a747a647a385523d323b7c7a31cc23bbc7898e2d010607340868059061e08bc1c1876e9c7b0c1c7758e5b1c46373c04281cd00ae043407282db05661f4c3ec8873107e1e4c3f287af017e06240d481ab1d0a03f40bf8ff10666102c10e81dd1e16446c29c8f0909923c023d1c30708a638f472e8e29039a0e0c78c810d00b21e8c02c829d221e3b1a71ec22f010a0c1c15b87d510c21f2c02c830720920aa48954151839a01641c181508f57015c829445385523bd20c7c453031e3be479b8e691e3a361c71e87ab02d63df23d5c10d039603ac1178083060a01647b887ab20a23a7a3d5c0f720da0b5c3d54f71808e072c075822f01060c1402c81a9037a3a7c3ce90e900ce01bc8468ed90072129c07d80a11ee23dec2588f73087a193c241479d821a072c3be88710f3a43d2846c0eb00de129c84682b10fa621cc3c987bd0fca02fc0fd83350a52181c2ac86eb0b223dea846c0eb00ce00e47b8806f01120b5c05885191ef612ec7be5051a0a2423c15886530faa1f4c43088730f021e4c3f2806700de02fc19a8039091e4232828c16701d6016404482d705b23b6402480ad01f63dec0a98f7d0f3a12ec43891088f9f00bc016826b202205223d5d053056112360419138831f114c2468eef1dd6356c72d8e23010a073408687ab031d1eb60428089056e0acc11682d721223afa3d5c0eb00aa021418387ab0f5a218442a87810fae0adc159800505ae42e48538e848f3f04340e68085060e063c02a80850f561eb443088550f3e1f5c0a882b302ce0b5c85c8e84891b114c02c830f091a44ac1c18e071c5a349c7148083039a08bc15b87d50fb2218441f87810f8a1ebc0758083031e063408580030352019c0b2804702820dbc1be8e1b05b2091a246c30f00b212346988e611cba381c042822f03a2439c8248e530f9621843ea90b905ae0ac2246c30f00b2020c24681cd061e3c4c8288e2888a71f3c229476f856e1dbc3ea448d845e0adc3ea88610f964122229cef91e6e39a478e8d871c7a37b402c8305010608bc07581cb021a00d416d82b1211e1f543e987d90ca62184439883f0eda1e043c987e50f1e004403580bf066a0264229848d211b156c7b88f731f863dea3e7d0d70f9e396c7308dbb1cba0164187808121191f3e86b8083039a44b40e68083061e1f3c7898e2d045e043489cc18f2263433415b47cf861e0734898810d0f9e41466b380eb20a244de0b58f28a26b1814899c59d0be11f3e1878059039a020c3e75131861e01640418e291b6a423682482db211a0aca897c6bb05f5435e86b8e5b0706381a86bc083039a435c896ceef1dd6388c6e78307021a0b6c0c782b3219b43343d650d7839a020c02c830f070638b46938e291b6a03ac117803505b60adc3ea87d30fb22184439883f0f021e4c3f2878f00ce01ac05f83350666025404c81ef094e14a4375855b09f2383472581050b19200e41f88028f9f41240c790d70f9d)) (q (ReplayFast.packedGroup 6 0x11c1588d27021a070c11783031e663be43ec4f3388120f843cb835d06d606a40a042f580de328463681c305520bd40b282b11a4e0434023822f06063ccc16b8e8501593cce11783030f550bd60378c6d05620aa469382f51df305a46cf4ed9864a1b9a17ac06f194231b415882a91a4e04340e1822f06063a140378ca105521f645fd8047015a02bc17a8ed88fb30e041c787d91a4d396e0de8d0583020872636cc6d1ee63be4650806f1cb60414075822f06063ccc6828f651bca0b6c01a82af1e261f5486e90a10f1e01ac2af88549a0b03ac117830305623c743c4877d1f4e0b6c01a88551e2601ac2af8d049f67019c01a8de49e6703ac1818f1d0efa019c87580351bf612ec6fe4f1d845e3cca72dcf731df203ac650822f060601bc78e81650302379416d80351cb53c760ed822f1d623c746f282b11f4f36d40b58dfc9e3b08bc0ed8eb11cea372414f8de48b7316e47394eb181d60c0c04282db006a3c72742c1a90f2f062c86682b685eb0df4758879705ea0f8474287569ee731b47b9806e9f433f941354f7d8a9e3ca621e84a499ab03dc66a8f671e5212ec7b24f739ee6060466b4f739ee6335a73ac0eb06060b6473a4f7381ee076c20c81bd04393cde3be8f33a1520ada795c7310e560f42794c0af20a6088a793c6bb05f13c860f2877282a7072c08681529e270c0c83c82ae9df33be45fe4f0b887a13142424f098d721d5a3ecc7e90f421f6277cc2a919ad3bbe07d851901613bae21e84849d63011c0a58141015a02d401580fb202209aa751c10d00ce1df483588589d0b106c2004e75845a00dc72dc2af21f2019a71ec03b045a388e04a90c9055d1eae3d582ae9b9f041410f4d5b88861104394476f864a101a1f5c1810edd0ace03382298efa41ac0a9406f80de08a41f58f131e6e08bc18682b28fff039401d82df1ce90fae1f58cb48f9f04142c547ada14a1fa23b7c047037a1dba3cfc2b721161ffa159c38105650e9e39e83a0873f0e7c39083a688a7420c24943eb84520c140378381045e0ace3f487c921160ada114c06f0702396c77c8eeb1dde0c340e682291b9e0b6c07282b30faa1f5c84590dd214241cc40087e50f1e313c205840d1d0a3bd40c083eb1ab600d442a80950352055c71181d9043a041478483350abe01aa0abc10d02ad0fae6e780e51dd60b6c72d8e3d053a3f8475f81a9045a3a8a114ce5b1df20734775830d1dde01bc1c0808908a6356c3cf8e2300be3ac4742840d07d61ffc8458047021e0adc1598229001a08b416b803121b23afc0d487ad016a03ec3e7837d1de93ac672d879f1c46414472d879f1c4607640e681bd01ee0c3410e87ad08161f5c40083ea8f7701543dd4ea3861a3df23e7c01b0f9d39d6040907c8f8f02043e34e7380c63fba3b8c5330ee11da602d876890eb071483445c58b8a171a0c4c30d031121ce297907e90e30c1c8714869810e441a430c30f2125217e031911490b3071487a4857838a439a42ac08121f5214e185908e80d70154035406780aa019a036c05500d901a602a806884db016413640998102026215ac0850569062e041818a892b016c24a449380b6124a04ac0810129124602d8490892f016c24b418d81060632138c05904e109d602c827484e70164139415780ae055a0a9c05702a5055602b815489ab021c26a44d7810e135a04bc081012d212e2b08502856f021415b44d9810e1362159c0850565211e434884a905321d441447db90ea1f6a3d8c8750f61004643080108f8b21843e2482190e243ca3b3c8710ecd203643888209017203440547f7901a1fda3f0c80d0fc11ee640687b8908b211c4224839908e20e2416c8471059207e423881e8f6f211c3db484d90be214a415c85f1055207642f881c907f217c4264807900e2162419c807106520f641f8856901f215441e47c190aa1f023e1c873101d1db643987c280231db400847678ece004229cc0e900aa14e2627c1cd061a0faa3f4c05922091f66086805720c91f4e0ed90ac8f9b1cd481c47cb811a406a3d7c08d20251e8e04690148f2f0134802479382023ef23c8c1051fb113be04784ee816b022405a40b1811202c2278c08f09e113d604784f4850f018414342d5811a0b52166c08d05990b3e04682ce85a302341684781811a3eca169c08d05a5129603184a482c7017c0b1407d80ba01f2057c089015d02b604480ac8167022405946518e5a19422d9c72f0b650dfe398837e8e9f1cac3a7455581163e9a0d1c08b0345068604581a0856305dc857418f8e623faa0bec0611f4101be0378ce8817f1b0c3ab406f831e05f403780bf1cc23bbc7898dd901060734187822f056e1f6441f87af021e3ccc1588e8d03560632158c05f03b205ec0b140bf860e41b405f8e5b1b763974729808105b608bc82440bf839a0ac402c80bf1ace374c74580eb006a10340d587970a73434403340bf80b20734041830700be08bc3c8810f056e058c3ea87d30fb2031406c886110e620fc3c087930fca1e3c3d180eb017e3c2c2aa81890006019c29c87cc8aab03ac02c808303521f2c3e6803505b606ac03590fb066a129c27c85550dd6163475747cd9b8a05b46fe47cb80b243a40338033006a05041be8dc88f470c1c6a08f731a3114e616d8f7c8563020c1838eeb1ab63a146e780eb035600d416d87a280df) (q (ReplayFast.packedGroup 6 0x8bc11444c9906615aa20bc04d021e0df4186c17702810ade0f381628307060c0e68ce883073284006830b045e060c114c2b70616021402c87d52116428485290d500ce43ac40b8529007200d4253848f0ca637c47948df4830701bc650800d030633a20c4c6b90d61060e185822f010a016418682b703521f5484590c72142429486a90e900ce43ac40b85290072129c24786531db63ca476f400d994201bc0068189030603fc07c81031a3235040d58229038613220c1c2a7030608a669382b11af9060e6be830b0f2e34640c18d41035608a414b8d508307105c0ed8183035234123cbc10d03960c2c1178797021a072c185822f154a0b5c3d54711a0d64162264c30b1f790a660e181cb1c19060e185822f03963b92006cca1061608bc042805900de060c07f80f90206041c6988d871a8234646ff8d9d03563c043cb82b7001a07ec001908b0f1243542ab8096830701bc0c181899a620a8c7314183994201bc0c1818909922ff4185822905320a8c76a44c9861608bc0d481ab1a823a7c02182b70faa41cc3e281511c1a043c0ba8299028239fc1b7803b05ba091a0c4c30b045e1f5c0c48d8721be0adc69387d50e2241b20c4c30b045239a4185822f03120adc08587d5214a132470387d08faf0c2c11781a91b46361c15b87d50fae41cc4008151189e349c0ec8db582e608726d1ce01061608bc15b87d50fae429440084c9189e3f82264c2a322561fa20c1cca1061608bc26481831bfe063615b87d720ce06320c1c4c919420c2c117806f0306361c68c90df056e349c3eb81d902e620040de8c4f0439060e2648ca1061608bc0c18ded0312437c15b810b1b6a1f543e88711a14a381a0c1c183037a1c420c1cca1037a060a264c06f19420c2c117808500b213246fd8dff054e361c68c8089154a0adc17987d5211641cc86a81510a52349c02f80dd03ce3684297853d1b3a368c3828e3c9c030a8c7a64dfb899206a4650830b045e021402c87111b0e34640e68089056e1f54845907321aa05442948d271107017c890471199420c2c117808500b201bc02e87111bda073415b87d5211641cc86a81510a5236d40ec817901ba0f7c4414711861608bc85882d7055e1f5483983451fc20a8c7a681511c6913260d48ca1061608bc0378319030613246c38d19154a0adc17987d507be1abc839899102a2349c0bb8d7c899337fc18c830b045e021402c8dfb0e2237b47008043056e1f54845907321aa054429d8db51bea05d4264807c9bf70c64185822f00b21c447cd8dfa8e2306a43884dff839a070c74f4aa58352011c056418380de0c6406b830b045e021402c8fd90446060c30c8aa51b0e368c6d081cd0a7a42aa552c06f0632035c11186191fc21c446f68e011bfe36d429e88608307035c10e806f063202140c18f9b0e22361c7cc8da28e230ce4858418380de3dec6ce8dfb0e223f840c182f3073e44ac1ef8aa49fb30cec2118de5216235f27cdc0851bda38047ccc1cd0a6242aa388cd9d216237ea384c7110e121d5a758c0e11d4700d40334e8b8c32088a627c40b0846313c1c0906d22551e9e35f8756861b00343be8067000600140c4400d861a1e9c8548e8b001a0ada746c1db083a0c5c73a4e8b839a062a73ac405080e39c61b183e0954b1abc5524e6187ea0372729c31703d2444a726c1e9198539060a1814b02260dfa71ec6e70dca38b631886b09c5316543fd4e1b8dae0372703c3810fd11ef63c587bc9ae7356c2424d678aa23b621cdc39b072a1ca2661c3251fbd32ce31586b08fa71ad435843eba14607ea159cf9b0a7a3e62037ccd700de330a114c2dd1c7901be114806f19420c1415980ef07d639746dd822f05b60abc3ea90a10562381c1548d31006a059c03343eb8fa632d4182822f185600d41f54c6d8c961ca23e9c7d30552359a3e9c7d305520ac469347d3845e0c14154810d038634640d5879687d703bc0d582db1c450ace6508305045201bc1598e5d1b76394c11782db01ca076c15787d521ba42843c783eb1a6200d4033806b10aa3c4c0b2855f1d62041473843eb853a1f4c72c81a91c790ace114806f18da374c1548d67056644dc1f542b38552359c07282b307d70ac471442b3806a019c3be906b02a508a603782a9045239846b983eb1d1a0acc0b38cb2856703a40e182b319670ac471642b3821a0acc01b829f1d9d0fae66083ea8f3b15042c542f58e161c1c3ab4229855201bc17a8cb31cba359c07582b11c52072c08683eb1d1608a414f8ec68453059c11490e885eb31443ce8c6d194201bc17a82b11c3605b40b38e4c9c370ac402381c301f639d472082d70162146470d8e7501de3a8c14f8eda9c8303bc07d822f00b20c0c04282af1e261f5484586eb214241cc86a806721d614a40018039094e163428c88591c813ef61178ee49f4f106c3ab4ea380723a8a7b9c02f09053b9e78e877c9dcb04343cb479d855201bc636879d1a620ac470381671cea0a7c72c479d98da328403782f5038603bc117805905621e740b38e4b1dca386e14f8e1a9dcb0c0c04282d9006e0abc78987d52116428486a855b00d51e7614f8e7501de3b9470d879d21d612ec77343eb83b60faa799c82120b115a641085689df300ac13547d9824e093c01842f598da328403782f5018e031407a8ef902ca1f641e484069df3) (ReplayFast.packedGroup 6 0x460e3f783749ddb022404686c504ca0bf2715ce2b1dda0e0c7965181a2be23726e8c2df1ba145fe2af86eea2fb023c04585eea2f71bf42c851798e0e16428bbc24506e945d610c8432a2e715dc313516b811e02340d280890052005435c916aa2e3116c31f516f8d621acc35a86e6a2db17648b451638d7e458a8b5c5250a4615dc242516986e61fdc4378744a2cf20fc3f9516587920efc0a051618112022c8b0511f8e72447a369c6d3107a1e628b1c08f011215f42915161842a06fa8afc08f0116456241dc3730fee20ea8aec08922b7022c0df51598b2e17c232dc65b0e51455e1e78488a2ab1b0417d5153907e18fa8a8c6290e51453e836842ea29b096417e477b87121d143bd886ea2971cc43ab51499e0216aa8a3c5910a454516047808b2265450e044808b041e06fa7d7cfaf0e81450639a875d0e9d44fe0ae85950b66171c2e4854d154944f63a8913b847a08fc39451398e5208fc1f0476780b208ac3b34aa5887a2a9289bc5370876195424b5131810e14d441042478456091a896c1e107ae0682895c10303b60372288c5110ead4486081911b83ba037288bcf59096e3da288ac31505ce444e11882cca21f17844df4fad8c8e3eb43a1510b8b3e16ec2248728a213126401850f980be43e2883c0511ae5441686c80dd01160f82880c6f121fb1ddc43550fb8d661ae427750f980c6172a709c22d1c2543d601a84fd012d43ce0268146a1cf19c414350e3818e089286fc5b3028d062e0e5810d031542b601d90aca1bb433c04a50d9811a0c7406e50d7a0063f3c868c6b90d59433618b8406a1970474201505580ae4152157c2db045e0aba85ec051006142c6319873b0e5142be06480c70dc90c0e181822d05b20aba856c4fd05be0264855d07b0669429e3768336a09f151c8275071838a41c40aa43ff83c20f5c18e83fea1270f5c3d14edb9db6183a848c0930a121ed40d9508f880a0f5473a480986ae2022846c3f106c60f6a840c3170811394e7298432a09308648244e539ca6189a83fc8490c8141f61a28432a0f309641bf50738eba1d5a0a5c111034105160a58017028941a62cb87faa0cf0c7420350658bf213c282cc5970b65414e35a8756a0a303ec2c7504f888a1292824c6270c4610cc729842ea0831d643ab44898e6a1d3a23fc47f0036122281cc0fb0161406e0258513087e120280ac7f706e1404e3928650a02313943ea500586ba0f827f7c8490c7d3fae040808505c53f8639e85cc9fbf1cf41d14fd98ebe1d5a7dec75f0b06189a7d9c4770ca13e6e39e815d07453e6616183e09ef718ac3554f39842a10ba79bc4e50bd53c7622885b29e331cf40ae85c69e2706642f645938b261d12780c83910da1d1277ac76106a610ca773c31d08093b964328744817f1cb405f4edf8ec21d5a76dc841106a16aa76ac1f70c293ad6228863e9d6718bc31680309d5f17442d54ea98b2e17aa74fc1991d2f16742f6434f867a0d3a746c7451d17430c2084e858426080c06e42e386620b8a73fc82f0fc20b92734c7170d59398e16186ac9cb70b0c1ed4e5984620b3a725c0870102388a71ac3450859388e2b085049c1b020c0408e0783e606c2700c5430b0e03726ffc31d07ae42f23dac82b0f6937ee04480f701b937c602580ae89e713cc27b843f0a4d376e0828e8a9b6b03b407080eb1bb5368e2498831906201aa6cec1dd020a44426c3c6310d5535f66a88f4109723ce26a8c4ad09663cf26a0c041015d349e3008d058b3a17aa66ac1df022e0682659c6c70a4932862f285548f7b03240638ed90c621b920fdc0950f7a07ea627c1df0fd305dc0b14539881a071c29c47d58b3a17dc2f547a98222075c0db81a08f3f0c2c1178e22834b1adc65941518342069408f85ea80df0b641168f12801b01bc0068150852f1df4035418d83b6089205bc54f089d0036037800d052e02dc0c6448d815606fa0c6c2a503190bce01b806a853318e43d4418d9d2e05b47b340b780de02dc037829905e6063418b879e831b01bc006829905e60a940c681c103b20c2c117848d1c6906360818165043a06a47a6830b045e07340c642f3861608bc20e82f2884718ec39442f388460bcc7a6479f83b639d2246c10d09190bce3cf8c4e85e31124223872885333bd4152806e801b01bc0068151854a3c62006c06f001a02de1528e62801b003414b80e100de02dc1528de4816f003414b80e9016e037c650806f02a23414023841d03b642e40de82991e3a0bc476a877d006e33540364151801a0a5c07680e9194202dc0378d05045e42e40de82d705e60abc3ea9073214a1fa41c0906d02a2349c698d12b1e99349e211818104423cac7e641519ef605447254d05854a3a5a674c4290ead330e2a084a497fb16542d94801837a36d214cc1db1cb50a5e03782a7054a35f2006c00d196908a611590e9209e09b20c1c35b06fd0036650806f001a060c14b8229054a2002114c2291d1a03e404481cf038602ec0e0831706160a64759805f0fae330c729854d1d6a3abc754865509621da440b4aa5898a12923e8c52f104108a63e8822890030c2c78e877d1f651f461858ee70fa11f5e02f81e501b91f46874806700060a94185822f1daa3a1486347ab8c3208920c1c00d030601bc65082979cc60c2c1178f3721d20a5c72c479780d2433c04b42298616)))) (q (q (ReplayFast.packedGroup 6 0x146c6cf82cf1a3a14cc78148a5929a43e47528f25053e186430b80d300c6017c02e80211a9a349469f8169054a35c43ab86c70d72146c1678d171ac621fc1e288a49a9b1864253805f00ba12ac6918d3d038a0a946b780ef1f9601740308d57060a353427c80d300a6008428686c70d72146c6c882cf1a2a14cc6b1803b0f8d3c96031805d18062fdc2558bf49e07358c3e34ea5894e22de6d48517129a3f2c87c48a5914a0f3c45b8e6ba12a0dca6b1c2db05be35226a5c477129325248f886969a27344c6a582dd1ac536a601180130e5e1cb42424da785ea1d5c28b858c9b430b6c3e34d8d803e004c398872f028d35b60cc91d68a1b035406187070a1a16326acc72d0ead300675084b11d49227e24284810d86227a449c8930e8d2536004893492372194488c7ef06e5231603180611e0a3564781489390ca08be41a85ae8013181c4a68009094e0354061806300ba08bc6cc8bf723c5207e4358740845f25348f58009103e224c25380d5018601746d28c03045d224e2ed85cf0bba224c48d8137118a478430948f38e461c742e4481f81aa030c253894d180216443859179103e34b444fc01f0026452c0a3481f81aa030c253894d180216448bd800923d6207c44f85db0b9e246a44fc06100ba369c6af86550cfa244240fc05f00ba07ac0c2800923d604c41e48bfd08a2227c2ed87470982207c436489f913e07cc4794c01801201746004d618e5e4792696c72f05e92536004894d09664034696476d90461f22125c22b006e03a40b380670efe0dcc3b6863f049534de1528f449a5b47ac4af494da3d625342ed895e929b002425380d50186018c7c98d0123c5252639c91ee922340344a448cf806a410a117c59122f208ba430c4ad1ead08be38587568013018c02e822f001235ec25d8f5e90b31a1c2414009919e12dc25d822f0ab215742b38565094e00240b291f301a2030c031806100be008c009821f044a06dc2138419122221643978757129a120c71f8efb1ede218473549118e5a1d5c36186bd122121e68d6874690b3018c0118013090a3e12124c4e50d55002646784b7097608bc2ac8567094e22540318023002606047c28ead001221e4242400980be018c72381c500c23c14010863d0c9e3b8c01b90e904561df43bf906b0eda21640aa8249001204341c182d710ea39bc7bb830b21263c9243cc06300c23c1402f8e4701a603448f7873d10f20f245fcc4071eed233e031822f00ba2fe213ac6c70156149a117c56512b6159c2ae8559095e12c483887610df615943a9822f04ea233c030805d1abd233e2ce805d119e179c6d386d31b3d233e06980d100c6017c02e8da90b9a195439e8739080e363446748699ff21d1a369c43b226e204c26a42758aca159c2ac84af096241c43a987610df608bc74b80d101a6018402f805d1a56357c7408d350e7a21842038d8a845f0354068806100be017402986051ac234b46d483110caa08bc69b808303961b4a117c0d501a2181402e80611ac236a432a806300be08bc6c682750b9a1cf439c88ce84eb018c030805f0e3e1c8c39386750752233a117c01f01a2100c02e80611ac236a432a80d501a6018c02f802307ae101c6b683810e7a08bc13a85cd0f921c8c43486ad09ee3682838d07100ba12a425884af1b29480621d84d4a0af072c82b50718046004c25392010d0e121243cc05307060c3c43c9070a403129c6d191fe927f22dc4628245127d47fe3978756a3fb09143234da38046004c35f864d0905003e8fd8d7a800b003c0028da2929b1afc35c894ca3f712c425b8f52a3f31df44088490a3ef008c009864d090947d63628756a3e7018c02f84b11c8e059c756488b9116159444851eb80c6017c8f585caa3e31cd48f74d5980c6018402e84af097635628f4d0ef06693a0606a80d100c6017c8f486049c3b38746a981671d0147be031805f23db16542e451eb81aa0344031805f0c0a1cd48f4c59d0b91479e8f3805f00ba34866c081691a41479e02e8d3aa2f303540619178a3cb030c06a91e385ea16426c6c05f00ba34b41c18d8ca3c30dcc1ab8842a3bf1b141329013a0260dfa8eec06100be0d6c1d2517b81aa030c8bd4869904621a28edc73d05e11da63b4826ea3b31c8c3938240a3af0d8c1ee51d5862209ba05ec493017a09ba8e9c04101ea01f28e8cfe70949473e2a784a4a39b18c435951038642440a41ec513104f10fc27745e58bca100a367c4d50d9e20f441351cb83aa0c4c1f741578396055a8e4c05703a61e628e3c41907b5471607b81b90159470e2cf844d0e51470606180c1087e013c01851bf8bce3f3a13ac30b04e946f626e8d26a37711f40268650a37307dc74651b78c3e43e42b951b5843615fc31251b3837e044420151b19d0a18928d7c3b3085d3ef601180130ebe189c7de857d090546b67f78864a35716548d4c73d0e51469e39b83bb0e9d46968b38372a3471cf42e351a18b3a17ac82785cca33f115c31f519da33a20fc320502da05a0dd28cec7f306e9466e0ed90d8a33311647f75197837e011c058519589ca14928c9c82d109d464639e85c2a31f0d5c1b9518d8ea6137c291518b8d8e02ac17d518988c611d40185127802e449a7b1c04b016938b6047808d1c593d6e7ad8d83095a3d8a778cd551de212b47795187848619028c2c84710b5) (ReplayFast.packedGroup 6 0xe82723d19120d9391687d86ac9c871bcc87e87469c7f1c9c1d24e0b86ba0f7224ac4370929381607d80b29bdf0b647b847698a960c7c35386e2800b00143b44da98aa2369e0f486049b4701340a44d4b806a352a2f2c647230a1bc208fc11f0bc91e863d081549b4308ac187826c9a8303d46a04d918b2e17b26c5c1e3029536263948d5b1b0b18d40184d718ba23eba6a8c7610e25353e1f084089a9b198c8e747af846e1eba6a5c0e121ba019a6a2c11f0bd2100a69fc1b70aa920060ec80f7100134f62a485e70c0934de35c863709c61aaa3f4c75f1a990e76047805f073a0e5c81b8729089a00c2370c01b087e470c1ad90de871b043c1c687e88dbf1b7c06d86e09a570b0c17c4d2985d21dae02580ac821b020c08681cb0ed52fe602284cd00f925368d68742929319548ea48f18e721a5a452c8a510d923162f381a2913f071444f48a5908a185244fc0ef20a9207e41f881e90ff14cc900442188421d5a3ffc2df04560c143ff887f08161e343e290a5048e09b41b7838107a121fe16f809490fb0cc420a487b8c3243e21f5c1c501d20faa42cc6b50df61d5a42bcd3d1a8612a469f48218dfa1b9a1f5c16707d6019a04cc2df0131206e2128756902f08ac13647bf8e3a17322adc82309a91476393850d8e421732004c009061717cc87c400381d60c1441090550efa000c03340bb89623da2029c4bb1eb900264a6887b001212c4259805301760a947b440bb894e12b4259830b017614343df87568a1b0a947ac405390f60024029894c897b0914125c37722ce191a029c4a7095a12cc18580bb00a6092a185cda919ed014e25984ad094e035406980c300c2017c02980210eae1efc7c78e431dfe354430c82f50a1a03ac1828ea70b1a3e2c0e284f90d8e1ae428d8533059e37cc43e8f22849712cc25684b1094e34247c687571b4619344a491f68013253443d80bb094e018c02f80230026002412584b909763e0c7ae8e4519fe0a7c0b586271dc206043ab82a50c9a3cfc24186c70a3a21fc16f8df68497018c2538f5f1f26340425b8ea51f0908a61858816801321ec02f80630ab6391c4a682290c323ab40b380e91ebe00241258f850072019c02f80631c8e186475681c502ce03a40308f0501a603443c187c103fa102c1528f4110ae10341c08bf88497017c031855b1c8e253443d82290c323ab40308f051ebe154c228829f097a3b8c40d88490fde092a2adc94d10f608a430c80bb094e018c02f805d0972156c7a98185113e21642be8d4a8f7f035406185171b4616322adc87b0972253411486190ab61efc45248b78e7a44fa452c06319de0bd23dfc6871f79156e43d84b9129a08a430c80bb0012129c031855b1d421efc1528d7c8f7f018c02f8e3f038a059c0748cef00c23bec06180d50b1a215c1c083831ede229420581fd0eae1efc28d90a11d4637ba452c06300c23bec1828cef018603542c684f901a6034402980210ede3e243ab850d0d8e1ae428d8f81059e37bc29b8f1f10fb00d46d0455b8186129c06a88b70b1908a605d84a701aa030c0318f971a0612e425d8f871b4e3e5205dc0630176156c114887d0c2e0a947a1487d80c60a9479f84bb1e81156e25884b30ab6185c69b8f688ab73dac1528f4681771d7c25380d50186018402f805301d602ec25884ad0966156c43e8f6b1f1e3e74728829f0c3a16347748eb909f2146401b81c5091e381243ec76301a6034402f861b0c2e3adc727885707020e0c2038f7e8ab73c3c30b8f0c8177018c030822901763c1c30b88c484533d7c7b084bb0c2e3d7205dc0bb060a156c075806304520a7c771422982d612ec11481d121fd08a63b180d301a2018c45284070772225205dc3050ab603ac3b180d301a2018c05d887d1a5605ac25d822907020e0c20388a490fb0c1443e88748ab7018c02f8e471c9212ec30b8e4481770c1407587630176156c69488f111e934a63b180d301a2018c6948d2b02d643fc11488a50702101a695cf970c363ab2694c06300be382c30d8e4891e30c14075876301a60344031805f081a2294203838110ae08a40b68e46914b3dd430b8f788ab71d7c2ad895a90f72534253806300be017487c88a51b2234a46cd88c51b32349425a8d8f053e353c1158d2b0ec61d7c30d82a51a7e35c40b480f1112a3514206887b0ab623c26a2c05d00c6034c0688d850772101a695c05d00c62fdc7524d299b22017487c84a71a52300c6d284a90a5a365414f8d531d4a018402e8d5f0456017c69580d301a2014c3b1861b054a35146bb81c501e20c1443d8d8b080e0e0413690a510fa422243dc305038a014c1c1840d04da21ec8254d299b22017487c84a700be12bc2558d291b263c0c3b1861b054a350c6ba8169112a034c068805d11ea10341dc84071b113c0e02e8bff1d4b189c0c0889f0eae368c3268948913f008c009889e9b23018c02e8d7b1b0212bc6bf48a5929a43e402f805d0c3222940c291e71129229645280c3094e03542c68d911d49216606188589d4b3c9417a4d918186129c42cc0d50b1a008c00988589a9b1b043ab48a5929a43e430c84a700be0174752829f1e4a22946958d451aa636540e2803f054a35dc0778d4d1f95123e182822b05be1f1c04c848f0f1a42941374d4d80c201746af830500c6366c27c80d300a6008428686c70d72)) (q (ReplayFast.packedGroup 6 0x17442ea8b2e9edf1c8c38e85c29ec30e8c7a3c1df022e068a7a1c1050b213cfe81687469e4b21943a14f2383e606d278fc8390b593a8e1a28ea29e1f1cd4394470d8e1a2e7a783c03106d63c0e2d087289df70dcc40484149dd30a840844ee3a1861d0a770d1171b013ade39590409a7f15c42a58d508e1b1c3404784e109ba02ac74f8eb7037e17b42d28ee105fe08c40268d3e9dc33b2c18a810305aa205400c81ff028d3ade74f84dd09c2065c0c980ab1d6e3b8417f4eb7811e3ada770cecb068e2052765c02101a60b5275bc2311d6d3ae61a582fe9d6f096c69f4ead8e5641ca752c0d704491c363868e969bb70d1417f4d3f85aa034c0184d3d88de149a694cbb1194317448b44c6d88f6314613386508e1b1c3457082bf033e1374270808f12aa3144018857f01463282615c1d701b9305e1a68d50981711ec293470d98561c34605494584ba1942386c70d15c123f600488be8e1b0afc0cf870d09ba13840478945182e164406188fc9897173c2e88b34982f1c3426e857b182d25162f484dd09c2023c2bc858118a2017c2e248fd9a5200c2386c8fd1bb6023c26e8d3f1896149c2f484e11a7a31b475289450e1a193c17f4ea58ea23a947538ce91d453a9e1a2842a9d4b1d4440d8ea384ba0bfa636c751227a0b54069831500620bfc08e8c6c932f07c44cb4e7fa0420dda69ecddb090a335469e48fd857e067c29384e1011e39fc236847b0062002447e4e7f8a4e1374270808f1cfe0afc0cf852709c2023c23790f9006123e600488f89cff1214009805119123142695c1f3035d302e6058ddb1a55397638a87569caf08dc18d82d49bb7006400b82d501ae068269fc0c7018a0b5401581a0907720ec2d74d2b9856302c6954d3d898a172a695cd2b062a0b5401581489a570bfc11882d501ae052a605cc2b0bd21374270808f033e0afc3ab8c0b18a200c46508d29820e32d612d82fe9943149c0288c89868e0bfa605c715181530ae0548c2a98a30aec0ce80dc989f0c7c49e4c4b863a44b40f0801f01b930ae0a4819f15c1305e04782bb033a255406e4c0b80be018c2e6494f863e1b924a2c7350ec924f633e86e89277173c2e88a788d9f14dc36749318bbe46e20fdc0e303f51f6612f87d88f7703b43dd492f81e6429a3b8c0ed0ee1248e35d8d2a813300ec04c49218e5e46aa48fc20f0c45091e01b8246922f0c5c895487381e221ca438c0ef10e123be0f18d3c918b078c46248e381f234a246fc1e5220522d619190e6916707a43b748ad822e313a454c1dd1bb521560708854913b0d741ed489b8d6e3dea08fc1e3023d1f2e3ad8488879b0f348a047b583c632823c0c6a50f95182e18d878086af1ed444d80b0835b021c040860b1856182c1ab86b5035a1adc49e88c91152021c04286bb116a091447184f90106227472e8ec7009202d40cc8922913b182c1ab86b5035a1adc49e88c9010e1aec45a824511c60b2c3f08c888c170d5c04080850d42305c1ab86a10d6a06b435b893d1192021435d88b5048a238c041860b1246179c72b90090fc30124135460b810e02044548085116a0b943ef882d0a0a154c47187b709f21f84456860b112e248a305c0830102021444e80b5036201243058eca915719f434984a49137006400d82cf01b613c2002c655000922660cc85ee912f0664417c5ed0e4e0f823f0c7530c3d1ed606380c9059e00bc2784357835a23240408085129e1ed435e835712751f762a8831f01b91ee681083728f6b253c36088b2835b06b44ab45078ac2183a0d6c1ad119222a40438081010a1aec35b87b51156247c417824508b60b943f085068f6b23240d687b50d761f7445484f90ea6021c04080850bce1ee465a8c2b113202cc46f80f701f20f5c218482f8d6e1aec04080851156247c48b82451cfe225a3f0c7e1105d22663a988c9115206b43ee8081010e392c45685050aa6225c8628144912f021c04088a90a0a154c28384511c9622b435d87530106021431385b303ba42e42cb8d3f1b761a846dc47dd8fba255c35d86b70106020444c87df0f6e06cc45147dd8fba1aec0418081010a2484470819918960bbc60547dd92ae23dc3ee8feb0d6e1ed44558199112d1f7635b87dd108e1ed43dc88ab123e091432047b9833223aa3dac083010e021462886a1189506b646481ad0f6a1ee44548753010e020446f8e4b0a0a226c45648df905e1f8446f47b591521d4c043808111de1ed4282889b8aa6187a3dac7b50d6e1aec44d48ef8f6a1adc35d88a9115a392c44dc82f0fc222623dac8a9113623bc49788ad1c961ed4706492f91521d4c04180870102187c311855303d614143da81b08f733a7c49541ad919222a40d688ad1c9620bc3f087b891bf237c35d88e091bf238435b88968f731ee44ab86b71131229e39083da9133020404288bd125e251244bc081010a237c49788a68f731aec4ab41ad919222a43a98083010e020430f86230aa607ac10a8505105e1ee40d681b1113506b604380811152154c282882f0fc21ee404180850d761adc0d68899112e24be12282e4915b020404289310d761adc4568357125d3a8643387429ca30854312490983323642454c8a90d6e1b0c48748a99152242435c893a9153394445486bb0d8e243a728c08501020d5e12282e50fba0d5c1b848a991521ae44594e4986c6) (q (ReplayFast.packedGroup 6 0x2c62724c363246a3922871cb9f21c60f3439a92030eba1cac0cc91451d3e167430086030be221dc8f5836b02c64a0c80c80dd07e60f7c40a83cb08594a0e39a90c30b914a061b59230a4ff013477c527b805649ea871d0e3173d49b622c8b4ca2731afc75b50e38e5606648718735228a3a7c2ce86030c0217c443b90c309e20d741b1836b003610fc9368bfd018e051c05881bf02e61722871c1990e561cd48a28e9f0b3a180c2f891eb09c221dc1b19241014e49b409690e3037d21de89c9230901321dc40483728af715b42bd4a4b897a292a8acc19922b149f62e385c90a9a1812281c55f0a0549ee0df9279808e051a93bc5611da92c962ee8b24a4eb03642c552738b3e1264227527186ba40f288cc59f0e51419e1f0906707b90cbe19886f086570cbc1959118a4371a2c90d526f8ea610ca90dd21b178d49b62039024a4d71524278521ba4362ec47578b86a4d30ee48185267876a3e6a932c1f70829498e84687af1cff0fc473f5261803200bc2405257a4ae26ba92fc5d10baa17644d34c0b8d86029c605525d8d86006c053847b20a9496e2e885d5166549664498b72a4af174c2eb8b30950f2dec2ed8b2694f32dec2ef89c494ef06645cf49c3a0da3f1249dc93b14f22a542e78a869277270c49d85db14e9270e53b85d5150926be4e789af0b9e270a6c4c0cb1b11451e044808f0182033c8a352558012221200ec08b003a491a929d24107b549460108241058a0372927c08b004e48c2926c105205d492e31782510ca149262ed8a7aa48f0f741ef808d24814916045808d07bd490e06080cb044a4572920c36906d600c282ad0550a4948fe29280fb0b2148ee198840e8f030f6c3c08728a4372e7c2cb8909033217c42a485b308ee478e21f84f09f7b38a42c84b298ac215745944efb8bbe176c09889aa9cff1cf47244d8981ae07a481247758eea0dc254ec3f1211a1cf48f145058ac2024c2824a6f83e60cc477d49e980620da46c4450d8486425a1aac355173d0dde0f9861086ab0ddc286875f0b2e17b41aa921a8a1b1a441bb923b0a1a2a7c4848a170b2e17b40c3872f1dbe1af43608b6b14ba2eec04982451cfe06ca286c3770b2e17b40c389090a1a2a7453789e915263ef43a1523d9f0e293a286c377247648f4861859721fe16cc027843f09e2036c7f382bf0a1948f65e383770b2e24242f6818724761a1c5d885b308a248f43dc8d2b03662bbc0498a30a47b2534508523b86ee48bc2cb89090ff62ec42cb85ed030e2c3c5e38a171676176c3a38fbd9f7a219291cc73b0c6a1ca291bc04701f202b291ac7af07b548ce05384790a4d48c61f083dd063a0b3a917c72f245b1afc76f522b8e4a0f6a914c3631241489e2cb85b3244b10fc911c04f0905381e0498e0695e72bcc0498a32a4431ce4394521f84f618d4120521d9e3a18fa90dd21b09e200bc011801b2081486e3af88a6a4330d8c1fd83daa42f1cec6c452158e560d8c39b8728982f1b0460b5213880e0f6a908c36307c5483e22585c2a41b173c22c85a8a4170144242520988b63fba8bdc28122f5481e01782ce86ef0ddc5cf5205859e0f6a8dcc0f701590dde5c383770d7e1af436091b8a247448c427520386c642341f88737076e1ebc1d051678e6e0edc1d04f87848a3ec21bbc377170d2cbe1a9842c86ef459c7c383768d0b0d8c341c73b07490dde34283770d062f1a342c3770d0a2cba900c59d232147ce2f487289e3f035c10e4d29848a3cfa386c19923a91a3e3498a7a86ef459c3868a9f1a522eec52e8245178e0ddc78f84590d1e2cea694cf871a51478e3d791e2a3cf02440da4d5186a635428f2c57d0c49478e1d98e4886ab15f430f434186aa0d028c9c245233919168c98644a3c308643114b2f965e45228ebc45b1e3e0dda650cca11751454639c9150a3ab3ed42f65167a2ce2e1a8dcca9f17762dac22d8f1f22ee29728d5c36307e20f728bdc73b1c91459e8b391798d222f1a8b3c68722ce430c74b85e90b861c543ab875f16ae439c5d2516799422a7a89fc049015d44b61a482f8914f14fc30f450da32214342e18407114d44ae07d80aea24720e42d75117889a18ea386c6870e19440e29f854b0e2543fe2d2819f0bd91c365c38bbb0e1a2a7c5b590fd88b643a287dc53f09e143a61b98f1f9e3e1fd2873c45b1299434e2ae8502a18711142a384f0a12b097417c4945887e2512286c50d2129429e1b183fd07b514360f081e50a1a0f8284ac3db07be1c840ef85cc927b0f6c0f081a28e1b1c34417819d127a17a484a805f00c6034c85383db1fc2101a853c82f00c6017c2f4850ca12b023c38684dd105e06740cf84e1069e0be417d80a9049a00c249ec4dd1dbe0d3438d82fb07b6143c1f9893d182d391e72385caa12714fc2c8508983e607bc4e45073811e3e942d9843f20e304a4018505589ee14fc2934997932e27ca4d4c5db0bbe26a2825c0d9080d25ae0f9896aa083023c2d9843f224540b61d9839e9ff304440a0448f81ca123a7f5c0091209240600489009f7b1ec46954f7581ae03647ba4f9d83c210127cbc02d0036051a7cac46d04e93abe75787428af715ec06e4f8f8e561d6c3ab4f898b3e00c27c3c57d0ebe187a7c0d0d30e813dee1a482fe9ef307fc06e4eaf90ca20d475745ad8b5a3dde41c884e9eeb0b5401784f6965f) (ReplayFast.packedGroup 6 0x8340a45351910e1744434534f803e004c0b28146a69b1cd44af534b879206128eec73d075a47729a4c06100be3556392871d07491d9e6aa86551af50a5e01b8767052d465673182c32455398e35d8e62925f0c244974f118d6a3c42659c0ab196539463b18e5098db1b1c6364fb38d863eca04cc0e5013144de35c9194923f1d6c48f50838e6e1d6c1de874e8dc3112c37047ff81c21ffa247c05b091d41263b1904884e7195489b908304e5114e32a84531291415e0419056a68f3f64446434b86960cec06e4ea1808601f242dcea110b54d160278480a687041485a53418486191a745ce8b0e854cfe14f82fe9d73027c75c533d81ae0364372533b8112023c29253398116023c2f8533782be4cd62e492e70b8d4cce0af83a4a6630e44394532f82ba3c64996c7271fbd4b4e59292d2a6571c8493e53298142148a00ec08b011a032c0668e7500394c9e0908030a64b03d40584ef5842a3bd2991c27904814c8635e8d58a63f07a4202531d8bd617c469381e301b94c6e09892429d4b031c7525319837e04448795317809e051a98ad14525be00c2989c36322314c460188195248d4c3e2cf844ea61b0d8c963530b8116100c0688030a2331cf488c5309a4ae1c4a983c1db20cd3b3e0df81271d9d4c161ad90b09e3717dc74b4f118daa1ab2781c7391e053b3e04580309d87022c04683e09b93372476782db1d8d37467888dd11d853c5678d8f3505b637a2768c403037d201604788049bbb18144778dd583d20f726e5cdcb1e2a377416e8ed09b97372c16c82df1ba9372e6e582db1d914c0e59291a8a60304bc11252ff832e4ab28d4c59d23514bf689a85eea5f70c5418c86aca5f30c541665275818a49d297bc23105a54bd63029190822f077c08b8162a5e710bc403c1e10805201621f80308da31b444038804a5e31d841a682f908624bbe18e82d4a5db112c27746ff8c561bfa740ce8121f14bae38e88f3025e170c0f3812702c54ba619286e8a5cf153425252e586b60e9a971c35b23514b7e2d2819725be4b8693585f0a5bf17ac2f684f1032e3f9a96ec1930bd94b6e0938fb8a5b31cec5928728a5af10f4966411b874a046c39452d5818e031420252d38e7a3c0a968c6b10db20b32967c127006128d651b85d114694b361af836100612c961b28b24a56b018406992b49ddf012c7774a39947229442e78a44a59703642525257818e032437446ff8dfe1ab2592c36700612c7e2a1858a93472c944d185df163d2c962ec85d1134d000e02c8002935f058c2e54771a4ae26bc5928b78839b3da47b38ef71e9e3d7c6c08f6d1cce0c4432a81cd0ee14b2648e895f0ba224d2960c73d0b420d9c394525ba5822a1e92d8a86a58f1cf481852c58156148a961c15d073d4b065a08b8d0b9e2eda95fc20f0c414af67a78f35081a3a6a95dc04f0902051c1ad8d5aa573044c78152b7819203641124f7984163de2417c1db08091bfe31586bb0d62152c12e82f90dfe20ba957c55d255d4ad602f80d1080a0e7a959c09f037d4ac674280dd013e46ca956c5a50bd925162ea8a88905f0be433d8fd08cf318ac35d82c30d5a19e44a28199105e0f7c19281e91ce925169568944962f15945948b16a55f11542e78f8ca55b1aec16180ab04ba0bf2916c09f05f519e631586bb05861ab4358808f255a251439692ab058618ac35d86b10d5a152c95480ab231648b417e8fd10cf2193c2c88526a55b4aa43968199105e0f7c76f8e4d1ace19e47f54945858618ac35d86b10d5a152c4a284ee9cc30fcc73052ab8d763f1a954c09f06960bea946d28d06fd008e009802300ba018c24384d0a54f0f2c3e544db8a4613cc26d8fe294eb26042f08a7492e74a9c2ea85d912e54a9e51a85e112e9443e88785d50bb226aa887d10f164536260128d88a54b10f4951c5c9056e170a950c3d119b94a7e40f919ea53b06642f85065911a165c0cc9231005e419294dc203036e419a94cd06d0b914a5e28b8626a0cb242483285f0a523031c0628406a40f09e41d25105818e481a2bac5750b0e44122f2c3310bc946be3b1821507e246ba947c3bf1de948f694a837ea437167c8e1844ea1c711444a6451b8a36189277dc2f50c4d362600a81469a5322345cf8b398bee3a7a549c28d0749260e0c88d8892a30f0c217488f8afe15bc06e488da4362eec871898306ba2234549923d175d22364c1836b06d21c9c871928f1a5216cc098813b12a23bec2ef8461111a223c920495192a625444ec80310bba118459c528fa51e34a42e88b869a534a3c9488d2914b94a464c1835d153d493e3b083430865361605881be965f1ce43948a8d8c6636124c1c983176129de0cc83dc9307260c9278b9e94970ecc3b08b2e9307260c39e92910e5e165453b8876943b066494c8e9e93074a444c18a1d0b2a16cc2288a4a93074a4494792970262260c50ec90903324a624c1ca1d1306177c54652998c06419a94bc13d25214a56127825f00614a360db9006a49f493c946529384864002948d28f170e17448a4928fa1c62f1a946c19907c2401c91887af03320f8411f802f07ba0fd474f859d0c0217c4928901909e14a2e1e48ef4a513128c33a52698e7a49a2943c6bf0a4d4a162cf863324414a0e2cf90b0951b34a45465235901a1e22901c0f30dda0c2482251eb88ae253258cc45b08b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa27bc54909ed062e28591e282af055c82e818a8cb7198432d4d95898a35324ddc9bb1b2a12c47c649bb895212b46d247718ee2268e4d1925f0bc2176c4dd546986fe01340a1509f8bb2177c5ba4e099d3634ec0b58e08960f2be458385d11625385e6458c830a0230426d8c0e9213d36ae6d582dd05b236c26d5cdab05b6385aa33cbef081a2fcaa32ca4714a61744530537f92ea4dfaa31cb251fbd51860b091a2890f0144243545f808e0522a00c04b0e5a1cbca00545d809e0522a00c43f2801375e6eb82fca7df012c9f7545b87c207841ed4207840e1882a2cc2431245515e30292fd01b9515608e81a0a8a704047505451803200bc242544f8b2a4882a26c08f011a1f4aa25c5610c29510e3619442a8931edc0d7514d811202348a6544388ee4cea751c6c51d45375e00a8027288537466e88c7f05b20b746eb54478ec6452aa19c0cd01961024a195445811202348975443869209aaa20c47117f94bf606780cb011e022c97e543f811202343a982fca87b1aec716543ba00a23b28e6c08f011a4732a1cc0930a114556044808d22a950de71e86aea86b1b0c8a3846d267539c6046808b1ce145be06780cd011e02348b75433a48a23b2802c08d01164012a18d04f1986148aa17c6c11d6d3b2e17e82ff1d962052a16c02d0b464e862f893a10bd50ba6174831707c2078406e542ba8520afc92954298062067c923542789ba17e42f554258c5600b4161836b1cc606941f0854b033e13baa11c08d011e0692628c6c508fa3142a10c2c31246507e17e80f9015d5076396872f197a3c2c65f541b8ea2189aa0cc3250d59505e2a58ed8a82b433c42a541389be1aaaa08c6750d2d331607680eb1989503e8778336a81b322c3878c7c84e308ac13846458c8a1422a05c1992355502628780fb0a7e1632a03c2150c453b8e161908c8fe33b8c3f85405852210b2679c4b9097633ca137c22b060a09baa01c94d175150062898486a7ff0a1c15553fd8e2a1c649fdc4c70b854fe638a87190b854fde2ff8622a7eb4fd46778ccf09660aa45fa53f5895612e466982a917ed4fce398872b0e5e24ec3968a39048a312e5be8c4b174d4fc62ea93f096432cb46258b20a7e3176c5ba53ef8e5a1cbc77550f18ea243c29f6c7150e3207740ec85c6a36f17f48db53eb80be018c2e453e98946172a3cac1d70f291e061ec87b50f0113de22585e309ed4f9e95c8030a7cb17c46c585eaa7c70afc1f053e1903e191a7b9c0191ee54f7e02380b4a7bb090c7d853db896e3cf2969c4770b65384696980309bab139444c41cf83c637520e5c59d25d9070e0e581c3039e38426a1c0eb01de03cc6a153d9805e009c010801924a54f5e2ca93d58e7a4c960ae85c88083010499253d38b2a16cc027830ca7a3165478c53cf809e16ca8f9d1f307c14f3635d82c307be0f6c392811d118a1ac29e5c5511c5d3c463188f10a793011c81c52ad82224ab29e3c3ad03054f162be851ea7871b546c353c1811a0c7c9a140058a7600129dfc0e100d54ef630f81050c454eee1538432a773216c3794e2f864a1b92690cd2102da059c71c4d1f9a3e05b40b38e2e9a3f347c0b48d76a76f00ac0a053b58052120a9d9c6dd058e1ab29d8d13b05994ebe0f083d702a14eb62a4882683f307140b381f8a75744ec3d153a98d8a0b3a9d3c7570a2e1c24083858c861b043c18653a5818a03642c651e38a7e478a9d1c7630c4d4e6e00b939aa743078c0d0539f810a020c6dc539d8d7e1ae4857539b805a120a9ccc02f005a0db46ad4ef39de60e0c7a553978d763e3a07ec0fd03b208927e0c1e71f813ff60218ffc93f3010c0a3496f92de2c1c4cf81f113f125be4b78a0f03de27424b7c1f703e625ba9cac43f24d54e4e29e85310c1d4d4e35b9352a723474c155538f8d820be29c6c4e50be1229e2fc88a70bd54e2e730889d102a10b29c4c5ed0be2152421f8e61248d4e1e0ae8184a3d303ac8f4806aa5170834945538580a209aa9c1c1230061113639185ed0be2113493553818a9213ba9bec7270e42171a4bad37d12ee17444ba537f948a29442e9897aa6fb177c2ec8a42a60b1cc4982537b8d723ab28c2c6ef230a18fa9bccfa50b654dde88186d70d554dd6102937387f210aa9b8c34512454dbe1309366a6db13b42f5536b8b4217229b4c3b5041a10aa9b3c3ab03054d961a693638ec210c29b0c051100941462879050a6bf0f7438d83df011a1d5c35c86c720494d7616482bb111941d60eb808b020a41d29adcce904394d660eb81a0a0b7076c82d50f780aa43da9abc66b15494446080805d03d244423cbc08d0636037221dc53308761242168c4b909fe1e5a11fc2d1059a08fc355494f8d4e253a9a9c62b0d594d3e77b83831e9d4d36075806aa59318c473150a38332408639383dc914340840d743778e6a228449a837712be176c06a80d121f2181400f80130292416422893531209228649a837712be177c964813111290dde9a6830b269e23d439e934f126a1d1443688450e420ddc06a80d100c6017c45088e90b96287430244538a7608ac22941f981d207e48518068a6ab11442a984d0a69f4d349a78feb01aa034487c860520b211449a9c47126a325344a1534f926a4d349a7805f00ba007c009935126a606140a35353879222529a8d0f90be6007c00981eb26a2) (ReplayFast.packedGroup 6 0x20402a80e1119d1c162a287049a8f1ce42e44d39a63a13ac06e8d138c064b7208cc11906d9344635886ab063e1b9a594c59722be1cbc2fb8f1b0faa4f3c08890f9087e062c2e2862120da33547238363242e413a4e1c61f1386188a42dc5c9021e4a8a429c2cb04811ef6155879f86420a1a1d8c1e1080d060e1d88182871b0dfc390874e83cf16542d9804f090600b4221843d0b8617240f3817702c60e3449046f58dea1e7c34a8a3a8f3f181ca32478987e20d8c7cd4711842e0b4237cc6b728d91bde2ce8f368deb173c52345b7848a41fa26bd4830e464e321a1c34326c50ad614c87d284e314ac27e84d6845b3aec76983831c31055619281e9037e022c138822d0ea20ad40aa8e010c4d05562a8832503d206fc0aa8271056a022c92790b30332427215ac22d0ea21cbc3aa873104e2456c19281e9037e0554088808b0aa20ad42db88ef1c7a14942918dff262e041c1da84328b6f223ca0d42b5845a1d443aa827122b6055419281bf0aa20ad44778e3d1bfe0ecc16842b58e2a1d4439787550e621c6408881e9064a15442fb840307ae38f48df84ef1f2e506c2e4810702ee10ca116c27122b60c940f481bf02aa1b2c15a8409033236a43b1822d0c4e154c2c38ba10cfe2e8c1cac85b0ddd0b461a88432856b055415a87610de90ad639e81bf02aa0fc408f8d670cc6196c1ca85c884e307a40df827121660664474427182aa1d8c1388d670dfa189a138c6811fd5055619281e9037e22cc20281950e7a0554009805f00c647b413891dd028d09c619281e9080a0554459873d00be0d8c03083b9074908b62a88d6716a24ba20aac32503d206fc20281991b52154404581551ace4ba43af8e012836414a0aad15b116607a419281bf080a1cf40ca8363011638bc3aa822d0e5216d40aa422d951a1ef402186f70df204220aac32503d206fc04588b3080a06640ca83d71b52456c71783630eaa4a0c594939d27021d4c06f86070e7a06a42db85950c4e444408385850b0e4aec9e586bb23b200c4019804d0cca194c1c083a50cfe0ad4116827102aa36b46d5885284e337046888dc51062370a116c22d04e10ad638882d105691c466df81551b5d0b4613882d107d63a0c3ff8e8885a334e46b58d1302d225cc4bd42b59d8e35247648e7b1d8a05b4168422d845a0ad43cf8d1305b637246e58e7d1a3e0b4476642b59a8e3af475f8ec11cf2059c168422d85ba08b404a90c9056909c66b180950f1a1e2485290a904e21e7c70982b484e338541388e1e82ab0714982871102a94c160b381691a39476614291d9298a0e92717c32503d206fc20281991b5222cc2a883d7032a0d8c0458e2f0c6224843589305111e149c0278805050a090498683b929894c3639e8363074a4c342db81470e62196a982c73d25da46fc2779305264a3e5a717c32503d206fc20281991b5215440458e2f1fb23804a0d515ba2b63932381c7030df21d5aa66c597290313949f2535b82064d6a96bc62b29061b0ca36913704620124176948092a31d744a85109a34646440af91089c4f018c96b4d63812236ac70a82df1c4d344e0488d631a25532e00c802b02853c7e0638f1ea99304e40938a8ca98f013c6b954c586fa43caa61c0f7016553062728249201e148c392804b1ae552fe7e784d10a7e13ba8fcc4c70f3920c625688308a5b198429691f8a97b011c0df4831906210ea821c055060a410a816c279258d3e2608a8f88851f0a3c8165035842e40d2a5dc3b904fa0fdc9614fa98bfa18842a085ca96530ee40ae873d05022ca47d483a52586172438d872507f2128493e92d9043201cc0c2511da23a4ba41ed54b9878e41e2a5bc4990e7a16543978473164a04949639037006152d636091fea9673acc132948ea96304440d1512b808e44aaa57c11103ae068a96ac0f72063011c0574b518ebe414a594c739050240c4961815d261a1c9c38d87250b8e172496a854d03d2128406e92d9062e01cc02682aa962f2c5c5948b50907b1ac417e854b107952b62fd92dc84931ae412454ab805e0b34169831f1a6d52a631c9482a94f1aec16182fca94b158437754a38d7e3f627bdc6c104b63dea36ac6d52591386e36c8e1aa94301349b343af86b60ebc7cd4e8d83de3a32a4fc35b075e4b1a860c259278d0eae1ad936707564304216549d805a006c0a0511b811e152488d549b8ea610b2a4cc5770a4d3ce63b18f38a92f3d1c7ef5495937612dc6cd54058c6218ac34b51678eba50148b3549383ae087a704c1071fad34866908e08a9231654969548f8d8a1942a46c7612295522e3659352a9131aec16186b087230e4420d8406a90f44dc2329485806218e4165948389ca0622a40c0ad018e03ec80782cea8ff030c926810526c2148aa3ec6b90d8e2232a3dc7530a3e1494a3cc0fb01594b1636392c4a8ef1c9438e83a09d030ddc74047d181e21f42a3ac6df0dce152c35854738112029c988547189be1ae46c3400780aa001aa37c50b0b1919862588660a8db18ac32846e38cc62a946a686e30d2e112435b8650a8d7193c1554d95887a365285ac6bb05fd203e08390b484db0e0c13645f5901e17d2339c3dd05a919b633686730e5142d618c90b480d303a40b68068a4bf0e0c6d047058e0a16428f1d13b05a942f6191854f0dc50a3e147842aa0bb356c85e466181da)) (q (ReplayFast.packedGroup 6 0x4162461c0ab11831b1c17f489580c601744a693552771034601083c501a1144674383831c1d0346068874310ca1fbc1b988c681a300841e7895e804704dc1bb40218042225428888c30046247406880c311aa088c0978e6b1181230e06880c300be01740c281310445144601185111cd63fac09b944117fa438c46145118a22008a48ed50712be008444a8eaf126a169c288c51100ba017c0c28063123a172c1f285f723b2382c474491d91ea07ac74548d580be01740c2488180c2017c1f28383073e2202288c05f00ba542c0c24021803e004c0b280210a2223362d381468a23017c02e891d0a2234823d5d34f1c71144606885110702030c0b2821d00be06dc03191ed0e42419c47445118a222352326c727261914469a492292569034e1ae8a7680430084a864023aa0e257a010c1652a0e03440618225043a06dc0108f1b12490086010838101a2030c0b2821d036e0894a8787311fd60354069806300c2017487c87ab0c36101c26887570c9a008ca5186b90a221b940e685d91239008606880c302ca08740db82252a1e1cc47f580d501a6018c030805d004243e43d5861b09a21d5c326802329463eac35c8511059e40a43728e75256a07342ec88ccaa1f059406880c32a1a04f410e550d80be0174690550b841e4e3aa84c2610555541e34a8feaaa0b1b048a552b384224acaa81c72729d2540616583e0a9ff0b0c7cc83df0e4a0d8c0f4876f1cc553f639483d927611c461e48710a8230a34a0854fb8d561ac418f93b0a5c70c7497154f981b61022a7bc5710b02515aa7ac02d003e1f649e350b585ee42d472b4c2b811630aaa79c7510865072e2a381ca9b7702040438dba8bc7178c2a492eca9e30f6c20144058196401420254ef8e7a172447987271c213e4e7c986ed1e81384688c8e10a9db1ca4a74c5a529d153ae7c4911ea9d3168c0184e559eda1bb479a41d38d8e52620e1c14d038a070c0e98e54a9cf0f04215456b8a621bb42b554e5820610741ac54e38c4e077430f54e18c56537e9bb8d10a8bb368ca2e8650a9bb52242a58e62a9b718aca3745878b0e1c4a281c8290a05515635d863905821ab23d0c2c3225d07460e883830f4209b23eec08d0fb90f560f083d528a953660708004a9af031406c8590a9ab18dc31c92dca7034e047ee54d38baa174451b53e780ba010c9f3419b8336180c74b54d18b3a171aa67c63709da1aca34fc7230d3e17c22e9cb8d0ba62edaa57c4012482419a998cb252661204e0838590887721fc409843aa92b116c89191708ed7148c3b5851ea8df0974a475323858218e4991546d85820902969d2d30e463ecaa31c4a50b9950b62ca85b327ae50b49e846f38ac21bcaa30c07b270d513e0ae83b91fbd41ee04c907b0f3550b621e92e6a80f16549eb92dd087a16ca545ca8b0ba22a0a9e5cb25006218e449053b5802a4ed2780cf0124194f1631587289f7f3efc35553c38a9613ba9dfc5ff28c14ef604482f6a7671014997539f804a05029cec02d003605229c7c013003e05229c0d2e711e54dde36e8d86a0c73f3c97685c89e170334592906280a301443278f0aa6eb093412d8030a6c7402ca2e50638e7a418ca314fc58b2a3f142d953258b3a4c942f551ef855605f417b4a0b86720d1ca2b437786ee47ba4e5cdf105ed25ae4b58b03141607bc4e553258b3a3a5c66a85c4a63b05f4143832326a54c3639085c8914f229c6d652f19e3617dc9ac8624994332845bf52e38e421c6c39391e2a5bf2c5c66c52dd824a04d40185025a48a409275dcf091d750abe18282aea06b0f2481a426d861e09b2870c1c521c14b56397944ea5a31384a164db1838a36c23d5c1dd0f554aee35a9376a12b00ac84a4705820e1c128f0c76323c14a363b19406a4a31d84a5a50bd8d8e452a338c67121793ff60ba8ffca4731afc9e2520f8c6a4eca901c34d271d47d601a93be81fb05e407e505b862e416a828c53f20a1253e2a5894e8f2f01843cb51e5876a4dd200ec029003947760de92d4a3b306dca5751bf8d6a4f0a8dac081273d077e2ca93ce834f077c0d346e18e7a1b828adc6c125e144461b492509bbb15246ee51018b3a4c7208dc3670235432635a92d0a15b14c490150ab888a483a086c0570219427607290ac84e70c441395095802e4b7a814c35d25191eee0b687ba803b005400e4fe38e624b8a7c2c36524713e0e3b191b49a7f1afc69f4f77809a40a2769c3cf0f953b360a08145009e4162764c04b087e144c2414ec78a7e51ba762c3d70222201a71fc1e121b1107e20f87569b7f179c7f14d9981ca42ac04a4d938e3e38fa6c7cd8f137726ec25984af0956364a6c7cdbf1b1e12e425a8d989b1f3e0c25d8d8e9b7f36fc7c2400f801e3d72760c13b02522a324b5c96b03e207dc4fa496b92d62662378c45b0ba221e22c9c5df0b2640ca366c32d0d9a1bc275fc5f312113af60f387cc9d773eac44647a58eba1cd43d24e8986a208442194e838be621a273ed1991dc9394e3b18e531e7139ee23085b29cf31b1c8ff4e2fa2021d0a70fc5510dc9386622885ae9c2b4c6417f4e13893a1ce42ca85c29c031cb48fa49c3938616ca6e4cf770c7d370e3978fd89b831d7c8f24dbfa92a3e4a6d7c6c5068a42526d6d3bd0b1a187a6d5c79f02fa0f6a6b1c47f090a012c2914d498d8613842338524919f) (q (ReplayFast.packedGroup 6 0x1cac35c889d26f61e0457594c103e60cc43c88e0918bd24669c6872b09ca062412482c929fa154439986e69203428c94e48db964e2d0492d91488d472cec37b8b2a8d372cac2fb86a30d362cac2ce800916822cec55e8b2b21fe2c9c48385eb09da45242ec89b11cd629ec7dc8899878a063a351c00916562cec4838abd166e1a8c27286b91e6e17bc39185a3033a0624164888f1ac6403a351cb270d362c748738b408b4f002459d8b2b120e2af42d3872b113224042cb88850d4618ac2d9804f08d24904787488591b60f5c9c646a3965624042cb86a316662cfc59d8907157a2c742b092270b6645642f8804f08a227fc0c3819f0532424444249098aa244d2480c9010d16169a480c8990d462cec5958abd00c6139446d83d72265236e35c84e529061abc3188d669133169c59d8b2b157a1c3444c85971b223aa40ce83d7244e1adc31593531d5a48543b748998d462af45958b3b0e1a169c3458062910b522451d470d9e6e375439188da80c72cdc5938b33167e2c742c4847f00c51a8e59585f71656169c3ad8b3b0d46165c44c46a38b4e1a6e5938abd16561d6c59d870d13fe1cac7c78f090d6e1aec58e8b3708fe28ec22d8093184a530c70286248b4f2d0434d85a71666496c2ef89b1026e39ac53d45a78b4e17dc59545a780121a6c59d8b2b120e2af42d3925b0e5e165c4848d911d5216cc79b90ff07aa0f5c2759227009e2cbc76c93528b4f00243518b3b1656241c55e85a721fe2c9c39785971212364475485b31e6e06741ea83d709d6489c0278ecd26a6478476c92170edd1a8e34d8b410d462ccc92d85df12311a8e0048b3b1656241c55e90ff0b4e2c9c2cb8d911d5204fc79b819d07ae13ac2769227110a36b49a98fb9064a0e440c745a796561a6c5a08b3b157a169c2ec89b10b3a404478d87d51e322c740ce83d709d613b46d685c50ec64a443b7858d26a6188459b847f02f6116c668469b96821a6c35148f98ac2342a34dc69b166624042f988f9164e04f44ff8b4110d207c448cc137136124060048abd06ba1cc434d8b3b1656241c47c8b271b223aa409f90ff07ae13b414c91f311e21adc7dc91ff031e106c3b2469b965617dc34d48fd81220ab4171469b96821a6c351d16914f51a6e55e8b2b16761a6c47c8b270b2e36447548f3707ae4d4c913469b80121cc455e8b2b21fe2cec483832511f22c9c2cb8d911d5204fc0ce83d709d61a6c35188a701ba51d47e38f85252123e68a48b4091eb00240cc8f130272540a031c56100c5236e2729483275e17ba453c00929d24db401848999e6e229a386c8990e1a1a8444b48d9995a0b7460f48d58012120c9c6819f2909234614c872891230dac1ae81409117457c14c844c910b00242cb85b322be1cbc21f84e524824f14913429980120a62440c1230795219e09c805c8797002491e43778012093c94a863729d90356156948a81871ae4291406388b633d2030c6bb0ead017600488971e260afca74402383ae06dc10e402188ca16ca00fd1dd037a05040a281150ff5004e0048139259d00260108009079600848a0800981860a6c00980090042008c00f814720021c9c39093ea80132ff4004886700420174265837700bf1d8c813405d827a219a004c02110ce017410a876300121cbc06180d517fa4e9c313405d926a2404061802106a6008c194805d1122221444585db1c85017649a89010bbe0024433813d22d223f2004c90110ce030c010835300460354031805f00ba007c009800911a2204c0308d21083a10a40db8d8d028e382c3ab91f71b1e2362030c02311a224044d180c301aa00841a988130012018c030805f00ba22144458d8f1e1a393c68491f71102107c7bf48d18046495443389010012008410a950c90cf030c14d80230042219c031805f003e004c80081430e4247b2443d03d0d2d21ee14d837e90cf004c00f80230281114e18894d8845b10dc22940238042017c02e802304324d2a011c0210792008c061822d05362554011818f11b508b649a822d00c6017c2e888d50b9607ac741422d8186008414d806300be08b43269000845b017c06182a500c2008402e934b083a0e7c468829b068a2404116868d127d0c2e1e08763043210ba061c30b01863a04010928d0bee24a2420c6c31f8d0c2e061801f0026050406188f911ea3a02061ca7700420efc061876310f610ca061ca7701aa030c1858d610d2638a42c7430b94ee257c49a805d00420efc03082ab048609842a9884110ce0c2c3074867926a008402f805d0bbe174487c88870be64d2c0f5861290832104421884910ce1d042e8864112313a2e13282fe9c1f1ae4a234a7792be3fac346805d00c61344228935091f3008400f801322c922fe35f91fe8013008400488f907920efc92a916d117d256e3b1906e92ab008446a820d271d1dee0a781d50ef5252e829888c92871aec35649258d7e523248ec4cb20b124162568eaa91eb008402f805d04320612474c8470f65233639686b70ead22ee1ae9066912b41843be934c81a317dc8d04021801200844a586811209008644a895f0d2a22540108901078e03448f888f881a3034400f8013119922567f5868d128622544ad80090d26241244ac8f50e86219442486410486225419483311176255449188e8912b1bac31e873f0ca6225434b48c788a2) (ReplayFast.packedGroup 6 0x4faaa13c2010326465a689c59d1a25501e100842e847f08fc35753eb8b2e4f929e6ca1514ae024c5b053cb8e5e165c39453c5a79e00c29e0c2bf05f14ebe02382fe87fb0fec1fe80dc9c9f4f3c7275389827e4e229d3d3a70b6611948fb53a78b3247da4bfc5d90baa25fa9c7c1df09062ff2929c57324a603727b0c36307e23d848d5516da2da27729c5d4692996057c92352018bee48029c4c12b00614e0e1f8842ea6f711848fb50fb8bf217aca138e5109ce13ac87d53798e5e01347d0517b87e20ecc8bd53758442318a9b6cb251c214d867429366a3430d74800824f04be4c443988f8924422cbc8d086310256048c9a852219f1248829aac59f165d0b4610d82d0a6a30d74800934f84be401c9a4c11102854d0e271947a9cab39547b4533186524ee2826c4ed29111dee3bd904ca64f39848515315879238d2988c35d077e41e2986c5d922914c0e1b98a9ea5bb18c496a486786ba2872069c19906ba034c43381e920cd4b6e0ed885d043d270e2ca89c2a5b317dca6852cf8ebe15f431352cd89da1aaa8bac5cb0b8a12848274b29a0222ca285fc3452722376a729c763217d38d63b19174966b3c6c2fb8cd529a12cb62fb928c8dbb08548b08e5325191b6e36d86dd01b90fae01b83ea864f09f4193494ba96a1cbc4a5493187ca24c24fec3c91c6927ee2ca8b2e92cf27f44b385df13f526a659a89a916594ad69568ecca56307bc43e4fd586723d961a380dc9eab031c7ea4de18192036410e450183220d2a27fc2990d6513ee27f850109fa13ec6f045019eaa14046f244ff9bce3d9427f8f56a52b047c72841f583ea411a747d3990905347e68f8e8ea4ab2fe4155510186a24402929c21b0c4d493e07c80b280130024a8147dd80121f72615c0091855491e00494eea4830024a744e118012384291ec00929d548e600494d4a4570024a03521d80124f2a7bbc0091eed485e00493749417002450551f780124b728f8c00926613c2e0048f0aa3db0024a574ec180123b0269cc0091a7138fe0048e3e9ca70024729434180120d0215ac009056946ee00494b6a3630024a59511b8012446a7c4c0091f112a360048a8c965f002459751a180125322884c00922110d0e00483429c37002470d519b801251ca83bc00920ed4176004905ca31300249b0480f8012203a174c00905d14596004942aa24b002496c5121801250a2759c0091d65443600494569e0f002478351018012443287cc00926f1436600493c0a1470024929434b80120d2a848c009268541d60049388a0e7002483a507180124e2a837c009270541260049314a0830024988502980124c9a7bcc0091ef13fae0049100900b00244024fbb80124c0a767c0091d9d3ee600492da9cc300247304fa5801241c27bfc0092599223e004888e8aeb00242ba4b2580122c9278cc009256115ee004857a9e2700249274e8580124a52741c00924813a06004924693d300244f44e4f80124102726c00920e5390e00491889c0f00248cd4815801220526fdc009224136b600490d8922f002448b4d9d801241221a7c009069d36360048dfa9ac700247424d61801236723ecc0090fb133d60048e4c99a300248924cad80123eea06ec00901b915ce0048572806300240184c2580123e9259bc731294529de121889893ff1fa45a88d2893470d741e2907892bf3eac7848d2892ab1cc4829415182a217ba49fc00901b24e948d849358486376a494c5d90f65241e36380ab05f91ece9048ee48b4f18ac39682490df63c22031c0630d0e018c59d8b2b120e2af42d385970f662464423c4650fe311e446a47b39656169c9138abd165624a40cc8b3b0fe2169c75493cd1476018c4ff8187163a1ad43978edf15d6165c59b8dc31666381c3d9884724391fc655e8b2b033227fc03185a716761ad43978edf15d60f946e18eb716661fc45a049299656169c2cb92270be11a6e392836311661ab22d3cb2b0b3a2cec0318b2b0d362cdc4838abd1232114449486910b4d24a65958b3b20221a6a48cc009271a067479b84e50d6a48e4807858129ee386c16486ae920300249c6819f1e6e139435a83d7056a1abc7268581013b02742914781858648aca44469b88fe2c9c59b8b1d08b62f6434d46a38d520f8234dcb3b00c61ad45a88eb70b4f2d0492d887880c7002455e8b2b1676169c031869b0d6e18ac8dd89070d461e0427685e7248d1e0600485970d6e18ac8dd88e9279a1cbc0d2889b0be20b2c16487810aa2067c01886e70cde11a422748e9801206648ac84ed248d1a8e0318b2b0d362cec35b862b2376169c4838abd21fe229c1b482cb07b51a6e59580630b2e2cec4838abd166e1a6c272938d22b2061c0cf89ff11b6024435148db8012521c23c91368d372cfc58e88db166616242b0869b11d22c742d38b3b157a4f344ff8a3b01264f7c61748e99656018c55e922722b1236e59585f70d351a8e59580630b2e16cc22881b311d218fa34dcb2b00c6165c91385ea80c700242d38b3b1656241c55e80630c561a6c272818912020b2c96b847b08ce53a4018819f27191a6e34d8589167e018c3458b33163a158492d8d0a80c72cac2ce869b166e018c3518abd1676169c59584e512024f3451d88db232629ea46dcabd16562cec34d8063167e2ccc35188db0b4e139448093cd12321c749c68a3b13fe)))) (q (q (ReplayFast.packedGroup 6 0x104e12c955305ae1d04437880b0826230c194850913224994569450984b2230c152818e88271d044368845082614244e98bb9174a49dc5ae45098e8221bc405886d108a1de44358777109a21943d989b5121a2d9c5b1890f16ae1b348cc8006882726fc5c18b4724ee2dda0d8c13d02dd06be0498412812302440b78b0f0a1206c4286868715c21d0443288350f622cdc4fa835d299648c40c385ab035e07bc4df450d81221424587816f0e8221bc405896b044210441f28ae1113a382c3d781170a2106c6284816f0a1a1a1c0d8450d8ebe544c9df94b111762b820d8cae117761d04437880b161e0244284896b08220f9420a816f10ca382c0c38a1714ba1ec483f82df03611426343809102de04f472c850915b22ce45c945098e6234a4a518509159105be3a080d390ca1fbc98140918d820244069816f0e62096434386590a1a1a4ca51874110ca27d45b58a0113a607bc8f34a01909248245a3919f164527d65008a1093334dec0a1450d84b21b04286465982de096406980910d8255b4286c96b23ce285a069c34922aa1a1c0b7873104b2230c09e87e9170e034c56c85098f662b0a069c0d3171e2e4c3788b4e82df1d0443287ef0e7e2a7c1b882430cfa05ba048c74110ca20d43438b0901222bd42d784590d262b9a048c3490d8226643a088650fde14244fa8373153e096417f80910f6255b4581896b0b2617cc0d881871b222bea284c67d0d0e2c241a4874110ca142412c88c315de482409e8af48a131cfc54f850d02dd104e2af850882e31c84a8c416f87a203b6349947e800f07dc0b781710c2a18440a780ed0a5e001c32c8657070642b420954d38e42546424c8f7ea91b1ce42ca94f6a8ff0d243608996a8d311542d45391854a230a844c17d055519ce33983e296031b1412e948f249618b409d8fa4927f035c49f499785f20bfc0be939092d325a48448997160122061ae8880a84318a4a4651a1a00a468202ed17d00b923d68be88f48b0f1d7c2c3456b81e615aa9dfd3bf2a0515a68af8568840f17fc10352e3862e539284ac02d212936ee0418dbaa2cf0f4c971483d907a1ab21dbc3b722cd4f96050947ea0eb4ce483a46e1805a1b823ffc0350ffd3af639a8ebca08703ac82146e38a9e1b8a975c35b28d10ba604482e8a0e3401483851b18e464baa888c0272221123e01d848e9a73167469c452d896214b2418c03910610a3e1d9828ea2cb16749f247d183921f4246dd15f11b54486922912094731aeca1040058622001237fc6bb0dfd28d651a8a38a1571cd485550a39dda46c27dcd24522c9282692290a293e73ee4a8b496993e625a40fb8a089487157c7d14a35946a534c2ed8a42940b013c7204a0194021ecc502556d8d82370aab5c27f06720aaaab4c6c701463222909d45b2425556e39c87252ab63dfaab3c2ff05fa50a619c82d49f2312849874f3d9f1a3cf43768f9089e34fac27880d9029650a2ab2c62925a9558e3948d5b0b624d12ab0d5450b65557e2ea85e11389557622c8457157d555e20a9557132910160668404aab7128433a555986b61cec1d68281074a1cc40af92831d09555e0f789f0aa93552457c5553aaa6553c5705553aaa655565c3930d13b5554e570900506ba18d696a86338c6618d49c455518b221482aa7d0051e25553678d8aceaa3700b4250951aaa971284a8c52938e4a4a4c3205549940e4ac4523534fa69e063aa9ec3c51efe54f22cdc3bf0e4e166caa3c599079555162309388aa871d948ff5541842a04440df50278ec64a3481385ff0bfa16142b98e61067e394aa9fd3111119509e0629426aa7b41bc01583caaa771d4c17c553983d242028f3c7451f02219419487b123ce0bfa440c3c5110143163b190c4aa6f0d1498a553588c22ff28f4c30523d11dbe0f0876eaa67382c44e819126ba0372a98c17d05f13dee0528f7aaa5f0674a9685ef0e4e073aa96c19d0be152ce36094b3240554ae0e79066aa53056ca93c1cf0b955496a589006aa4704a4759552196fe17644eb5281970e17445d8509f833e4a024ded09f137933562ce8e970bd6335486185caaa3f07840a5551d8fb2545aa8dc59f2545546639383612545545e1bf81391efd54560f481e50b950d0e06380c50192084420483429cb3223457043b186ba063c72c83b1200d39661ae818f1cb20f6aa89c5f713855446a5982f8aa1f11a401841b3830e06caa86d49d271d542e2f085db1399541e234856786be4e222acc6150ace156482255038bfe270a4fdc72f13f553f63888e60a9ef4e3c250885aa9df17540314f13878a1cc41ae818f049e097c0918a8d24410f061e083f51cc2085c78954ed88d23e92a75d2b9028553a60ae85caa9b3168499b4f3f8bb23cfaa6ac261278d48063ea90c324015326131825100613a2e3628e8aa983031c06d858ea96f1d94700536d88ce4db29dfc595277d4b06396862b25814cde39e9336a05749d481554b3a27e0beaa57d25719e952363169380a91716042b880dca90f330c290422381920364111537ba03e4ae2819d01f258115a69bd9058836b177c3a2886f101621b442288650f6207dc81986151f02104429780f303aa0c1c8228569012606d2a42c349124551ce44689c98c6e38424dec9c90ba226f2a2bc4611f49292e1f88a4aa88f005c058542b8b2a1732a14cd910a92) (q (ReplayFast.packedGroup 6 0x159c96a49a980a626a42c483bf0cf626ae23f8e32935350ec31992d50e7204dca8c445380a6114c445c88b12cf098434b488ba8760efc1bf82ab0e4e1c841af86970f3e19d4a4d842b026654f4809843d2531114e229805328761624398888b009a0dec1278f89165e048c6b2488b877e0aac33d866b0f9f11fc330cd8f00c5114e09b8053077e114c1af837b0556198433ac79f1c420a1a330c05308a604fca1d8f7f0e4204ac2ca81370cb1114e095813f287640f44fd869680a71a441a9805288770d6c398938a87831ce4546867481bf013c71340b3a1863c448274053877e014c059936706b6057403240b38ec20efc2198053026e10b40ed80df08122c0c19287cf0e261af423f83bf00a6037c3b08433085a2c0c0ed8409064a0c74190951f026e02ca169cd5719a902ce3e787610e26018c10b94b3016646d435a81650dd6102c8368d8f1abe430c89a8b0f05a636d469142d3948a28d206fc7610866085c21681db200a0d741e0818f026641b406f82d3093e54f2169c7610b9623cc2a886012576305ca9240df8f3a2c7c2e540538ec20efc216843303b6087c0608ff50e62014c9b394a106b61cf41f887a900ca3f6c0af859512423ddc224888b25e9019639e8a9280a71d841df842d0866076c5c78409077e063c13083bf031e090c3b0842d0866076c3b9804d06ba087c06f80c11fea1f3c5c78d8d03d61bac205873123424c44146824f1f12414c16993510dd2401c2d981871c9e1144552806500a626a44b386472892213a032c065055e114c4d542af9a3a36946cf8d9b09fa10ea032cb851b6e0c1419b87e70fca428484582af0cc201947584661936e380a032c0651ed219847af42af9a3a0abc6b54d239aae0c1419b87eb1a4612e425d8f569a4735fc25a8d231b2e14bc8e44d5f9abe35bc25c84bb1e7535be6ba84b51add357e6af8d76a15b045c0df50a38c4e188c08387092137150c2c64ffb8e72050c7c494eb021e19742e64d658e723fec42d4d15887a3fca522ca45096a35946b782db1a2918a6318922084af095c31492209ad3413c8e7889a904f209c6884a459aea346c16d8d6892f725cc52285d712f53d1606c87729e8300b42424dc7a6ce063c2044db79aee3d142588f40966336dc9828dc696372cf458d8561166126b645f8482934f476470549a1935a26842b089a6a0e3444c3588753216e526a811c08f087e4e224e6c6b90a4926de25d84b11bf102ee02980ba936726dc4e6855f13653e5627380dc85a70b3c16980c701ae036c8384ef7a18e42ea719c00f00c538865c7842a936f15742b289b69b67023c271953c88a7388477b816b1c6636cc2298e3a9def37a47af84531ed9388677b816b1c413cd635d8dda9e1b11fc77047bd8eba19fc3de41a58df220140d24efd88fe20140c444ff8b1a151483b80cf09fd35766da90ea9aaf355c6ae84b91df9355e25d84b51aad3c167cf8b6d17124abc5d940bb9ebe02ec6c04effa8ea1ab2779c31f059938666eb8fd128ea18dc7f34dd78d5a1abc047829887870f0c3ae84329b9f013c24247078e0e3f346e74d5fa7b63d12692c37f06be1ef2587c3530dd6102c5874cd59abe3bfc25b8f0c95f72bec74c4b939726357a5c2cd5f1e0a12c4786406781d60cdc877806696d32e1422a8b6896ef1b145bb426984d22b825d2d4a1269246aa5cdc02d0036050a42ec85d0b192e4e77f84ad1e092e3e06380d7043d1b0e361846720252dde099818f0e62227474582f9015e031c8f14b639de634923dec7bd08592d76398814306c20454811486188664b6c21644a9827e01f2168c76305a1003e00784a910c235fa5abc59b0b6611940958b4f8ace0f2a029c0531afe12bc6bd40538966014a5a3c4770b112cde2c48d8e96532edc0f88a1a964715745b64b0f9eda360479a8ef71bd20c44075940f1d6112a68fd84a91af12c0e06d909a95f712dc7494af5820a163a113c37f009a089a577c55f08aa50e2573d4f90b212b7e327950706fd2b4e891863e95933acc561cb2512412adea21952294ef358ca5e4a2f94ae2efc95889d68a13165c284843f0be128ae8588a8d2249285e2bb8f94942317548b44a01a17202b42bf8626913b3bb413291df06fe04cc44e409194020244069889915c128065dd809101a62b843a1886514ee41fa4facf871455034e069874293a7115403149bf811a022417e49b59c522ca45fe49978d8202340448dd705f522b62fb88ad031e3352456cf1b0faa17dc86188ad0b95226613088989323083c967498582623b0c48791f693030d04389496b818203341ac490f86d20afc486c3e128b652c245dc02f0692485c36093c0913b119c7bf45098b2e4b846c8409193b602442ec8b870122178459d8bfd08a2510428447b1930217444c247af857e2822366c1f1145d196625092a284d3532c1ae818f246209a49a445118276548a286c275100a4b120d8c67b04ba1b14346899681232adc0488b0f036214343a0886f10162f1452e8a172562276a286d55502de09645fe81df08a214243628eed08d24e247bf9079054a0be415f8ae08a1325345dd41b18362104e6948ae083631d044328835036205bc2098b87024e04e470c90a2882705bc12c81b1161e02443a088651092104c5c38bbb0f662dac46183290a124ee42a98eb504e9142656f8b391735) (ReplayFast.packedGroup 6 0x10c7bf8ff1031e0a5415386972ab610ac25083252a2a1022006c3bf00a61b74006868700a606940068761024e1cf409e835b29421cc46b98265004e00a406080cf0cfa474449289550b16363c47f426580a606941df813d29420d6c39e87311ae60034a8e82f105ea1982006c1a5218206949b781a500a60efc09e812f06b652849b38731001a450439e8d730182033c2c8802904861dc41328d8f0e7a0a342dc83a484cb240c7d788fa84371ae477f400d834a52841ad873d00a60efc09e87311ae6049c9b383812a3a556421a911905e2470c31b953f25ee18943ae83ab05360a341fb83c3074a08440db842111061b2429484f916761b7c7ad8ef1001a086c13988250f5a3c5a10dc4d50019069602983bf0dba014c1df81a504d2086c132812723be3bb4656812f06fe545c21e8721254509a63b09504843750ec029812f04360692129c2530025086e02983bf2a3a096483c8345005e00b42cf872108a5069610d8687043649c4a1d8053077e086c4f9802f195a0694100820d20da095c1348261207a0aac361872126fa54640db931d0a9a430c89a426980a6086ca1d820d040241b4108833f207a0374390937d0a9a54620d2d43b00a60efc10d89f3195a0694215802f025e095c3cf9508834b50ec02983bf043627cc01792f90c5a006c016812f034a0cfc1a8829b207a1b0c390951901be430c3288feb0ea64bcc8cb4257805a1ce432c41a58d6e06949a992fb06f6095ca3a421b84361a4413447bd92aa2232134c2690436018c1df80530ec210cc1068731027a1dc449282f51e19086e134943b00a60efc10d837f024e04e43de888d053218943ecc1390e621cd41e18729036e40247c447bd80a60efc10d8139027a049c1bf826928761cc4312875d0e6a0f0c2168d73040208440de8ae71d5a1f64383c59f23861ca429086370d911896398869726aa547210dc053025e0d8439087272876014c1df951d2282086a229c7bd05564a8c335869684d30a6c134443b96ea11545aa426986a60efc029943b031e545c19f835104d211147f58ad084ff115c22c8b4284d30efc029837f0e4250ec097818f2a2e049c1348351067e1c9c13f820120da03742e6860115a109fe4a88f210b9a07a413f42698e421c9c10dc6252545014e10d83bf00a609a43b1842d07e2547c20ecf1b15a109a610d873d00a61d8c134841d075509a610d80530ec60efc3988269270e1cf41ad9367044e0a241d2426997fa428c94b875684370efc02988871c6a1d8c219820920da086c134943b085a1cc4229826104b2093c12f8f8908761c1c4458e610bfa270c9a886b51c363542445c053077e1d8c2198209085a10245818063064a1c4c35a888b154a02ea445c053077e38d45fe814316ba00b47f9800e910f0d4c13446338bfa1882312c4a10d2d09a60298625287609a402683bf0ec610cc83687cb04c2093c7c4869708771ce421d4625853609a2251cbfd087a4e3a134c053077e114c1a2826888a750ec1bf87210e4e1d8c2198d2520da10ee44385c884d30efc02982690876014c1df818f2a3e553221dc41d067e1d8c7078dc7274a17fc3124269867e0efc0c7837f06be4be402982d128761c9439087270ec61f2c185842f20da08242e480dd0946413c24f91cf27121acc34b83bf04d1014e1df914100a509fe31983c280a709fc860827f06b652849b38053077e10ec3b0928f117e3f6c032443b88a609fc39e835b29424d9c02983bf0e625354127888b1ae610ec81992eb075e05741f883f92a3e259c044808f0182033caa849678e7a38447c491170be249f221dc73d06b6535439894a11ae61ae43ab86b928f6451c8278db30875222e229827f29aa4d9c127873d06b6528402989210256222c88b863b08ca51ec1d583f115c1222e35c91470531114e13f83bf26ce55648d08281004a023ca4f92eb27d6237213fc27f124a014a13fc453111650ec13f8453077e221a12bc73104ad221e398887b009a0dec127865d244121ee33582aa88a7014c229827f287621ec827833f068a48dc443826104be3bac29094d710bd221e82783bf06fe2cbc06f948690f709fc251881304fe128c1df833f06a20d1406e923710f64684029827f09421ce439887270e4a037c9d885210cc626dc86b427f80a62494a1d827f00a6221c393872106c24a8c099953d12ce2cbe1df86c30d2d09fe33e845300a609fc127825f0e721cc41bd8f89165e048c42d427f8cf646840318739077e0dfc393872506c20d7c94c92a3026654f42e192d11f9209fc1a292f916ae3bf4007427f855610ac13f81e908112d5e19f82911c3e0f02229c053077e50ec5ab4053877e114c9b3835b0e7a014c3ae83cd0f9a2a4e1138a928dc70e84144842a80a7114c02983bf29aa1a5c9b3835b05025564a4f8683044e4b74aa9895288a7114c3ae83bf091118ce840895088a7014c22986330dc60a6c827943b077e063c1bf80df0d2e1be48b28ace961f390400d8a45a5ce12944d4cf450b8d1b8e3198453068a0cfca1d8053077e1cc414d8697031e0dfc656872106c20d7c9d892a302660694570463388a6014c1df89a928761284319833f06a2128c06e91a10e720d142c48731053619ec32e82910dc60dfc23f80632ab61c9c09993b10ee22914aa98f0516d23e32522ce45136f180c99246338c66))) (q (ReplayFast.packedGroup 6 0x8240c7900500a6220431b812f134604cc03d8165094e126413284ed261e117c05a829b09960abc6ae877d101a37a47b482711ecd09a61ae83bf031e0f6c1ee82c90536539c10b888718550996104805306ba00348028881093254a401683bf031e04bc4d1813303460f841ee831d04ca117c6d9845284cb003434a8ba300a6082409789a3200a220400684990c6e0efc09b8899031e090c134874109a621949878849106a11441394209801a1a4c02983bf0412048c9e3824f06b604bc8608133001a01ec398873d270e0ebca5d815d040a4d643d186810fb21c8c2cd869f24f908263cf820906f609640298133287654f4016802f001a0efc398935509323e2413287530536526c21987a3160621847f48e4684cb09640298133287654f431b802f001a01ec1df8265055a36cc21f82e509a10996016802f067e445470c4209801a014c03d83bf04120d1434086bb2a620aaa104d00100a604cca1d953d001a01ec1df826504121c8439384990b861724a9c914e84cb4004390872700a604cca9e8637001a01ec398875329f636cc222843f09da13a413242e5a9820b461668efe84cb1c8439390630b863f0426841a589da4e82029c053077e0694132829b12b509960d28053049e50ec32c825904ca4d4412f814302220efc168837b07ba398400683e105920f0c3b191b684cb014c12f81a5049e50ec32c814302221072029c1a50ec600341df873120024f1c0c787270e421c941af94332ac20994a75807500a608269e3800d077e1a046924053834a0efc0c793c728660cfc80087210e4e4f1c1df82d1001a216c24d80dd00a617fc104862084cb0b444ad83450ec63ce44ad82151f8e42040f081e9037e146c8cb41d991be0c8484c41a58f3e09940d283bf03b21b8c1f88d6d05ca0a249724861a99e359c45346e38dc62b823aec2a109a11b8e0d286e3001a093c12f826503b2049c1fb868104b21e8c09e869506f6098412187310fb20a643ae89390ba6177c2e888888fb345bc708475d8c6e0a6497e859b2616022435c81bf127207ac493874110ca21b4424884525261d7430a856112151b8e132873d034a0dec1df828d0741166e31b8dd71fce1b9a0ecc2650b362e940ec459b84ca003409581d9200a4d842cd8e7a8747138c0c441d984ca06941bd83bf0e7a2a4c13281a5049e1b8c0ec83f90fb107661df81a506f61cf412783a303b21f6632c80c1043d1b8e12c825f001a04ac2ca873d06f6098412783bf0dc60fe41fb87a32a3e0a6c21987531fc61964014808f019e44d471e8e131bae18ea132c2650f3f1a4c00646a18bb227422dccfb12a4115ee35083e08a0b18dc35942ad8c6e2182132c1a504b250ec12782ad0026097c7c48265111a1414276929c8a0b0ab413281a504b250ec2dc837b049e004c44686370fb2049c2828163001a126409e8261077e0b942e585f30c0a3fdc8598ddd0a8634dc359930f07ae465c22881eb0af6174c4a689bc8af711442bd8e55179115ee3a0886910ca3fbc5d44265834a50ec12782ad0026003424c81270af616e41df8ad11a26058c13286952362172c30088fb178d0996156812715a2344c0b181a504be0964a1d824f0026003424c813d0af616e41308243077e1cc48d885cb0cc2180447d85f31a2612643a0886510da21244228265261e114422f86470f3e22fa132c5f309c2179c3648265081210840638d8484cb10ac0f5826491f713b468891330ea61ea421948bf975a2e0c5df86f116cd218635586b1063e41c2361cb7916b252545d3457b8d020032229d47b0af63bdc29042e5934e10aa156d43b034a0dec127826104b2097c0068f8908a61b0c0a1935102220f84156869502220b9443085d38ba6277a430c86111174e345d1486197822e34a4a8b7085cb090c330811104860b949c68860910f13ac69348618e822194424864117311eb65b68bbd292a2e22172c2430e82219442487db0c824f341728a568f3f2ea42838b608ebb19045df42698e82219441488490eba1904134475d8e82219483f8b948d870694a1d824f0cb1114e0d28261049e50ec2dc83bf10c219643ae824308a619d657286619f6226f232cc00d2a6a4e222dcc29b034914160c883c289ab344c7ca8fea88a7098456e824320fe21943a08ae487870fd470543ab8e822194424883504e7190c2d78b7e834b00341df837f26ce50ec0d2807529a509a650a8a5716c214145d441a5801a1a4c00683bf06fe4d9c1af818f034a0aac340879f02fa19d4143949b02720c8c1b08dd715c109964348bb0834b0efc9b3800d06fe50ec0d2813929a506961df837f067e4d9ca1d81a51fea41b46fd937c834b0d141df833f001a1a040c7837f06be0b3439287210e4e4d9c0d2842f1e42371c0f485c6834b1d4c77f8ae080a71c842639518801b014c00683bf05a23a841538e3480a70efc02940df85ee0bfc35d91e280a7003402982a126cd014e06f8053025e50eca8e801b005a037c00691d31fe201f406380c506a210cc21587531b8e10240df8259111a46840cc8ec505323bfa06fd28f1fe20032029c053001a1cc4a1d903d04c232b4390872506be3fc49f381a502ea172406f86510ea64eea0d2cff1008653ac03e846906a249bc3284053801a0a84006873106fe010c390872500a61d741e687cd29d5014ea1d837f001a) (q (ReplayFast.packedGroup 6 0x53ea059c13700eb014c059814310c201d41ae818f04be4d2418583dd039e076c1ae83210c42131c2e5407581661a5457280b310c2050c34a82e504b22814720804703a601d45cd90790d26014c04886bb0e4a1c84a8c849d0936344459a94be85cb02cc34982e504be093c029886111f62b4478d91450bee052c0cd88a685cb050c059837f1c8201d4390886105ca4b6456849038aee1ae4293487b8cc2277a430c053044225bc63141f183e207bc582480d95ca2b2c2ec8ae522922b2a24fd14916fd050e0598143049e097c4069005093d20366129560893f02cc0a1824f0b2a4604ab0441d939e07cc4ce4143831e02cc1bf813f028509cea268e1b1bad050e47694d28167014c05981431d42031403882730166050c7f88ea10202014c03880c5018e030420e824f04c24e24612802d004216cc1bd90230886096431387530c52444c3e986b1159d10761bf812b0e4e1c8424f85b284e709cc185c35d2692419a139c14b0839050e05987cb04e60d74190818f04be40140598053101a050c5cd811120ce0f740e781db06161882406c27306ba41e405980530e6220343af905307623c7c77d480d84e640140c7824f04be30949c4802104c219aea4686968c531f541df427391da02cc430827320f20964393872106c22e6c314937d0bfe4a8c2a692e72ad63d9443d4629822e1072156c75b0e9d09ce4308b9b04e609841bf86870e4e1c8433d82e5101a216a139c861173602cc6e787cb00a621845cd82ad04e641b4454830b8e6218a2139c2ad061609ca314d37d1fba172c1e58f0319850c2e39882f484e7014c43082e51a420ab45cd80b30e6218a41398017008e0f2c393866b0d720c2a139c57f1736050c05681150cd61ae4139466b9f961714292462990c20b941568b9b299602cc3988629002e097c1e587270e424df42a186170b1a428c06382ab050e19ac42d4629855a218417280b30e62050c4818fcb0c521b22481c11517363ea42e58ff30b8d0ab6029806310c22e6c6c789031bc222ac0298f1f0e621a5c7e9865d0cce0ab412f94ea9207014c0318d8f10c2532c05987310c42189c2a6875f05ca1a5c690865d0cc6199ca75801b04be0ab42fb92f91c8a0c2a47fd149138923ee0488bc68c53532c3988e4106f618a434b48df8eb60e3245fc09115c9218609588bf0b662b7c43048bf8e4e551a430c12b17fa2184444c7d315a121862328b4e855b018c15586970cd6003a059d43b016641e41ae82ac8fa7489c9f542098e42552a059c0b304120ab41ae934e85cb532c02982270ee61c841bd9519018a035c1e1887b05c9082602980b3012245e4104449fa54a3dfa185c09113250ab60598ae084130ab41279389049e097c612826106f600b439893550d2e1cd41788208855b0dfc09587270e420d7c9c492a50b6509ce04889d88167014c059907904b21c9c390835d04e6127c1858e41140a006c3e982ac901b4b9c9be47d38ee6216c06c94d7094a19fc3b88ee100c5127e12c867d28fd0c2e05990790e4e0d7c9c487210e4a1aec12b42738e623a848e980ff018e037a12bc85b088a127c2508d1084131cd442d40b38412097c059825704e619fc12780530e6a122418587531efe00c42d081110fa61e7c42d4273844e09cc39087530e9d1f4e83380d9039e518a3cfc4a5239e413c06d823e8617097c18542578412097c05982570d6a09cc3b8824f00a60884398830b1efe00c431481110f3e47b496595148f3f0a84690829b051a12a2185c02d028509ce39882270e4e1c84392835d1efe546422294fa84af0824130825f049e1a5c39882571efe18a212bc59f04ae1a5a059c209054209cc104824f271202cc35a825f0d3e18dc18584ed23fe1b8e37d86aa8d3f11949a191fe8617014c016835d077e0c841109275061610f469089a5044225bc32ccafb1a750c2e01683bf039e0c842e540b384e60824127938900a6088403180b30615146e35a90c90d5502ce31b802d02c6035c06280d9059a0e8c3e980b30b16408c6c744a9a57a1eac4c54453805a0692139c209049e097c13082728787035c0628358877f068c8334321822e3c841ee4273a71218dc612873106f618a439487350d2d08261bf818f02261c9c390835f041209cc720804325462c3c43d92f91e2109ce1048e410086006c029818f06fe0d7c39287210e4e044c13980c502c6014c0c782ad84420c2a139c22104e60ab4185cd2113290b961ac93fe855b045c15b8e9684e709cc0b1927c84e7035c06c82cd06b2391415586650dcd08261bf82092a0e1be2104c37f031e0d7c9c482090e4a1c84393873104e61ad4a7d84e909c61cc41bf87270e4a1c840c786b529f63f3c089806305ca031415642e582c61814a1542ad86fe0d7c39887270e4a1c840c786b529f6408c254858b001d09ce1bf835f27120dfc39287210e4e063c3988265088a1284a7d86970ea61f32132c17106fd082627693ea80a7014c1df82091c6a0c2c19f800d00f608640c281e50536371a104c053079a08241328bc684e352945af426580a6099409b8899077e0824940818f04861d04432907f177509a696892fd006109965708209801a1a4c104900500a62204017813323423e2413284ed04d209c41eb85f084e300b4017886084cb014c0068265026e1a545d18b910ba22dca132c00d077e) (ReplayFast.packedGroup 6 0xb436f90af267a081c33f8142840f100c28a80b7a60206fa038c0710d2201c434a80710d1601d405b813d08fd02de038867f040e02dc03a4271818e032437340b78dbe1cc405b837f049e097c093826522de09c4a8e42658dbe0a643528699019a166a05bc7270e4a02da038c075025e01c20b8cadd15ca2b2c6b89402816f113c8b7951c80e301c40b8907880e3014c03a8401016e01c20e9c6370a3502de09e87310d261bf4343877108fe018c6c782af1d420dfc06380c5024e1c9c39093b102c602da061c31906b101c6103807500e21a0436f80c3099a0a841bf87270e4a0d7c227916f0025030e038868d00ea04f4061845104ca090c33a824309b1030e2688545018501c603a813d040e1cc42c48abd09d20a84750837f0182031c03890af024e1c9c390872506be547416681d31dfa113a274c0530e62363c23f900b009e1924240926108822b94130809106fe1c840e944d995ba4f84572449191de1732223cadd15ca2b2c22c93e087632cdc031420780ea023c103951c855f1d7403182a11b1d081e0598ae08187530434086e6816f02dc37e8588816f014c6c791d31fe20a9c14a82a1257a1eac6e58a20816713b4568407581660d74398900500ea220406182f1088e0abc05b802d1346014c1038d370762035c1df85bb0bd5081e06180b3200a01d4440835d0e62442c059900500ea22040618447055e17ac02980750166268c15780b7200a2204061843d0e6204cc1ae802d28f60bc433782070a42153c1df80d71041114e59093f11895081e0568f0924ad030e15780b3200a01d4440802d06ba014c06187d52a520efa061c2af016e02cc8028075110200bc09980531f12030c34a845f089e18dc47d40c38166401403a8133110200b41ae80b71132268c02982070e3a1cd4061807702ea54a42e583bf237a443447d82c90745030e0298075026602cc4d190051102226405b8207005e3e24157802d06ba54a41df85eb0b7e06147aa91b91152030c1d842af816e02cc8028075110200b44d1835d0266014c6d984e10762035c1df4207a00a00bc7c4835d0e62470c6ad85c30e5251ec31b83b1018e1d5c05686bf1fae1c1a05bc075016e081c34a80b3200a2204016835d00a6114c1df87d509da23ea103c0b7040e0aba1d5c5d516e5081e059835d0e62401403a888105e21114016889900a6199c3e5869705ea081c314438d805a23cc2e5930f039e231483342af80ea0e340598899026e063c39882a1055d0e3605b87cb016601d444c90051e261a5a05bc0b70d2202dc34980b3200a01d4440835d016e226409b847f00a6063c39882a100c60abc17885c1030a40ac92d8ee0855f0bd44d540b780ea02cc05b8695031e2264802888106ba1cc415082af0e6a0bc2157c589026e1f3a138c735243502de059900500ea22044d18053016e53041d886370b12132c263886109d102de02980750166268c802888111320e3434b818f054213a4253829b005e0d746d58137026602d41218435005a0594398849908a61d748338451087e356c13880b70d960eac3228bc9178e0abca6783ff114e16fc698853709b2209484390a1092235745b143ab87562e3205bc0b70c8a2f2458394650bca2f02157ca2515562abc55982af13d919162e89402816f0eac05b8b88875725345bf42af81261584322427187560abc3d68d5d0efa20441388f930a761242138c7ad0d8602dc2d78837107e1ddc3238270816f2df405b918489d300b41ae83bf08a71264a94438d80ea553c05940b796f22e242b08b4a816701d409980b320f21c9c3908725016e1a1c33d86c51dda477ca9e843f087a114c44d838d1a21114e0998259113a1b14485907906be1c84393942916ed09a65728acb157a249c44940b780ea02cc12c907906be04cc22988df04d202da1c6c5510b8502de03a80b304b2114c83c869506be04cc05b838d0ea6242c16a80c701ae036c8188eca816f01d409980b304b21aec48590790e421c9409b8453229a54f433f817d057a1a4423f80b70d5613b427489391a820a9c17f493985560d1c40a815b20c502de39287270d4e02dc373445380a623ec03a80b320f21aec8a6813306be114c568490ba83e0be222ac45500c509a61348ad088ab2b745728acb124e39f2185c90b08aa2df20a1c0530eca452a059c07501660c2c5708137026636cc8b581432a7a093c31b8924893b17dc992430b80ea04cc398830b04c20dfc09187270e421c941af81d315c10c2e56e8ae106161a5424e82431271114ea9e924108a524e67d88ae4861702cc3e58075026e11fc031830b124f2b942ea8aca893b01d4099849d06fd0c2eaae8cf8816702cc570414386fe04cc39387210e4a050a059c0b300ea19fc34891570e6a1d4c1858927049e097c837808d004a03342cd916e924f0dfc09181330e4a0d7c8b7803086171cc4017802d003618dc2cf82d1061653ec06b80db088a4212430c4ed0b46113a059c05311f602cc03a886104be093c6d98927124902ce57280b310c2098456e8acb158a1bc456b426984d24b44012906e924f18dc476906e924b1ae40c48ef30d55127639383610939115622a845916bd242e22b8459169521861bf872700ea04cc0918ae500a6024424ecad106174e8404784ed2a790b967cf8b1a83a71be435b880529f5050e3988db30d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48120e5cb53233e2e62011c07105260a7c15281e7078a0f1c029837900464b741128634804711541e094cb06f21cc41b79005048e018c01181cb05a64e9483388ad29610b4e18583c105a6357c6c783050cba198c33390c329d6011c24784e913b1123e7c68edd1be63cf484e8f8a83970c840e54023848e018c1e0848f0afe12fc4ec80231f561b1c30b82ff008e3fea011c063064248c49a48023008e13a470e8b311a3e0b7c52d44bf8782018c247832112461ae47e58fcd097e277c274c5d7171912fe2e586631b0e50244ef8e1d1662347c16f8a60891f363c32e866709d253ac95c87530d721b1c023861f24622314290424786420f040488063048e072e0e593a520ce52c42fb85cb0cce4b620e5c6311b1e198c333872903961aac3a985b50c3d091e04889230c620f0435c8f0909d2154c30e82470917011ca3c424789f20244491806306420f0489b955f09164d241239066891702444918017077e091e0e0824709162e4c25f8d7d095a37cc2478edc897f354c6bb848f1a39091e3a388630ff221ac40e84bf11fe38745988d1f01320b7c3c6878f14461f143f582471d0e3dc41c344e98a4e011c91041e780e20f1c0f3869689b312bc031441d883a25b20f3c0710552079a254c071089f0f1c47d4447a00a4e220f3c071078e014c0f387650e623c2447d41e780e20a4c14f82a500a60f1c1e287310b12079c3b8847f00c6363c32e86630cce113c0488747239a2194254835d10a60bc4009844689532b2c56e920908b23cf45b7444f9e0a0c2c7c641e783ce01c2223c22112de31ca0f3c73903cd0d861b08ae486ff2b2c56e845906fd0f065cd8dce86ff2b944ca8add0c7e178440f43618e8221944248add233e2b12132c11711da1dcc15b8d9105320364413421da9c608743134257901a265203ac63900e9082697d835882e304fc87c412f95ba116456540b3a126149203ac29904ca02346eb407180ea01c4059812f0e6227fa097c05300e21f2c39880b316a222fa059c171031e098403a813d00e202cc34a805306ba04bc190929b20f24014a8e84990b963ea40e79067037623ec0e782a10d2a090c690820905920f6c18b89df12fa16e478a42098ae6037414d8108816705c40c780b300e209843e5869682e301c43e5817100e21f2c03a8257027a0dfc130812f00e20d84a8e914522d608221b0c07504ae04f4093837f04be0984127812f00e200a41d88361059a08265728acb132a1764104436180ea095c1bf813d04c2090c1b08062876317dc4534361924e111a12bc075025e01d403887270e421f2c059872522de547400d94d30d2e1adc12b42cd88be1ae427185770a3d08263a084d910c902ce03a80b3024e0dfc12f824f0cf61ce4038813d0f96014c3408625011a00a4044808f0182032c06680cf1d9e12141048663059908263e5806305424a6439194111c7a1b9435c84ff001d02ce03a812f0166014c03887cb00ea0824a8e82cda39a08960488952816701d433180b2816f17dc2e140b3825e0d843938739254501c6038835d00ea4014a8e812f064241e44468637016602dc35a86ab03a6377422285ca83a706642d184ed0be102de038807506ba41e444690052a3a18dc39880ed016d050e06d904a81db167c78740b780e2063c130900506ba01d409e812f049e097ca8e9079111a18dc05982a1016e1a5c146829b00a60c84121849910ce03b4282935d0b96073c7fb8225080e348443d84a881db0d74433869709320c846ee85ca816f1cc491040b381661a54059807100ea0d7483c888d06ba014c39886930d021d9407683db0d3a1d5a059c07500e202cc348835d20f2223480280530e6219fc13880ed07ba54cc05b81bb0a8a463475d40ed9db20c9482540b780ea01c409e80b30d22063c130847f0cfe09c4802951d06ba41e4446863707b654cc4a7854f261d02ce03a807106ba41e40c78261200a54740298731054202cc37d87bc81671a5c3b286630cb63aec22083b080e301d4038951d00a6081a038c0b300e2014c03a80ed15c2006c016802f1a6e1ad40e98dd709da02da076c67d01d902de16680c701ae02c405b40b380e202cc69b8ae0816702cc24c807500e202cc0a184a115c2112444d86ab0d2e1d4c24440b381662b820b8c05311f502ce038863701661aac3a9848900e218dc05986ab0d761414305802f25f201d444d82cd018e006c05883c100a600b406b80b70b46113c09e8451099a0aac1218170816f100c05b43c18d2e006c01680290781136656e8acb24122b02038c07500e223b4a8e4207825e490a038c07500e2050c0178449040e13643488053117d13668df851b01db096409780ec840f01c401788b500ea081c26c86630dbd136634a84490286153c39884a104e23f44688875322ae1cd475082f106f60aaa103c071040e128436f420780e210f4103835f84c21be2103c0710cc6126434b4143811e1114a8e407180ea01c40a182070d7e452c38085230a3e0224053951d09b22b82103c14300e201d4103835f0cfe1b7a1afc68b06be013c09e84d90d2a121226cc02f005a110c22f892504b2143438288c286bf1ae499d8cb32a3a0c6631b82afa9560e8a103c05300e21cc43b28f09117d050e0388143227201d40298071011e5474271809109c22e720a1c07500a6023ca8e84e309c2) (ReplayFast.packedGroup 6 0x1f6431b951d000e07c41ad8127031e0ddc113806486ef1cc40f8800706b6049c802818f049e097c4e48880824f2b441df825f000e1cf41f3812706ed0f9e398800706560f9c1ad83bf049e097c3ec86370e46090c33085f7093a4ce488443e7800e0d6c029873102660efc1278123075e1f642028298878b093c92081a51d090efe9e38006871b554c3188920827307dc09c435fa2be0d7a1bbc35b0e6245141bb437f8aa234421b0c053075e527c13e931f1f3a3a5a19cc72326710cae0f88cdc84b3162496f8acc83e30eb400341efa00a04fc9c486b90d3d06d64b49374827307bc4f140238bbe3edc2b088a4800f001c34380530046001c09c8071078e2b9404886b50d26370c22a413980a601c41e388fb00e20f1c0298023000e1bac1e2813904b20d240f88ae5132a2aec56b81f70bbe0b5c47588e7154e0f9c1f48fb71f0221b442281b513e2230c56286150ac6155c82241b583ee177c2ac81b483e307c40118ad683e301c41e3802315ca001c038805300460f140f883218bb6095e349806283e307c455d413980e20f1c0298023078a04e45168ad7132a2b942ef8abb03ee2a9c47588e707d21d147c0886d108a184430a852f0bea0caa09cc071078e008c572813900e20f1c00383c504ae04f4167c6930ee1095e038805300460f1455d8ad703e31d14437880b082207dc4ca41e789ca4ca469c41e5a01e2b4209cc071078e008c00383c502721a4c0318ad106c21f4c3b84139804601c41e383c5027238a412b41cb83e2103c0fb8a0c827304e401194cd004601c41e38063078a0dfa09ccad10047008c02983390951008e003868700a612a40f3813d0e62079c00386b51fb2014c1c68071078a0d740f283c7027218dc01187710932172c0e78ddd21661aaa011c1e700e20f1c029838d00462e8a09cc4e903cd008e003869300a6079c1c6813900461d1443288490396018a011c05306ba001c36c92130d4e01c41e287310d6a008c0f290050f4e1c0428f85231efa0284a938e1a8273079c39880070d6a3f64029838d004601c41e2835d03ca401409c812705320b3c35541e7804601c41e2805306420efc1ae911d01b2079c2a585510056113ca6543ab8756018a1dfc321000e1cc442c42d382fa0b4a190c071078e014c1e2800700461a4c154832111f509a6918826929610c863988b510d6a0c821afc29927950c861ae9005064204ac09f8dd705320b2c3559389088a201427184ed077e49d41af440f933a07c44fb435f8442018c4b78857180212dc482432183ca2e6c9c086ab209e172c0e788ef20cd0b3e6ee904f0b9509a606b82cf28b5008e33e800780a612a4003802315c5001e0118071078e001c5724265a37a139468840078046001c346835f00e20f1c132813d08a209a2132c05300e20f1c003867b004618ac35b868d06be0f14190847d08d211dc1324321864201c4003867b0e8621bc4058023054a18ac35b868d06be0f1427f8e8b2036226c68880d90aa205445684265848e1cc409582648643014c0118aba84cb09943ab87650b9612742fe8826804701c41e380231792008c003826100a618ac1ae832128461a341af8071078a1d0c43288350a0a2cfc4ee85e1081e0e345d0440f93ba013c50c840f1d191416027942315d2266c2f08505100a00c4234844117364a7457e450588a204ac2d78af68047001c1af8261009e014c315835d06420ce4a11868d00e20f1c1e280230a0a2014018846908822e6c94e8ba28a0b04ac08a81111116402a207c3e507ba0444a8793488047013ca11874310ca21ac43788350eee202c011840f100a00c444d84670d960cbc51d917f147d103e1ae812702220f741f2840e8047013c228942315d6267c2f08023006211a45cd81d315fd008e09585a915f1001e0298071078e23ec03883c7000e2b94011800715ba2534228905915a1103e2078411066225f40f789e689ff28b419895568047001c03883c715ca01c400383c5132a4c3456540078672001c09e80530672001c1c68071078e008c5d144e986ba4014038805306fa04e4093801305320c8224fc45b0b5a45c21c6c35d033254ac47a40238672001c1ae90050046014c03883c7078a1cc41be8139024e0a64190801317321d0c4328849071a0b3424f438d8e86219442487651e120e3424fc4ff16e5123e4dc89c50de227421c6c9bd093d0ce61ae805304b20b0c491833924250c8642982cb05a709dc90941e5822e419c0f283dc800f0d7480282d3004601c41e283c700a60a9414f829305520c84003812b027e0a6442993892a8a12641c6400786ba1cc400384e927be123c50d8a6117922c4c5b883310126306a247c74310ca21bc424880b091e13fc4e29549171513fe8a491710bb226e2274c577097e4d2483383dd07c2031406c81cf1c0e188225fc04f008e240a003c4a7044225bc0038a6117922c4c1988c5e800f25bc3b282210e862194435886d10de21343bc88451016123c78493df20fe303c62c8c5f17d202043ff8059060a0b7c5798a5926fe25f4513800714a5123e50a8a2f1619113e75483be878352b406e43798b522e2a169c6810045091e8278f7d0d55008e03883c70d2e01c41548022844b18c413d946c804701c4029844f004601c41bc837d027a0f1c1498455027218c4398900510a648820f3c0db0286)) (q (ReplayFast.packedGroup 6 0x89c44383c7077e01dc1e5950b00c501de35b94230e5a01dc19f8351054e33a406e815b269501de1e486b70c561be4346867b048e1a1c1e282ab2a2a3b6403b8dad26a50f2e1d686870cf6089c44386b70c56344426986f908fa001c0a092ad04c317cc37c84510d1a09843a188650a06018a1dfc8870d6e18ac68884d30df21624228874110ca20a41df8b6f176a434c03143bf80c6342c2b283be878f1adc315817d263a09dc77f43c587920aac0bf842a877f2ccc2af8b5a844f1a341e283ad077e018a0b1c62b0d6e209c06c8163044e172c2a8889a878b1a1c1d6868d0b12342c58b8b90875b1adc05b83ab8e5a3f1a0cdc45124b102de04886b70cf61a1c37c819b016e18ac0a882d315a105462728249291234442a880d902a10b4e161883c834b5054758419b833602dc0d280910df2097c39f868d05e106960488007016e1a3437c819b24c21cb4169859d0c56097c805836d0e521ce435b82470d0e06c417f82a5054e06942c483aa834b16740d2849c8363012c0578271024d066e05b82d30e7e001c04886f90d6e18aca118c5108d2242c44382c123ee00c41e8819b03610eae7af8d811ed212c455e42d381221be4003868d26c602dc048862b0d6e1be40f88c51284611a4018873f0e5a1a1c33d8827024a3784169838d8eca1d5a169c10f1f51097e51c804b294d06c67ea81b0816f19ec34380910df2114435b862b05a602dc23683af0756496205bc38d05a6097c04886b70df218ac39f868d0756091c05b925a871b1d04435877710ca20d404886f908a20b4c34683a0816f1c8439380b685a7097c04886f90d6e18aca11873f1f6611c4234847d1d060b4c8ff849d0ec90b4e41384ff01b608f477f425f81221adc37c862b071a0b4c12f846d075e0eaa12fc2d3071a1a343a1886b0eee53bc12f42d381221be4238847d08d218ac7d9838d000e1adc16983ad00c6176c5da43bf8bb62e42169c24705a6209c06d80c90bfa3bfc2e58ffd021e4f4c25442d38b2a12743ea8f1b1c9e0b4c42943ad8e8621ac3bb80631cd6287c5408a4314e50e3604886f908a21adc315838d24b20eb41d7c4e50492344413885450ed50eb61c680910df21a343a0886b0eee219441a8451074316a412f438d800e024431586f9071a1cfc234942319ba0f44149885323ed0ce642594a509a60ce21c6c0910d6e1cfcaa18cdd01221be423484710c563ecc35b80070e7e0f4424e93d303020d867d4882686bb1744350435b85821bfa19cc6cb11350bc64938abc84c32c7481d8b5a84bf2be45c58a47169a290c593424f858a4c9a113c827275a03644d74207aabe2c9c2ec89b083e30b0441e41ef9ab603b20c7c027005218ea099c2990d724cea095d4c31c0a189a091c4df01b903b67f2842280e316247b440658e461aaa029cba7142607cc585400780ca1ce40298007075a0d6c14083a1080a01941ad8731075a0a04341928302be0f2a032c0530e6201941e387cb00e2081ca8e83af06ba03b4a5c826080e3019439a83c70e62048c802835d031e093c12f8f89000e01c41f388808247001c0388123293d01c61df800706b601c40328735078e0a34099407180ca0f1c34887cb00e21f34714859502561d4c0109147079501960328731044e40141ae8007278e093c12f8e1103de53d414c8bc683df01945e38227000e40149e3825f049e3e24860807100ca07bc19c93491115060e161890c827f11ec32840718e6207c409f83af200a0d740c7951d20f2093c12f818300e21f2ca3942618c6e22320c1c13f03e20ebc0c7825f049e0d74802951d00ca1cc40388e110c6e2f1a09fc1f10e6204fc802835d031e41e4127826104be060c92080710e7a38441b090070c760bc41c693d526910e3609f81f100e21cf4398835d031e4014127826106c240cc82e8bfc86c304fc0f88071071a063a134c6f514a1060e0f8813f06ba41e40c7824f04d20e34038413f95a207c403882270e6e04fc1b08133051a060a113c06515c904fe0f880710e7a2b441ad8731025604fc22a915f00e20f149e3413380e20d6c11383a48247048c13c827d026513fe16880db104d13a613c827d05a112a6046817d05320824155445589e2470c9f5444f8582242a032c0652182001a223c0311f12043c2e3440f9472011ca5343e993662682032c06529aa001a1d7c3e915c104ce39e835b00a61cc409983af02ba101498f8e111f1200c422485cc87d30efc00381f1071b0e3412f824f06b6014c398873d0fb20e941d0863702be1014742438d851a0efa1bbce1b0d590ce60918338855f0a641578030867304cc1ad80530e620ebca4f840504f20a64708432b867251320b8c03109da0ad2093cdd7011a0a649668030823704041554065800e0d6c032838d000e01941ad873d278e093c093811b005218ec4904127800e01949e3824f025604fc39e835b06be248431b8299088e237208dc12b027e1cc40188d5b02e10196003835b03e2014c39880650e760a04aa983a10c62046c941840507950196195800706b607c4398806506ee1cf41f49005031e401c72490330796097c4cc819107f6356c178888d024e443a1f4c06515c10f9e17893d486ef001c099835b00a61cc439e83af293e0574091840504f2491c1788030824f15cc3ae4065800e0d6c0f88731024e40140c7824f04be) (q (ReplayFast.packedGroup 6 0x13fe27f8a3a8a0312f451644ffa33e28fa256c4ad19ed13c65d886f1170d134e35d8923294e3ae404480a509a63984a6e8725053206547cc43c1a2c243ec1e044e98e5e4aaa269c2c30f020f7c8ca854b0a0112a635d82c31cc6516c36d8efe86731aec19c44579f0e28fa211cf87084510ee3b0894a8847294c51f86f1148d0fee3fb9176878b25f451f8929148d0eae22b806286c31d84829427f93d6024c540426184fe10ea03bc1b11cc2108a022c67b00131cfc0048077008a1a1c13087651c023962130c73f0d0e1adc03b826100130024570804516722e7c004c00906b20d8437c80070d1a402c98b4361808a18ac34380090d6e1be4107873d02ba4b641b04045808a51040228009000e0e66a1683b486b3508c37c862b08fa0f120b7c27910a5011639f8077008a1a1ca5b80770d0e002402283590d8a1be4315825f02de0e641d0c8271bc217f431085451f7d0e6639e8b3482df4b0431586f92846057439e86c525b220f40f882bd1c86091ca7493d507724c7c9964045808a001c0b7804500120d669008b9e82df4a040b7404586b201dc02286f908a21a1c346873f0ee20e821acc68d06b21be431586b700121cb412386870e7a05741cc872706c63f849d58d6726a50e6639e83b924d20a4414a83aa86b318ac35b80090d0e11d426940458d1a01120d0cde10c65011603b81a109521a1c00483fb06c61be493086b70c56091ca11872d235238444138045019217f41ac85cb071e0e621d0c74710ca21ac41a8777074112a637c92610c561adc3d184a90d62505c9a941a18c561be435b868709d2402c93082d109fe035c0d08f1a89d3002434386f90c561adc39683630e7a46a4394882701b215541ee44d3877213a496144a98e5a2d4223ac363289d01de3468076820f017c083928c88db1654234933708c711f42348ac888ab4fac82c843f09e1113623485b287330e641554423900e058ea238162836308548cb41afa5725172093d1e1218a041e083909a80ef01dc1a281af024e2b820d7c127153a002203bc67b00ed034691080310e4e12842e64077824e00240d781b101a21b1417c807705fe395c1d982ab0262474a1f3c5950e7a057493e43b583be1654a4e9337028106be09380090362034436282f905fe0ecc0d793690856474c0dc82ab2356395a0d7c3f707e206ba068c0d1024e39640d843ab85560e4cab1422787e24bba0d8c00901a2049c570836307e246ac54e86c505fe0ecc7cd842b01ee524a068c00901a20ecc4ad4163842a550476840d18ec6049c00483ab0d7a058c567873d044e057c068419b876a38d20b1c3f10766526a093c0090c56049c37c8469284611f4561412786b618ac37c86b700121cfc346867b0766091c093877102ba4f542e5859d265a178c6d4889a824f1be400481b10336508c37c868d2016498435b867b0d0e18ac0b18f35014a406c093837f114d058ea05868702c506c637c868d0cf64984343800907ce06c41a286b70c564bec39682d106c646a21f3c6b70cf61a34343862b0df20f9c79a8df10192209a1f3c6f92016498431586b7104e13fc06c83e683631a3439680090d6e1be431586870cf6091c8059261076646a42ce83632322180468881b1100a376c02284e905550f9e0d191aa878f08049b943c588d22b0a1adc6b70755089e78d92f1274a068203bc6c50e5a01da0d7c2d50d1a49849254077a3fe50fc1d6846908fa3e9415f82f9083e2822004c1af173e0d6c03b81af0122002457086c51d720664113844d291e013c2848481088241d21adc077035e002472c42f185963e92130c7651ab106be003868700121be43a1845112361d0c5508a81035e2a5a0b1c6b70cf61a3431586f924c20b4406d94e1087e4d12004c72d00121b141e2800900ee098439f94230df218ac33c835b0d1a0bc462894ec8013058c0048b9e82c701dc39686b71f8e18ac37c80090d0e001c39f81630d1a19ec1e3882709fe036c064926106b204c41e8925482c701dc39686b71f8e1a1c31586f900120f9c346867b2016209c06d80c906b21adc37c868d0c5619ec1238827078e17f40b185cb02ea05dc155400980ee00245968090801301dc39686b728461be400484058e8621943f78373077d0f2e5408a4314f50f167e3809084c3098403b86c50e5a3f1c048867922d20efa130c3c5173e0f1403b809104c22b821e2c3c500ee1a1c1e58ad107cf1be423e846928463a0c7d2862b10a619ec1e343cb878a066c37c43c58e8221943f783730e5a01dc35b94230df200241dfc00714d500267e3819903a6013c7408009295a47b21d6c511291d0de62e88b5a8673344c75c88871a720d2c15e82f884c3223410a8199037e52f481c805e844f425497e8199089a523c23a84631c8601747dc8e83057e07a41f98d4e835f21ac3bb886510520ce207fc5d514f502de07f82fe80ef02dc00381af0d8a376c6d7867b068a35040be82ab07920514343822700ee2f12113c0b7035e1a341138261000e05bc03185db1761098605b81af0d8a376c33d8daf0d0e089c346862b0df20b0c2348df10192209c68884d304c24c92113c6c5075506be00380d30e7e1a341d6807724b61a1c37c807708a21d04432883506f21a3437c80770e82219422888351052018c2d48a47140e06bc5a64077875a19ec3468687016e) (ReplayFast.packedGroup 6 0x28fc4be94a50ac21bcc2ef83092726183c3bd8614869b16b450f42078c662a5a0d8c65d2081047e09d88e8820f108c03bc1070c4a153c03b8625068a394c2bd81e908120c741928ae10d7639a4955410780ee54dc0f081070c7a1cfc335410783c2018c3128077068a394ca9b810707e6081c3a38865023e46645c3411fa2c21aec95582c30e361c5c95484a8820f0784312834d0bee2b4203bc76303c218f403b86c923fe041c312854f020e189421d84fe820f078431e80770d921d8c8ff80770c4a34a431291610ec6078408384ff06a20cfc0d88559023e0f040b14107a2c21d8c728893f069a394c1a8833f02c641dc7f540778c4a01dc2a7862503c2041c03b862522c208543b193151ca60f148ff84f10aea4e8c07d9541037e04ec1eb82990af605545fe93ad0d6515ee94686248aeb06640e9915902763a0c2bd44f180ee189472983f307ea45840f0873f1cc206c41eb805f0a8a41dca0286b280ef1894278807708770d4419f81b10876058c0f1928c887706c48b09427078215cc94a407789e218948b082150ec6394c58184ff0c46017c0f4858500ee36b40d88cf5087513fe98a83c489e318940f084f106a20cfc27f455983c624fa27fd1610ec634e40b185ff127d058e0d88163080513c6312916103c24c547298b03069a07a420483c5018e0c7419281b100ee10ee2f394cf032e1acc09d863900610f161e285b8869b2c0c8b087631ca224fc42e41e18c4a0d340f0843b0e5e0d8457043438bea29920f0c34d0ec252d4312834d0e5e0d84694834d0c4a0d4c72991610ec20d0c58181b103c2544c03b434d8ab20d342788b6a869b18942ac863d09fe265c1a68e530b1627fc1fa83f30e3615d460b8e510cfa52ba2c5c625069a394c77a928b0c7a265c1a18b03053e0d3472982152406456c71f927a8ab318f431284ff132e1a7c349867d0c4a3dec945873f0c7a11fc3b8874110d62134350806306861a7403e8b030b16305c4dd86cb0cae15645b246a18d821d84269829f19b61d5a34ec761069a1b049b282011c361d5c60b879d0d391a7e33e928b0d820d343b08693042a394c3f487190e2a1c5c95d869f1d72027c98c469f815e03743eb81e91f2e518a27fc69309fd108e211839889ff189494584fe8d3b1c5c66d8d0125760aa42c589ba89ff13fc1038ee48d371ae45fe93a724721a6612681f08c8b165c8af922f0e5e1ae47148f37271a3f1c322819f1fae03ec46d42e98586248ca5383a3011202a47418a0902860ba2347ceb50a3d19d67358a6a86430c8453546678586484a331c74710ca466452046618fe2246232ec2cb141119162cb8847201d18d63a188650fde16b41b98a1e8c4b001c73586248c534bf42cd46258c4a2a7c13f88cb14d6166c54846259cd62a7c13f894d08a22a44245d1370916403a30bcf8714b917d67c38a268b8341fc5348245145116fe1e4807b068a0be434090888b531b2c964459b89ca52243c087230a2915665d586f11701116e77c814088af0da42cd43e7800e011413f8e6b15350e762b093b8872b18c489243219f0e28b213fc27f1cd6001c540427f800e253422d8e6b0b822a2205ac5db253d02be35a80d7063a0dda039c073008a09fc2df8ba90642177c2ed89d700c604d434080af14ae02d40228b6117521a4c5df8561266201ec1e4894705560e548f2855907cd0e560be88d918fd0c86022800722d22a6a13fc61700e609fc1908b5b0bb61a0458e432184fe1a0419080730c2e16fc0228395068a2ec44918888864309fc34080730c2e16fc00383210c6a0e562ed80628643492454b427f80e6185c2df800704fe2a045ad85df0bb626e458e8457015f01ec1e4813506420d141e482ab23de05f405782f90ea61c42190c5a923ba17d213fce6b0c2e18942ed8629064216fc39780071542232c53d856100f61654092813504fe0f240038345072a0aac3658a9f0d763cd414c82f90d5602bc0be839d206909fe2b08a1f016a09fc617891d1521189603985bf000e2a5c3128635941e294c122809318263d8c82c8b908c5301cc30b85bf000e18a42ef894d08a241644e346299cd62a5a1f3d05907cd0c862df925100e6185c31483210c673e1c5294629800e2a5c2ed868e8c4b2b5c2078bb08c2f45a42df800715221d0446391ac8b7f01cc02285bf194218460038a9a8beb0d141558ddb05ee42d4a4d83d723550de61bc8b4c8b7f39ac003807307332a5c0cdca890de22a02093c97f14e901ce2df8073073208642d4812703350e662fa85bf07664d9c1cc860b8ec61cf45fe93bf03be11840a0802b004a043c2238f0b0bfa494a1ccc5f50b7e4d9c022950c80e716fc9b3867d0c161a4c1cc869304320ecc9c3856300e6052207fca89150203fc3d9460b8b7e4d9c02285f50d2654322fac5bf26ce05122dfc7630b7e544c2f2ce6b0bc7001c54845c18e8646b42289059152116fe0228e6b000e2a6c54490e7150116e64c48a8912522a021e2cf87078916be080858c8b5b3e1c54845a98772518226ac02909a9166e31c88528b33009c45d4563805a53622afc72f1e110e8e31b83a2804316640104559a3764f5a2abc0071f41153e8b090268a430f4c34d401f808e007a28dd17d114d14564808505910a1c32281c5d11e010ba607c82e889ff212428185b709fd140e540919f00c5)))) (q (q (ReplayFast.packedGroup 6 0xb5c0558fab06bb336c61882a91a96300a1a6c2070122189431a832106230e14391831086971d1c43291990cc63e1c5414343853e4e42132c12d024201ea10dc5c110c9081e003805683cb4bfc28d412389c6117c31b927280f30d7453c406f8d72036c26f823f00bf1ae426f85450a3d015e02b806f0e5e017c363922f1f8e189402b806f0e5e017c363874310ca212403c812308a233a49a088c28247189403c805700de017c65982750a7e38a47a1407980ae1894037872f00be1d0c432915d027604a403c84650b6200c40918299058251548c589070312152c7e882330cb5048e36380ab153e24d48c140798c4a01bc02b805f025204ec8ae874310ca32cc03c84e300620b041e2407984ea32cc29f80ab037e457403c81910696230c121840880f309d4659853f1c52204c2c8918b1186031c82f405f80de015c917862500be0854037872f00ae18f40f28d2928fa257c2108427248a01e431b813b036101e6397821528fa10849228ce904220834100812300f20f044a784e3027628220f2c0570c4a017c10a81e500de11e4232846b11da080409481b720da16c41eb86b905324e341a1927d1c8e1ce43cf41e580ae189402f8215042201bc0de834d0d72273429384df1f79017e037872f0c4a015c0f2820700be145c7e3420797fa01ba0f2c62500ae01bc09d915d0e5e1cfc31e81311c520f4c35c836103ca191410384651d0606c496e8f2107e60fd410d82470686172a10dc71d0435081e714812905321a5c96e8e8309c63e420f2c74310ca212475a81e483eb1ae413241e580ae01bc397862507a638a41b0813b22ba04a414c81e529ae081c0dd81f4840f06fc80c820687af185c54f43d38c4a22341a6421b8e5e04a409d829904360b2c1e98c2511a1041e088931680df18f4312805700de041c1eb86c70156376c12184138e862194204d183153d0fb62288fac87af08346c4821104021b1c05583451bb6462c15e80dd09be32cc962856d212234dc90541078c4a015c03780ab037e041c6ff83c5868a462a083c62500ae01bc05586c7020d0e1e7cb931720a9041e1a28ddb08560f2498c406f820e18940378e58869b27d454f407b9a6e4344165803080f31b6c091406f8e7e041c03780570d72189431e832100f208346c4807b0e2e18dc31c8631084241041c3846f0d2d01ee1068d890422080409186db00f610649719417078101ee1068d890402084409186b9069a0f14214833f2202203c9af84df00f50f16106820104221b6c1e08769036e0f7a1e0c6b903120b2c86c817d0a3e4e141eb434d84021ae42138f090e36471c1ee90d9129e01ee0dc852280f30c8403780570d72189439f863d069a1c9438b90170c7218c46d583c50836107c03c807b009a09aa03dc2ab00f6501203cc6b90e2e0f1420f901708361c94761863907da0aaca0284cd00f20f0426f8e6087db1f8498c43d785562fe41e043c58e4a3b0c31c86372082013c1c343c18a4a147c26791d2870f18e431b87250d720f6c8cd86a90a490e16272929c86f31cfc9bf8f870f6217642ef8a84869b041c312805706420c441a68a4c82471ae486886ab26ba048a1a6c10700ae189419083110b590d0e35c86052166504a188c4e5049237540cc952f12110b1e35c84e504920b1c36d8d10858f13940c985ee840f1ae48288189124a1aac16385450db61b9a0fad137080501be02b81070c4a1ae43b09017289a0d8438d86eb081606a439f863d0d260d4c945867d150e4aec66d8cc7053e0a4c1548c8f194a300c01b87ff060a03ac618833700de028405387e7196e42849a681f51cc24d748788c2b07b907d635c83190f3e12140aac4ad1a01041e3128057020e02ac36382152a6e4c646ed410780ae1894083805f0aee053e03185d515123e1c52341078c4a104c08386250ec6015c35c8fb5029e1d1c43285b702aa07d42828a4c82ab1d1c43285b70c4a1d8c35c9017040e05540fa42078ec61ae47da8f371451053e312876300ae1ae47da9017020e1d044358777029e07d40aa8505152107d679c82a51ca505560f48409063a0c94868414f8c4a1d8c02b86b91f6a405c08382151ca23e0c79b85530aee15bc54793b90dde0ca43658e5321a21aac71f9409037d041e3128057042a37042be86bf22c20d4c6a88e5319ea02840aa4077a552398202bc077020e015c0f0814f06f107868718bfc829f189439f925b0e8621940a7848f0bbe24a45bd4057820e18943a388651092015c56281f516d5015e0f080770e8e21b442288630ff221ac3bb88651052041c16b840b040e0c441a1850728961bcc72594a50a7a072418480ef0666411c3f1805700b2234c3fe83ed07090d0e312874710ca21240fa8bb08623078408382070e8e21b4422886b0eee219441482d708160c44283944b0de6392ca52853d03920c2407788e7208d0c4603b8ad6840f1d1c43288490c4a2b8c5e281f5a30e134a0a7c3450792083421987530b7e090c83f410783c201dc2058625020e0f941a182070e8621ac431886d0eee1fe44228423026219d41a68f87070e22e452f88bd147e25f41c494a50ac21bcc2ef814f27260c440fa8614869b2a044c48aa10ac2177c1a68ebf0c1d041e31281070262041c0f080770c4a102c1a1874310d621b43bb8845040e19d4446811f069a3e1c45c8a5f117a) (ReplayFast.packedGroup 6 0xa6c0a042c792b61024163910088130fe4a0343ed8dba182c1da43eb89c632ca14dc367021e0a6a1e2c04928f10dfe03183799b9248321bbc3ab24d9030e13880c286c31afca45836124ae35421b0c6bf2916037469f876a85cb0b945d98b2316790d7689d890a868716640184321849a4c8a166c6b91e6e13941a642c78b3a43ea14dc2810d050a160ae911f247a0a146c9427b86ca40b20b7c36302dd099635a8376844b1c24291421b85820792104c08d01120bea0fdc73d0ac649f42cf803083cf34e426a9048829f38a4a164133854e0a844614127811a4ef2057d45721f100f631280af01560b5c01e8207012206a41a488c30f42100409386eb0dfa0bd414f82a119c232e45f88c1d199a0c4c01a8d98824f02bc01e86250692230c12183ed04e902be01e80af0af215f40938d2d150d049e1038127000e00f4057873f02660f4466d82f482671894103801d007a02bc04886fd05ea1c5c1324127840e024401e80af04361bf4124871705e902be01e80af040e024435c8dc3040e001c099873f012200f405783d10d26049c35c8cdb1fb104ce057803d13221892057c207012200f431286b9015e48cc0998ad1065613940f391330db2065c14c82488267252c00e86fb1a6e3e94178863921a102be057800706f202bc39f8207000e4a82091c0291b9e4cea057c123007a081c04886b90c4a18f409680af090a3bac01483191a6e138c2cf86fb0a46414c72e80a10e36170c0e78e1a815f081c04880070d724cec312812d040e1d0c432803d01221ae4807851f205e138c2e0812103623a0c81482cb026602bc90941238d2600f6091820701221ae4312814f03f618940a780ab007a048c1038091041208942bb80630baa178414d898e844b45ac0038275258a137c083820304f5041e0558107037d08260918207012245ac312814f015618f4107812d037e048414c83210aee0a6c80891b3034e078c9be85cb1dd632cc271904f242e0894018414f829e0b1c10481230e5e081c04886b90c4a3f347e58bfd1f8a3bbc8564209858e0b3410380210246024435c86250abe1d0c43288490b2a082483681bd0c361714291420997fa1ae491980210c4245747d283c5005617f42ff82090a2606fc20184091d064b72166ce29058f053c003803d0246049c2bb803d000e053c16381268437001c10d412792e63e1c09342c78686001c34082070122048c808862522d61ae42118203059a0b1c30f821b1d0610848334343840e024409184bf0c420b340038681058f048c2ff85fd040e0244808916b0c4a102410dc21b0e85082635c868e829f18940988123041215dc003814f007908263128131007a001c0a78625024604b41038091059a450c95f83c502420a6435c8681069a137c1bf8ad0807b048c10380910d721894104803d03f71cbc01081fb1f9a09d49629233011e13947d2824d0c7207c20fdc02122ba04ec0948fa5242e07061608906807b189410480ab000e048c303820701221ae439f916b007a0f4466d8fab0382080c7e6918d04f5070605581a9037e4c6474d811113f2045c76b8d8107d638e201ec625041202ac16b81230c0e081c04886b903520594107812d037e044414c83210aa615dc2b7857f00c60a6c1ae8fcb0e8e0b1c4358403103a07041a18de91d3607ec6a5803d09810d2e39f841e86431ae413a92c50a1a139434c427b9ac63f5415e918a8413048c1a5827b0412186430e89c284130d2c010820701221ae439f86250642107c716820902763e94741920f0596484a104c20701221ae439f812306c20c8420f863104f615fc104800707a2100495e8a2d1f0e299a13dc34b0042081c048873f0c4a048c1b08321083e18c435c8e2d000e48cc7d2802b241e09ec21382030426358c36d9470884f081c39f83d1024602443128621056e109c0d888b300f5109e10384010f5628b47c38a648697081c003832100c6024409190110695107e31e8696864338a434081230c4a107c10182070e7e001c1b083d119b602448b58577059a1ae43ab83210842419c7418423814e34f2210c577059a1ae40dc819529324634237837e883f081c0038123012245ac2bb8625059a18842fe85ff064212fc204ce8306fe065483343d38d72148c355818901421f721b0c3610246081c808809086c31894098836100c6001c1a543618246189410380910aee04c495f916b025a0d841e2c6b909ca17e42fd852301420374a6f87230532065c9c643618d02048c312820f22e604b41038091026245ac3a88577257e0b3435c85ff0bfa04840188299069a0dfc20181bf0a260d843ae82330b7616d4468437f853201ec76c81b086c3081c04881230c4a15dc95f812d026245ac00382cd02420a6401885fd0bfe028406e827722220c821a6c37f0d55048e003812283eb138c018412383ea081c1a6873f01220d8409183d119b60f063b28faa869b0d34103873f01220d863b2855e869b081c39f81f506f24a820fac625069a07d409881238c4a081c39f809106c213948a291bd1a2634148998a0b032e230c92d8123242d0a6e3d0829b294d0d8631280ab040e02447d88243294e2b1c7578acc83eb1894098834d150e1a04312820706c202442729133032e4bf40fa812d05310d861b08f8715150d8652085d114910d360b282070c4a06a439f8765069a)) (q (ReplayFast.packedGroup 6 0x6c7e6850c80bb001c1a886c50e5a3f3412e805d005602ac362835118160ebc50b84d32ace19ec74181950ac6141a02ec0ab0d8a148c1a88c0b075e017426e827508ee0e1a02ec21304061b1439684f30eae186c97f805d04aa3b2a1a8c68709a61cb434583c08647123408880ab0d8a041c1c3835d03320f1a168d4ff112d0ace15f82cb1a510abe12e890685370aec17d427184e23f44a884171833e05c2147c50b1d8e3dcc9cd91c081d303a479942598be614d4159423f95ca00f456e42399c5a1b6a10ac6df064605f477f41fba46a025a0f3c2770472484a0b1c019276d02fe0038a9e80af2ae402b8ab080e30a24446400980e21a1c33d825d284601cc1d9800703ce07ec00440718d1a02fc96080710766508c05f92c10d1601cc00c802f15921dc466e40bf8d6e18ac1d982890d0e52ec13d867b05a101c61449423097e1a34345807307661a1c33d807129921a1c33d80be80e30d64004877100e102fe96086b70c56508c396873d00e60ecc144802f0036167c88c80bf072e13c415794fb09da096205fc01b0e5a1a1c35b862b2846158c39e83b302c600bc05f9247073e111421e85450d55058e0188b25240d02fe1fb86b70c560ecc144802f22320b441c984f080e70ecc144828f07ee0fe421787cb047e0d4c1a8905b220217f414d80730d2e15cc3104073851e0fe4217823f06a2440414d83b3068a058c1a983f70ec60a2435b8215017e133c88a807285371cf4318828107d908fe1d9823f000e256c14d8144885f08fc0038015004a45840a0423f851e0fdc1d980070512420ca9b8219085e009c00a808f284609ac27e835309f608fc35c83e712c513eea1180cf0182023c0448029002a02347e88e3d0d021ae4241858d07ce13ec48944fda846009c00a826b019e023c046926f047e38f48b183e711c910be1d98d9c851f0a3c1d98f3905360ede0038144851f0ecc0ae8219051e0612144c3f1076614f41448f390e7a1f547b0428985120fc41d9857f08550a2614481b723550a261b18a4b0a7a0ecc8bd91ab07e20a24a4d842b085e0edc03984fd0d560a34a3b44fd876610ac0eb827124ce087a1dbc3b71dc60ecc1f882890856526c21794c309f910be29e83b306c63b0c8bd8a4b211a0b2477185990d56162c6b0852301ee10ba2ccc4ff04e210ba144c3b30512337c1b18ec3076646ac1f881cf292e221c880442f8d721daa144c3b305120d8c8d583f1085e499c3ca44fd983e286c530809316e110be2f983510a7a0ecc8bd8a4b211a0b2477183f1076e10bc3a9858b0d5613fc3b5924f00e6335c66c8c1f09fa2dc22c5c7230e3a17ac7b0453d8b3246ac1b1858b0ec623bc8468a4b129e1aa41d982c907e20edc2d69369085641cc490807907023db472a8f6b0a7a3d3a2d6c3b30afd16661b183b307e23f7c2c58751211a1aa41b191ab23523d1a144c2891cfd162e1d983f1085a15fe1488e7e8a7b0c4c29e86d12395084610880dc8af707a46d6447b88f61be492e42d38cfe4b9a12fc6c50c5619e416186f905a6520c12f45758b2a1cd45fe8469148a216a1c5c3bb0559099e1c583d084ab099c12a803080f301e42e942339d060f8a08cc233023115b618288168abf17242e5859d1fed15661038090875f02240478522846308c4003826a82a31ae40a883ae87a73e643929488870b1ae427283851baa54bc38c87231f960f4a266c3c920f90eb62ca94910b662e9c2288007152a133450683ad0486092a266c559000e2a542ca85b308a252445d393cf004246944998031000e2a542668933242e241c1608bae875b06a41d688510fee001c1b98a94875b16540038a950b661144a488ba7075a13368fe8a50875b15644998baf0d8e16549e78007028216cc14c869b075a13322acc007152a16542d9845129222e9c1b987f3107e190c1228a510222044c5d78f9915a91516338828d0df1149e25d80628a370af417e4507a60e0f72282c0171e8113be8e184ee89ff151437344f184ba42fa26ac6b7099d01c6172807089a70d1412e88c289031a9c37443c78d8a1be4ab3435d8d8a18bc12a865084fb41a42b485970032089e7f2835c83f70c84396862b29b631b49b641e78d8a19ec39e8daf1d46134c34681e702ba09eca5d8789285a0b5431592c129b6091c0258481100a167c1a685cc83cf134c1a2825d1d461b1433d872d217e09e413e8227078e3ae405281e70ac607ec75983971c21089e362825d217e09e40a28ea31b5e0d1412e8359044e477421544d39d4636bc39680a909aa09eca5d878909a60b5226acea301520974346868b0d8a1cb485f8279178e134e315936d29b511369eb849923ed107e90b82f688131cf420f43ad8b360b4a19fc47707590b1e8fb8c2508990ab639b82ac842b1f2c25641638ec608544ad8e8908124e0c19f9101058e17f40b1888f1ca1133e3158efe899b13949d044c1a916148a210c421285912fe18c8031299211ec37c44ad8e5a2b945d18bc706c618ac8d444a994da07dc4c3448fa9164a1a237c46708f62c9222fd2fb1c3110ee31b904d030510ce35d84ed069a0792214d26f05f5109e84180cf019a032c047808b226a39c49d944218b2a3e1491540b38166162220fc36726650ede1b183f1076d02be09d80ae86430d9419043ed8db64a22163c763058d0a6e00383ed03be) (q (ReplayFast.packedGroup 6 0x4bf404e84650b2e11dc2358661039e11e474189fb01f21d7c97e809d08ca165c23b846b0cc2001c0848761055e1d6447d814f0769027607c875f25fa0a1404e82cb0462012c920851522421bec69b428581f21d643b0875f25fa1afc142952f05160b2402582c50a450b2607c86870eb21d843a88693090a110c5e3931301210b16247948a851703e4142875f02121a1c157828b0d7e1c2c349876b220a1212145c6bf00961c2c2914285800e042407c87590ec213840b88355003236fc1429230846303e43af92fd0d7e139404e952f0a460b24a4541cf8056427a0b8c0f90ebe1d843a8810906aa4bf42ce860309ca13846df8e8310ee1cf483340f982121afc07c81cf02e108963969150839f0abc0cc8385044905c607c810902e202742d3804d046105c635f810901f2452c3438467039e05c46df8224850b0d8c47d42258eae1c6c803417182121a1c07c86bf2296119c34991ff0d7e05c4905851e839f1afc8a583551f6a17aa0b8c6bf0af2482c1e2852481f31a1c0e780f9013b1afc272832b09ae52a43578171033a1b6470d948b013903e635f8109039e0a2c142867d0d2603e49178edf06a654bc091871b07b60fcc1b040f9839e0a14112867d0d7e042414580f90afa15c42c0870f0dfa4bf41fe9211033a0c9ca4540f98d7e148c07c876a85170664145934681f303e4984429180424f12142c1cf0d7e452c04784dd09c20d542f3828b1dbe0b14142801906d2487c11983ed03d20d0414842c586aa023c35f872107c607a41a0867d07da0a4638986910b020ff447d42858d7e073c8a583550bce0a2c33e828485171c6c1f04285a22e1afc8a5835509ee3b7c3948363044b02448bc41cf8d7e08942728109050a1d5c8ea84dd0e3648c4162808d039e522c35f8c4f13010a162f387570e620d52112c6bf0eae023435f84f90e3254b42f582250a4614942b8858129161e5c40a87dd06021bac33e8fc3050a31f46658cc1192a32fc115829112910a161428c9f182a327463c887f246a0262142c285051641ec613428b84560a2c3e487e512921e6c61a428b90461e2c43f809918510a166498c87190a14ec36942258e3217c40cf929d0e5e1cc4a2f41098d7e0d0c084952f044a4c8485e899706920a1417f82f901460aec3ee948b0e250a1608486bf044a1d5c99090bd132e166ca97834322720a1415d82ed09810a161a4871b132e1afc17d83db014633d4389857107fa398447d4225850a1d44084875f25fa0894a978343051618a489c876101461d7c886848fa43223ea217d3a729390a765898bb703e6286a145c1091a4d0a16084875f25fa1d44112952f01460aec69380dc82130d0c35f85e709ba042414582850ead0a2e38d8349039e0f741f08dad01461604286428586920424270808f0d7e485c10dc2ff2a7602a415f80308213086c272834309ee138426e85e7011e1afc015801706d644840e783e11b5a0d3c15d80a30b020bfc247842f0ea21d848f682851f761cf40af81090c9603b414e828b0d090a163af8284885f005c9908693085d0a161b581cf002e00ac89087510ec247b411081251f761cf40c0864b01da0a14a63421b8686138426e85e7011e12340ee834f1186462c804804d057600c4a4581290d26086a1a1d17d0a0e43fc8be85eb0e32168c11280a906850896a9786bf0a46089414d948a8a1b1afc17d82ff250e0afc8c445078b36001c1aa44fd8c023a7a27dc6db259113ce2f4855486470174191425f84ba097a278c62b2451134e0398a9e899f200c1f744bf808e04440dd814088cf00bc00d826a885f26b490543f980c60fde2ee85d716f50fb62a892e887d7186458f40ad802e0dac7cc80ac878f075446743c1800e05021d3c03900d10e5e25580628727144c81843879c8e18821bdc37b1b450d7625a806286b3013c04581b7022227a46c5435185be069215cc047037a20040068ffe85231db443f40df815644dc15c84e50d8e0924a2a86af0e461c9438b871d057a4e34148905d01bd0b460cc82c305a10cfe38b82488647097402242b9832e16949c642af8622223210dc05d04ea4b1421f8dce842709340f241c18d760bfc79380a5043504ce59283a680bb0abc109805d091a0444099808b01561cb40e0825508ce352465991c307b23dd486541c180ba123408881330116230c19f82b924ba3acca478467054e00c415f81c08573230c18a805d091a044410981330e5a06642ce91e284270174246808b0e3e0abc12e88c3062a084c0c9829109ba3f52148d2c519a217aa109c2af00ba123404581110e3a31b412e948f08ce00c415f88c3054e0cfc09981c1834e001c1528185064504ce099862b18da508c12a81c1006104ce23383ea80bb017409986870e5a3c24269868b0ec904ce02e94230e5a3c2405586c51f9a1bfc8c682bd1ac5017602e8173041602ac36281330a4609d423383af024209544838c0b0a1a0ae488d81ff118620542a385ca82671a2c148813304250a4612e9390842701741078687286a0d4410580ab0d8a0d6410988c305221a34059846f258d084e269809100ba083c343943506a207fc0b280ab09f20b5c1ac890711860c5442f82910cf62f0c86c82131b0606946f542138ece06941094359824209521a8c4670c5a51ba109cde30caa373202ec6c50e5a0d4402e802f005a) (ReplayFast.packedGroup 6 0x38a4104818f015e04a40998ae11d060afc0769213097e075a0c7c6950046063c0128221005a009400b837b18c508260c78bfd000e009400b847304124ad40a083d10c06044c8338ae48413063c5fe8471000e265c2398e290e5e02bc0948d1303de14240cc8ae483df1b0416094550c7209cc381922c831f2ff42388007132e1b0471480170e5e189404880af0582515436c81330e0648b469c40238d2a005c397802301221d94030402380461a540038aa302c32ff4228837322a61fca011c695004a2ff4238800708e61184714802315322c2c4ea8ba715b620241f28fb9172d008e7358989152e2a84254802314fd00960128bfc82bf02445ce4133805e049e35d8639024d009601286bb08c211c409a81311c5204dc099899723ee0b04126890a826700942308159247204cc8fb41598116023c1e988ec8267009435d8461026238a439782c128aa1ac41f584eb04fa1ce4138412785820faa012c02508c204d409387af02620d8456741278ad2009423091f7248a2b3a076c0311d064f8a012c1311c52005c262951501da049c5818024824f1314a8a80ed026238a400b8133011a049c1a28158826704dca8a8461026a04c4714801723ee3a0c15f890f12161d4c0998fff099a056694890cd139504ce47985cb04821804a7e81e681db03b426584c52a2a118409a8131002e04cc0ac8b03080243143024159824a26144878e831fce03343029537080d04ce092846122be485a076c4c52a2a11840988e29002e16542e585c302b21c8420b8e4701da3b0c90b40eda07e2c0c20090811be236b42144025a07e42046f88dad05ed005e00b872f004a0b9c0b080ed17fa1cf42ca868103dd03b600b829f0e5e165439e802505ce058400b815f03de248409980ed08920a8434b82f51c65057e00b825b002e057c140829f0811057e0c78e790d8e0b9c397815f13f60ebc1048709228e18748ae83c0831f1654173872f216205849c7415f85ce057c0c793d70b2a1cbc3369268831f4f449eb854d0e5e476c252415fa7ae057400b816105ce009439e85950e5e447c24c80ec802f058417380250e7a1654397815f02ba2ff400b911f031e09ec2264017802e057c0b08f73276a48aa00bc15f02ba38a43638bfd08f2005a0c7c18f0e51057e2ca815f17fa08d42629190846b057c18b802515c200947148bfd272a08d218bc5950b664f3c18b4235a2b22e7a0afc23502c2057c363859505ce1cbc858938e846b05840af81330d821a5a0afc2350032006c0128161008e559c914863b05fe057c32f82a51aa90ef66a19045060a0c24712423582be2ff400bc9bf05ce1cf42ca85c9234610f497385950e5e24845158ec1002d057e4df816105ce1cf42ca872f02be08d40278d5b090600c489d8907062f001c1da423ba2760bf211ac02520b22e7a0b0c68d03be0b9c2ca8225124218b4362825d137e158c56441338f4a0b9c39e85950e5e04cc0ae8327077a0e9481b922a82670eec173873d0e5e2ff46ad89210b2a4f3c00383b502521e943e587cd0396490c3a98235227608ec09982f905fa355418b84bf02c239d21dac01702810d9e05d806286cb0a7c17b42e786c62b84012c1df004a0d9c1b282e7011e00c427683b485cf001c012872506ca0d9c0ef83ed06c61aec39e85950e5e1aac358808d057a00c420e843d08c24f5403091910b9205042a881610fba027c2138c890d761c9435586b10fba0b9c1f844278bee3c621f8c55106c60fc489a87a91dd1107620e86bb004a1c94358808d03be0d941b3803124e610863978420883b077c0128367000e165486f43f18e0216221f6c6bb03ea1ac40468031274e52742328cb283eb023c0fa43eb8d5a4f0c35840b7a3a602dc03e43b586c62b420e5c03124860502012c73d000e248431c86370396009435d834903be01d2012c5950e5e51148fb88d1027600920e5c5950252005c2d940258d765114a4e8f77275e050200bc01702be1cf4012402d8396107200bc0170b42057c1b3873d000e0514397936b1fda0ed2012c4c526d5005e1dc815f081200b400b802b004a1cf49b584470a9a4d5a1f1cf311e96103474a43d18f6a4f3c7fc43c587a20f12025c47f090a012c46043d1a93a051425292e70b2a26a21e2c3a702890ec60158017203e3c1a1c2c38527350e9e2ca885a827304e44b2897103e625da09cc1390d9a27821c2c02b004a4e9c282437b800e0f421b0c5970ff611521a9d2d300890d0e2ea887885931a245fe82c90ae90d063ad8ad681cf039c87a433d8d76146a195c28924c50c9e1de842682df18e40b74265a89a0992188c4b9074d0c0608283ea85e3044c1bd42ed870a0c4213dc3b904f5034639c80d085c3023417842c988e211b2162c04714010abe01b90e485371754a34424f819a093a0f8c6bb03e109ce35a8272851745141d840758c6201d2142c4a712f5087e01b88950ad9035617080d5065d075e19e829a81ef0d148d583f10766526c216842b1bb61d8c0dc80f703ae1e2410f423186e61fd441c85aa839f3ecc0224171a732488a0a7d1370b2e12fc9c641098512081a07cc109000e073c0a7817100320d8c918809d0bce0d5204ec0f9013a1afc385851e839f027407c875f25fa167448c417181f21d643b088fa829f001c04e810901f21d7c157817128f5027608480f90ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x5c60f081711f0e001c54b819b13d62a7c54882ed14d5060e7d8803d048a001c1cc4171835218920acc015273d0346027922311aa520205dc08d011e0334067943681471cbc011800f17fa077c05186c5292211a434380d10c5602eca128113024a3c0c24e83a08177508c3628255089e00c2051d56d001e01f44da86c717fa008c2ca80a31d92142c05d84db20060e1a05dc0a3011e01f4010800f136a077c5fe80170b2a1cbc05d87390c624b740ac92b91e0e159c1b640bb97fa01f4051850b0046003c4da80170b2a413c1c385ff296253fc11f40a380fa1b1c0078023002e02ec04480a302e217f42ff80dd01a2537c9bb871d2472001c1e2417180fa2ff428c86c70046005c2ca8621070e0ae42e38fdd0e72091c47d40bb802e003c03e89b50d8e077c2ca872f0a463f2c7e28171021e02ec048417180fa1b1c291800f136a077c2ca8fc5021e2f1c05dc6c7017601d447686b105820a4205dd4890e4a060a03ec023002e165403e906d17fa038c6a380bb2ada1a5a05dc01700fa41b45fe802301c6003c2e588a91fe208840c0836680fb02ec03e905917460a7c1f3407d8176005c1bd817700fa008c2ca80e31a8e1a5c3608349267d02ee0078023002e02ec5fe9223244a110c0c781710faa2e8a0c7c0232446110c912800f002e0a740b8c0910c4a522456e415f94062bc40f98b58827b19f482740bb804602ec74c8063027a3a542578e9a827b3a640718e93096a3a6a071c43d244502ee01180bb09463a5205dc0230176008cab68e9b01c634ec076c4b300c5038ea29817502023ea42c640bb9a5a1622057c5cb1a2a171a03ec07d001e44ac6a0802317fa488c21e836680fb2ff400b837b001e05dc81880c922564774011859524463b24221843d1a8e172c03e86272ada17dc3a98d1102bd01f62e5800f0046005c7fb87d3291223ea007c017001e1cbc0118059027a16542d9807d15ca0c8c34b823f0e7205c2007c07d0b2a16cc0948059001e04ec0988023002e02bc959907501763a040768f2107ea45849958ec2817716542d98131025211a421e88f1254502be00e80ed087a4a8c39083dd2a2a419a03ec5950b66008c098800f027601f409e812900b2005c3439251296a55b44cb837b015e02440318ae501da008421e92a301761c8493a9066815f0dec4cb86c1053202bc03180e3047e488a071c43f087a1aac38080ba815f0a6405780ec81a3005c47d40b7815602cc13a407d9fe201f407a81be80b32ff409880170b2a1cd442d843d02521e9409e800f0276008c39780250eb6490c0e580ed1eee44ec48381710cee0b22007c131002e1654397808b022e04ec09481bb001e1cd45fe85c9087a00940188f770ea608ea007c1290276022c00b8059001e2a3496a8ae1011604ec39c81312a363a0a007c00f0116008c05b8b010d2d02de00780230d2e03440db8129027604c400b81170116008c362949108d2095405b80451a42277a068c131002e0dec0dd834506ca04c400b837b03760d140db8dff08621d4c14f8dda80b3003c0dd872f0d760184068876500b2109499f40d18252022c09d82990d76003c09e81b70262005c08b872f17fa3ea406882c305820db401883ed05164a1441340d18262005c08b81b71f5213a4094808b02760a6435d81bb0046165489786b11bae4bec72691750ede4f642ff842680b304a4045813b05321cbc03086bb001e06ec0988017022e16543b28059225e1ac417e8dd7067623bca3a87391fca034202cc72f00c2003c3b281b7002e37fc753400f869204a492886c1027a06ec09d81310046005c0c582fb05fe47fc3af875906f601648c488ef001e0d5445f400f811600c422282c303ea13b40318403018a49d4750800e80b31b040dd82ff027604a4045818b05f6494400b91ff00460b5c02c82990dc50166098875906f61d7c1ff813b0252022c01881b70376045c39788bf07b24a146d58c970df602441bd86eb01c6016471d8e9d0706063a02cc09117860dec5a0865500b23a5415082f5087a196202cc05906f61bac0e3818f1c5634c41c182a105ea021c29b83bc831f2aa44c681f7155d038e02c8e311bbe3d347968e911ea2071404080e3060a14dc82241599fca18e40f840af887e5222012ce790046380475e40238d02001c5fe8473004a005c34a802302b2081c0578141022604440c78f9915c9063e00b8695004605641038bc6815f1a5400b802302b2081c5d1802322be02bc0f78345036905660118bfd08c238a40eb818f02b202bc09381ef849a0ce20c7c1d717fa11c40038025031e4ad476683d102263e6456e418f831e2ff20ebcbfd08e22eea0dac1290046001c5fe847308c20094714801722be142482484bf036e062c3a984311bfe107a0c5d0db05fd008e34a8bfd08e238a400b85950046075c0da81ef0122062c5cb41d780461a5400b88fb03ae07be35d956d000e2ff42398461004a38a4094807502b202bc1609455024e1ac42a58fd11e3612fc897418b8faa17dc0c590c3070d075e003802517fa11cc0a081111e3618945d141b58046001c0128bfd08e605040888f1b031f11c45cc40238d2a009400b837b17fa11c4011818f036a2ff42388007132e11cc2308e29002e1cbc0578129178202440f78d13024d063e5fe8471000e008c4cb86c10d2a009400b847308c2) (ReplayFast.packedGroup 6 0x358411f8855012e027c0d4831b0102060415542479ac21864a6084f904e21d44139824704d342e430c8d61015602044fe8f54848f13e4395872d0d2e129c135823f0e5e1d5439882ff18462f8c618843701d601ac3bf87c308ba091c13482451545091e12381bb07723072139c72b0e5a1a5c25380990f1a42848fa8bca84e31cb439584cb0d2d09ae14f8bd484c71cb439784c31dd5096e01c8037190509560cb877c84a71d449f693f684a31cbc3958078848f1cb439789bd02e225d211fc2a517a908ee3958bc68473013c775423581ca0b7c19942138526336a09fc263027d0826121800708250626046808f03110286050924d037d06d61b49500804f17540da4015804e0054a11826a8247048c2bb83ae83eb094413b82aa83e30aa4153842a8097482c02541efa56e220a0e7c31f22061202099c511039d03ce079852f026504fe09f804483cb2a7c30b8bba83af0f2c53941b58bb62dea078c1c70a6203c41f78803026506be2cf844527a906b65d4817114a503a639681ae8003000407441a780020aba0cdc0012085065e00087d0832b000487b419380020a5a0b0c001113d000e00080028273000486a413380021e62008c001002104be0008874823f04e40b88968823b0cfc78441158b3a126c30085c281ef11641bc40df81263c8a05cc03523d100962f28ba3004a1a545954025804a037c5d183cf0172337206fc00701be2a42012c007152200945d180df817245a2052c04508f62adc0e74025800e2a443458b9901be1d6c052919316e6009452640df938e001c54880b917221e9457f8691174215948c788431da902e605c8b9901be271c2f080f681bf02e45cc80df01ef1a2c5d140df81722e6449685d516e60d4c0ef8251058d02e60038a91014a05845b940a5800e029434a85e3165611641258245149a2e7c9cb837f172102965488e6b1745027e04f82dd05be32aa04fcc7b05b631f2043c75108623caa042d4c506fa49fa041c5d700c502065c78d6080ff251453d400180023c9400389111191016635c84df00be1aaa009c25d01ed00060098001036a23dc03f8059126d01fe3dc8e0c80b30dbc0f78960800300044514013800e2322000c961036a07c4495800711d6000444682ed11ee24dc00988bc803706640e9811f0276344c8f64013810e020404281ad1d6e257417187df105a04ca005c12f15790006495809f00fe020c0408085000206641688dbb037e36e415f82bb0026425400d92b700b201fc0cc8dbb010602140408db9057e0aec009800700fe06646dd81bf010602140408db9057e0aec84a801b035a3e5c935800a80373de409684e71fcd004e0cc81bf0e5651f402e84dd09c23de40098059001613dc0ee8d61221a1cd481791c11b9e0ec4087911e801706640df92ff0bda43cc39382ff122e0f72000c001013e255c363942f00fe021c040808509ca037c2918dd3063e19fc27f4001a85e027c49b8001037e257448a8dbb01060204470856109d62bd46de4001810e002c04f8081032602146e98ee71bda00043d48dc4800350bc46b840d03d6065c02c809f0e56021c04080850016374c6f28dd905d61d5c3a58000801723bc052811c800316740438081010a374c2f58de51bb244ec15183151a320b5404380811b8a01fc0428dd3057a3fac16086bb0002002c0188013025a0d1c70a400b803618dc7c884328003002c00080b900fe021c040804f00ea00c41a6843d0ca637d424b88190f0e37f42598068814b167439a8197013e1cac03f8d0509da029469c8f770679029668284ed110e167404f86bb032e016403f80a5022a0b041a3819a822b045417e40a58bd613b435d942f0e5604b40f2818b058251547e880a505f9045612990f2814b1ccc7bb409fa85e24ac04f8937014a257405581150ac2245208ac72b0106021472f82ef0eae1d3473240a5a0a244ca04fc1d70ea61d6408a892b0326065c08e809f014a01d435586b105821f740f241339c462452093c0752911045605588ef022a07d208ec19911c1045608a88ef014a084c47780ab023a23bc0d38fcf0e561cd428e85cd09de03646a2411d815604cc052807f032a42ac018411583ae1d643a9807f0412045404f80a501560b440c881950586248c27d813300ea117a08ac1d7041204543a484ed034e11142258490822b01fc0eb820911de1d643a980a501560474a9d812703ca00c47e781a707d604543df4127813e02ac0939455032613ac11c8fd0823b029439582c10d5200c408a811d0e921ca2104c8ef015607d64708199215613d20f8c00703df06b47c740778d760b0c03b41b5836a25820ebc72b0eae001c0d641b5800e06b475640b58c7a1cfc103803d038201f40da8171037602d48f58a36816b02d40da41cb85861aec3c083d30ede1aba0e0c03d03822dec0dd8b190686018a0e0c1bb00c6140c01e855902e202d40e581d70486425c0e041d7947a521455f41cb82e202d40dd803d162a072c329834a8397176c01e874510d61ddc51e8559168a072c5a485650dde16a455f41cb8daa2afa05ac0b50376018a0e0c00714f906ee0da81e10d2615640e08007037507060b890e716f6291c5c5839d212e0ca4a2c8aca83772a5c3788a88836b081c2ac803d0c4a05c451f8ac505a22d4a0cdc1c1009a07920c7c13b03a606641708e8307c1)) (q (ReplayFast.packedGroup 6 0x33146518c57017a039401c80350066326c60a8165280243ac6528c9f0f0e183429584c881cb01ac3be87850f0e41ac3f5883310e221cc64c8ca701ca0ee44598ca9061214c42b5892f03da0652072cf2b07020e3c8708c3a817b315c031823f0ea2102c1e48431006601ac3c287870fd620cc49788731952329c3408d6680671cb43978731006600e401a80371936305463c8147028a12fc042848d224d02663978731028a41b40de8c0904da3082034c72f0e6201a460a406d80da2f2c02d806300a600fc04c80bd003e47a45e8401f8e6200d401b801f182102f60408731154202e63968f87177d026614f806c812f00d486e91f481031cb43958bbd0e62464c550406d8e561cc4550823f000a2f2c662805b00a600fc39682ab0486325c182806d02ca43ac3c287eb066a01e684b9193177901b6396872f0e6201340a3814524fe06f416b80b91839016e5e5800500b62f6a034c1bd0289016e2538053007e1cb439784b70962016c64d8c9d08fe4fbc0288d9509f2305463c8ca906121bb483d405b896212dc02d829f199e1cbc0288cd280b7014c25d84a70e5a1cac34b8c8f0ca612c425d84b7094e09bc3e4878b19ee1cb4397847f09f2026468093ef1861014e11f8bd2807f0a4c5ea40118e5a1cac39880971615001638a8719000a1504040400581de129c002826b0022323c26584c719ee039401f8213194900fe68087150e3208b409c8d0e802301b407784a7000a09ac0088079099600fc08e806902be014c11f881120c2054c02d80bc82a731e41148c7a80d3129c034877d102241840a984a7047e05b405eccbf192a32f421b80bc82db129c02dc26f00b6125464d411d84d603bc002806d002201e4265803f094e0474149815f00d21df44088cd3092a333a034c23f00d24d3462e415f820a381a08ec11d00a71df4253934d00a5047626584a71022054c08e8caf092a32c20a9c4a7190a1254641411d902242a4253823f060632fc24a8cbc80f3131c077401181de131c0af800502a61c5438c85c32a2a0044002872b178e369c3a8872b0e5e1c6408e94c10b1e01e49ea8711080d0046002826b0ea21c6412880111b4e4f540b69291012204742c7416d847e1c543a8871907921c4473081d90555057e135800501de054c2bb858527f207a46d683e70eaa1c5c356823a82a7194c38a87190273359c2e1406d81de131c03687150e3202062a185c280db03bc26384cb04d6001425386811db2301c036808081df2f2c13580ef0272013c131413980c62f7425c8bd881df018c09c815317b901b61498bf080b708fc65f826f19390016002868100b5007e0c0801e80a7129c11f873100d601a4036805318ba059400f40e5894e194c11f8c03198e3404265803701d633dc03584370efa204483084930a76343c3328ca5017b08ac05e405b81de09ac031813917ba018c135823f0e5a1cbc0a98bef17e62fdc183805b09562fd423f850b0a3213e45fd8be30a6600ec07282df0f8e071c0ea8be70f2230120a9c063047e1cb4395872f0eaa12e42598cef197e11fc28c84f905fe309c16f81a502ca0a1209ccbeb190a12cc64740ef898e03bc5ee4123847e2fbc25c8cbc81df0014031872d0e5e12846e78bd909722f2a070c0630e5e009c9f94005800a1c54396872b0e324fec34b408197ea2fdc5f5822d17d9014e11f80eb01c23062008c75501762562002c26b0e5a1c5c395872f0eaa150c002808d011e030406580cd0d62443409183e712a500161358271007e1cb43958697094e131c040824704b600142bb801101d601ac3bf87830f0a1e2c3e087eb179e03ac27c823f0ea210c404c80ef00a6319c6348c0d0a1e20c463540ef99c63394610850f1062339a029c16d01d61cb4395872f0e62071c2068f710a7207f457c81a90ba2014c04bc24514e10046395872d0d2e13e4263826b17ea2f9c5f98bf717d603bc18381c704e6016c21b8be30a1e2fec299855b02710016135803f0e5a1cac34b84a7098e091c12d823f000a2fd45f38bf317ee2faca33805b086e2fc41498bed0456025c3f390a50022368492f810b07022f940bb82b6812f0c1c7b8823505ae4f245f14005979e1cb43958697094e03ac035877d20c208fc3a88431000a3194630829318ae087c92f8381012e30da002c72d0e561a5c25380eb00d61e0c3e0877d20d6131c38d816d02be338c6728437199a0a4c64c821f000a0c140c9838119da042c7958177187e04bc0a98533189a339c2f381e30ed253c20afc16d01d61cb4395872f038e103429c81fd15f206a430385d100a6127c0af425b991e300c6758d0118e203ac18381c700d606543c2853b0a661fac6878d071bde1da465b4247847e1d44218826b197a2fbc6638c5d197631f4188877d20c232e41498c951b42497c1c08c3d012f05dc79540818e561cb434b84a704d609c401f823f0ea2358430c94c109f2025c5f78269183203848fa90cf0101025e396872b0d2e131c1358271007e091c04b8c84848f09ac138803f0e5a1cac34b84a7048e03ac035877f0f16358430c94c109f2131c3a8809904b609a4613425b84d609c401f8096848f1cb43958697098e09ac138803f012e2fda01fc25b17ea00fc5f540979ac21864a6084f90e561cb434b84a704d61d441238beb01d601ac3bf878b010209a460840818c32) (q (ReplayFast.packedGroup 6 0x434980048007022c04780cb2269000600880010b7a000a000c01f0002018c5e584b30976001401a857d19fd000e0008063179612e4396872f003e0014019857d08fe3104008861918ce071409186fd19fa0c240b580eb0a9a1c542fb906319e214dc00181a719360a346414033847e1d443aa8032803f00040318bcb09660044002823f0e2a1d443aa87190072172400f80338e263654679401f8e2a0004397872b0e3200440318bcb096600e42e4872d08a61cc449d87710972007c18091f9030a03ec25e80331469007e00080631796004425980390972001437e87150e5e1cac38c85c90e5a114c398893b00c60fdc3b8823f097a28d400f941d04c6310467e8ccf061206040198c670a1e02ac01b8cf080731cbc39587710b7a05dc6694037829214dc0858160806708fc3aa933e803f08fc3aa804719690006601872d0e5e007c000823919ed000611f8cc7003e001409e8011003e018c25b8d09000a000437e8d0f061213e401c86eb0e5e1cc468384390066102c01b92e700ce05947cb4037800a1bac32986ce8067004400f8063096e342400280010dfa343c6838537087211443aa852501d616f462283090072336c14f8293191e3294097822b18e2043445481b918a5000603180eb096e004400f854d00aa17cc0028715060231c437e85bd1a1e31141848167038a00cc30382530bee418c683853720ae05840008c53021606a40d140338e5a1cac39780370615007e031872d0e5e00cc00f4037a01a098201ac0630e5a1cbc00fc47f003d00ce031801f1a021cb4397850500c612c427c8011000a08fc38a87191a12331c2be850b0a3203ac6838c31006a17247e0809d274221fc0d481fa80231c5438c80110b85007e9fa8154802300dc00880050a82007c3a886230e2a1cbc39887190b8e05ec7cb88aa803f012c0028011003e00fc02986fd006e016c67b80390066150402b844504b21c5439787310e32171c1498ca51f2e05940bd819b039231c202dc7150e561cbc38c877102ee171a02bc67d0949014e01f872d0e5e08e2025c03f00c6007c0088553000a08fc396872f198e12cc0918cbf08fe10f4028940d0afa012c07040339a1a08fc664803f00c6007c00880050e5a1cbc25c84b319f6340c23f851900a213e42be8c330066324201fc7190e2a170c2638010806f00449fe8063003e1cb43978cdb097212cc667823919a500ce1fb8350803f1c5438c85c70022007c601823f17de0014395872f0eaa1cc4087927921e62f8c17f8beb05be4dfc142858300c5007e0bb8bf08023007c0088c02803f0044684800504ae08fc00287510eaa1c4c00887150e3212dc00f8cf680231c5438c8011029a171a008c011000a2ffc3a8823f0eaa1c4c38a87190d26018c679801f9b2a170a008c7510c3e00445f28bf102ee0014395872f059d004600284bb04ad00165ea801f0302016c5e5823f000a331400f816521d61e143f58bd507920ee4029803f283600cc01b801106660c145e840118e5e1cb40088183161900ce0028bdb00a600cc376800500b6018c00f8bcb047e33140b290eb00aa1df4340832d179a10340cb8be117ae359c5ef40378e5a1cac39880371616467453840378e5e1cb40e08b0c803f2f5414f801f17aa00cc0028bcb00b6018c029803f0d022f443978731028a0c1401b86ed047e3314031872d0e2a1c6c3a8872b0e5e1d54398805718aa324c0348431010e32041d481c7081a043c3dd9279028e4c5c2118e1715da3ebc578406998aa01541588d671872324412a90ec80af06a41828055047e1cac39882f3043e1ffc3be87830f0a0e043e087eb06f6021c20582b106660b6402b8db118ee303462d87691ace31ac63a9131097e070a02bcc371892065c6b38c46806f08fc395872f0e62328c6378c8b028a00dc10f81a907020dec043840b056207e4621401f97aa2f2c02d8053007e0014395872f0e62007c651814500ae06a40de8c8b0ffe30b202bc23f198a1cb43978731028a02140d481bd05ae025c616401f80b6018c340805300661bb45ea823f000a2f2c662805b00c600fc395829f003e01ac3be878520c21fac02b8ca919260c14115821f07020dec2058419046a026202bc23f198a01ac3bf878b0e5e1cc402b8c7900d244a40d4814480af08fc662806b0efe1e2c3be9061047e1cac3978731028a06a402b87ff012a027c0738769190d015e3978731028a06f43958c110456087c1c0837b08320262019c23f000a2f2c662805b00a600fc396872b0e622a8403680330556090c64b805702ca02f403c91e880af08fca798c6101721cc43958aa10e5e03ba019c06d0e561cc4550823f000a2f2c662805b00a600fc39687510e5e00cc182808108160ecc1e48431066e015c1f287e721420bcc035803906ea1fb43fc838921da31546338f97028a021408384868103014c002803f00b62f2c03680330e561cc4550872f01023cac1c0821f01ca02e4077cb1115f23cfc4cd40e5853e315205cc73115421cbc05c916d171502e6395875113be07dc3138bb2810308fc0028bcb198a014c01f805b00da00cc182816521d61e143f5833501021cc4550823f000a2f2c6628053007e016c0368033060a059487587850fd602e419a40bd8e622a8418290eb0f0a1fac19a872d007200dc1b887f3107e47f45df4033847e) (ReplayFast.packedGroup 6 0x1450d403991420dca013c005178d00265518005801200e401383e7023e001433e88b68013002401383e7007204fc08f4027800a1a1c0384005800a009c202803909e200fa013c0390d1a012a002c071011210140028027004a02340488b09080a0224038808d004e01fc5dc4091880a02240388027004a023407f8a54811b00e48af811f0012001c068816f245501fe01c8089023e009c4a0807e81130f9c038c74310ca1fbc1218007004e0dc454d4045a5fe009200ac4ed00490026038804500720054004804b28464b042318bfc80e300540128039001202d40254015817e00e410480a480270d8c02d40098072008c09980150012001401c931b002500563468045007204c4004868d0156004c0028007004e1cfc04680891d864914457801512d6099c6e84013831e0092004c005007238a4048800906c6419401240098d1a0422002c005001200e4038804b0766004c19540718d1a0016002803901e20354002c009000e001414481e4800b01c401c811f07ce0134003800508b501c6004803900e2012c2a780390012223401292fd031d01c68d78070801304ec0138ae100122b7209fc317007104ee01c804b02671a3402240ff80720354078c0230095035600b8038817f009c5dd407f87021d0c435886f0eee202c1978fa310fa48ec18980f0808b009c56e40399cd6001c54f8007004e184401c8687154100e603f8007017e2a244f580270c220114004874510ca20a401c8a1f045e0094228868d25ae018c5778a80808b01fc01386110d6e18ac09f8007017e2a244658a730266035450f825d0cf6536c190804508de03fa099c007004e18443a28133143e00e63468038826721ac3bb8865000e009c308822f004a114434692d703ad01fe0138611000e01fa05fc00702662a8409d814d017e0d6c539814f00ff1a3403f40d58c561d0c432886b004a1f6c3bb80d5065e090c36582490089053e35b862b027e001c1918a1f11961d14437880b24760f9453581b103a600920a6c0071512001c7578a968277009c3084133804e1a1c308409d80b65374a4492ed29120b0c04e411f9c52012a084c02715b10296052915f0265041e37b802480d701ac0834027a7ba009c1f3408ba0220092013ce6b000e2a7c013808b011a135c01240f38746485a013c00714d6009c2cd802481cf17ac012402781ce009c0848a2d004e001c103874310ca16dc2698170804f009c7c380f2822b36440124027804e28b2079c027077d02d61b1812902761cf41af402781e6045405a874302e2009c8d68fb108a2090c012811f1ada25f452989311465047e012848b07cd03ce08a80b50e8621bc405886d108a0e0431e8171004e223408f89e512f228c44588a4f082210542ef85931daa0c1c0ea80f2822b04f40128027022a09fc8089554822b26d431e83e7009a001c22d40d1a93a38a42cb80d1029d039e00383d680ab048402a40278c4a34a4013820f0242007402ac0250332074c0da814c804f007431e888d004a066409081d3036a00c401394bc800b001471483e70486425c31281371535009e106873f004e0014107809100aa039c349876480ab009c002820f037601543928add041a009c50e802480ab009c002820f03762b7402a820d0e7e009c002820f03760244098820b03fe00747bc935d04ca1d942c78061035a2dfc5df8b610ba223e202ac20d004e024410580cf01b634e40124027841a083c098820b02c2057c2e88acb0262009c03180550e7a0454012416182c2059c27e802482cf0834105805502c3083c56b4055803a01520afc1eb10d217cc0ae873d29a2009207bc0f700c503ce26780f282ab2cb40124153818e093a0a8c6bf0ec201720a6d4bd006104f659c8024827316c46e7412f8cbe19a402d41239b1e1344031406980d2488a000c0011d1d0476000822680c30004030410d80020d62085c001220d041e000839481ff00043ec40f980023c0a077c0011f4d03ae000855681cf000478440e5800253ea070c001248d034e000839a817b00048f840b98002531a055c00116a1027e0008702813b00048f9409980023eaa04bc00126b5025600092b8810f000437040858002206a040c0011f8d01e6000903680db000489d406b800242c2034c0011ab5019e0008e7280bb00043ab405b80021ca202bc001071901561fe84748073097401c40539fe619bc2a3889a80972ff4002864f007300e400280450096017472c8001012221040224039804a00143158039008a520c272804b00ba0bb4492823d0b3a0004124865b0599012e0028045007200fc31580250cf6054201fc00701a500f602384bf1d0100e63438005800e001200dc37700c50016002803d00361d0c43287ef06e603fa00dc1e1000b00e401f8ab5128e00140488add0036009201fc03900c6001c01f800514c62844556403f81222b7401f874510ca20d45bf829b16c20bb45cc403f8baa2dfa01cce6b001a081c54d403780021fa201ac5dd00c500ce0538522803f116403140118c7200ac1658369036a520c49e40058c4a0014735800714d90016312800507ce090c84b8610800b001c79283810c4a2a6c00280910fde0dc412182e915b900162f283810c4a024452b800501f22b72002c6b9177e0cc43a193b91c5e21942a986cb0fb6179427286af11fa148a000cbd50552)))) (q (q (ReplayFast.packedGroup 6 0x362c89a926b0d6e4bec0fa40b18aa2152444d8026815f00842ca917501cd016e00080410042020407f8bfd08d2049409a8ff100b605c42e593e91ad2009a02dc021011e2ff42348595015e000c01880212842165402d85bb03e20a5481a95151b5a0902047c219218a3ea42d78184810305940398001004202042c480bf19b10206010800d00d205940b1949d0b2a4f3c0a081130222011474083e101de0fcc35b93a880d3000402780130089012e71b8f6902d605a46bf8ff11d3101060008017008a5244025800f0262004c3b980411119012e022810f002e1654025813517fa11a4027942300623a0c22b82cb044a09dc34384d4809f0004013404b821e045c79087731c16035c0b1814108fa1be43398725291e4092022c001011100ee0d180bf0102012c73281ab1d31008e35b92fb28d50086a2080070002008c0d840018d161cd400b869500020e9c5fe80e30b2a16cc00b873500020e9c34a80210b8e1dcc06c867f1e51008601080170e6a00041d3869505a5000676986910cfe013c09281350b2a04c434a80070e6a1e9400b800100522ff43639335228e0c340ad82910912093489e956905fa0be41c990cd1412052c0c940018d2a162402782d7024a04d42ca813102ca001c34587350f4a005c8ab83cf0ea604745fe880501c6120c03480010396172421a86df02e605d405882431216023c1ec817d22ce238c01d80451c0637e40318d1c808b011468b85271bed011626c80ed1a3500ee01d8045039a02f426c80c181da35fa05ecd7b0a4e352c0d58eaa808b011473b8e6f0a5a34d2022c0451cda149c697404589b20112058c0170d161654098873522ae2ff4228804f0f4a04d434a8007000204943a9811d100a072c5dd864710a21fdc1ba8a9e811f4224485404f826a165434a80070d161cd400b9157079e1a4433f875326f22ff404780b101c6120c91285c9088605d41558215009d02c60478595000e1a2c39a915726f21d4c33f8ed30d220f3c09281310d2a00a48a39335052205d403c82aa811f455c39a87530cfe1a442ca8131000e1e940928135002e0f0c4b590cd0186023c0148291227a375c5048ae0811f19fc3d286910186455c5fe8753000e04d434a868b09064894221804f8d562a7c5dd919314b9005e00b868b009d021e37c8026809f034400bc007011e2ff405e812b002e0e2c3d29242802f023c5fe80bd0256165400b804f025202c4060808701962eea05ec13b0179032e0478bfd009e11443d280170b2a02c434a867f116e158c09592430182021c2808a9e810f04a4027873d002e165490e82990632021c23080e50ea63af2060d2150532223205ed3d7098a1082058c38b011d025696e8026811f002400b81ae810302fc2c48de68027007435b801280cb001c004404581da34ca00ec007000a00748c98008808738a40068008808303141018191232d007603b80aa8027059c009808f0182032c06680cf003a0704040910c802701740098081008601140da815500821c9c0af83dd07c200c418e8a76808301940aa81b500ee00940c9861b031e06fca5e8041016241040189291021e048405e8d2101fd019639187250d46064a022c013008a05bc0e040458026010c040805d00ee011401289830c3606fca5e806507c2070c74180c702f602c2032c357203a05ec6d68e80808b01dc39383e1056648c2021c1770339004e02e8077111a010c00981890382064c2a8806480874d741f083df0e4a5062009c077111a05540da8013037e52f48208e8300620f84022815f021e04842bd81e9032603fc07a86a9012a0e44690401382c21d9400981c103ba44d2009c077111a05840aa81b5038a03140828043208200c49488e7502be1aa40094043809e010c4558122838b037488d81db204200920b0c201042105560b08015032501de0b3819d00ee0554a7f802680ef009c0b382c307a601841ef808f031200dc03b876483870f841ef81e9211d07060b38194837b001c0048005233a09140399537015501ce9538073004d024e0468093015501ce3b1816f037a01cc4e141bd82aa0eda0ddc009015602341d584bc835b06b400441b9a54e1d8c0308026836300240d7c005035b464c05541a7a4a201f20d2d291028616420d1c471168d004e39e8012833f054c073419d82a60092031c4b100c5066e25b80628333159403141978b9e018a012c5ed004906562f78024832717c4012418f89ca00920c4c4eb0049060e0ce8024830317a4012417b89c200920bbc5f9004905c6300802482df17dc012416d833e00920b3c199004905862d1802482bf169401241538b3a00920a7cea503dd04ae02783b4823f08dc095405380a635a2014c029023d0536a1e84fa827f00640a94139888204e209dc3cd064d04ae13c81e681e30b14095407b831201ea043c1af010d02b689f840e8153004404780a9006204440564037827e1b0401b912c816b15740314037800e00dc1f280270276090c05a8009014a1dd416880f0827f0b0c013413b8ec21b0402e413388fe3d6208fc02f085d00160028bc08213001459440ff800a277a016c005005903c6002829c81ab00141d640d1800a12b205fc00505c902d60028ba28157001453040a5800a2c4a048c005179102360028b7081130014572407f800a2eda038c0051719012e00289ee807f) (q (ReplayFast.packedGroup 6 0xc600a818c805b2eec00f8b8680531f2c0014027800e0004001868b16f62a5c5d4801f21d100961dd8002804719240744021803e2b4a00ec68b0005005e29f819e802b1e9400140138d2a000a008d23f0b11003e122897c801b0f8c1cb92bc801319fc00140058d22000e0328089000602ac013800904860dd43f9883f04be1904002400385ae000c044400980124dc40134009804e002401b924500ee0b0c8ca8e5b06d6003400780c501e61b041a49510801f465436b92451c360d3c00987a0801b0b0c04f8f26801301dc013800906c63e6400694a702220134007400d80ee009c0068008801f0d8c7cc82c32432429c35d80bb0532049c77f84f300d500361b18f990586486435d80bb022210ec02380310532004477f873b0139002600b8015252201dc01382c30d7602ec00489232a22012400883a31d0600c40b68f988013005c03b800d004e003c0028007218e0024174807121fa023200bc01500ee009c00782c3294e1e8486682f128b5005603b802705861e048ca83df0a96007416183df0d7602ec0098183058646543c0854b0d7605347e8818f2a21004e16183db002a1e02007c2c30d7602ec00987250d62005c1ef8021001e005604d80151d05008616187251286537400ec7a11fa20d1c0c1814c802f004c35d83d50a420452007c00f0159004e16186bb0cce396ca2d80c7219a0c94a8887a10d5e003e27180a8801b097c01340038006004c694400380020194001800f002e15f435f807121d211440068026802f000c343800500ca000400b400f80060194000800f0d0e001400bc08d00e200ec8eb400f8006054403283730fea1edc055803f014a01fc06f8d2b02a6009c0468187031e064a001c003012100360c7851e800702ac0328003007e003403f87b9004e054c0b780e7031e009404981b2801b00fc53780a48007019400180ab00fe009c1b7800100e200fc0d680050d1a496c0cc85ab1db620dc2f9882b020e02344e99438800705bc8f0807280032ff4001845100020034000802101fe00a400e800f0046005c1bd822100fa00b401a4021800200740018023004201f409b8bfd08ca049401e8997242d00865fe800308a20004006c021001a0024121802304960012014c01d000206e4051401d8006090c0008023000a001c004864110a20fec0554003800e00a400185530072000400e8003004202440cc807e8073431403940298002008c002801d004200e4013803d0052022c0dd40298002008c00e81310006154c0108595017e2ff401486b9279e0e141d792390522012c044403d8046000403e86c70146015a01cc001004600740108069004e077c0a08697280a044c07c401d8b2a3c74003801d0072000401180050c8e214480a8008803b000400e805d004601f436389bf17fa013c9d340398002008c0208004803b017401180070002000c2a98045003a00e4000801700f500d6010800101aa00d474d40398046000400e8017004216540ef805b01461d7c9df89c301e20564a4e889103421afc313821d0ee60f442918067012e4a442c382331a8e073a001c0070086000401180210b2a014c001803917fa4f3c1c2850b0a2e00f4013856f017601d49d386b11a221ce403640398002022400180690002008c01081df1122025434b4003800201a401c80530086005c2be800300f708841bd802d18c5000e2b8857d0d7e0004014802117fa14642858027237e50c4022807b22de000c7b7407b8042008c5fe83850b2a4f3c9d382cb056900e6029804300722ff42858517245e000401181bd0079013e0278026807b00848a393a70002009c91c86b10596022201cc05300721b1c03d40398002014c034802900724cec0b1807b011202641a282ff043600f420d808080f7008c00081b0807301cc02180530a16000407f80690b2a064c0c3803f021200e4004405d80021d8401386b500b9014e00080230042010c0298589034e01ea029c0530002008c03e802100f706ec0024053802e1d8c0b789c2809f1b1c4df82c124720bf428986b080971ae400b8e8300f6115c4fd82148087010c010802300a62ff41c28595279e001c09880290002009c35c83af274e48e4025829308ae0222025cf69011201ec22b8d4d052a03047ae404380020224000802300a6012c66c8c8d000a013c35c8043010a091449180aa810300040118021245e1a5c2ca811302224b7409792310d8e42fa025c00101fe001c0118021002e0dec022801d03be0504087804a80a7001c011800100a600040078089081e009a02dc02300425432029c005191a0106004803b848a02aa011cbfd0c9e1a1c000802308ee021a011c0530002008c03480410042005c02d8589017e00ec09a8bfd26fa1934234854d00063a0c044405b80a601040b7937c80a7000402d80412aca16540108bfd08d24cd4013805302de172a02dc00100461d94466802680770dec110802d1d31008e000808101fe0f24000808101fe2ff42348135004201a4020808f00b64df4326854d00463fc46a080031d06362c01d40238082000404080ff00b64df4326854d0b2a00845fe84690e424cd40479421024a04d40c28205042e04342348003221a44d40188283004649aa02dc0010042010404080ff011e2ff42349421024a04d4034805b030a081410b80af0162000c06e8031027e) (ReplayFast.packedGroup 5 0x1e4429f80b3014e47140ca402b8006036c005806d002e0004009801d000a162423f8cd90037006c1ae85271af1006e7ac819b1b01005e021829500b600aa005c00301b60024002801708a2002c36f84ff00be006c66c400b802e1144001802900d201ac0008013003a0014016853f0b1232cc00585890a7e32cc06486b90d5634dc03780b30c72466a005c88d001500b600b80030002004c00e8cd9003600bc26f802c8037004c0008029002e00cc00e801b16c100ce4e980b516f500be228851f0d7200b200bc003002600bc002803319b21e4400b40338006004c26c85271fe200c66bd85470a9a067a017c0030052014c0b2806900d6000406d8013003a00247ac8f4f28a211fc1438c97061e01943a9802f02f236040188cd9004a3d7c2a380331dd500c60098001003a11fc0018529000a1e4428c8f6b078e37a2017c0410002004c00e8e3903a208ac76b810b00a21932012c4d900c63602001c013000a000c0148f42800733640098009005e05fc0098009000a0004020802900963d0c01e875300ba33640018563004a0a54017c02f1b02066c0318f591e523d7a017c35d0a4e13646bc8f291af5009603980130056016c03b801900b600d41558077007a004c002802507f24f941f4402b874a0e7c1b18066804b00f4009801d006a016c03b82ab1b024f940cd81328007004c00280291e8633640398009000200ac001828720da0092001c02f094a000a015c3f9004e06640cb89c0804b009401e81a9036e399c71c87ab02ad009602b80308007009409182a1003a0aa414a802b08ae002c02580031eb100ae09182a919b200b466e84d91ea5009600e9450803300740028001019200bc00484a5005651440918019004a01142c44019800e00ac00c81488007000c0cb8aca804b010401780470012013401d8025006e00ac0a992a2809b011c661807a808b010400e804d28a2011400c8007007600dc0a340458b2203eca6b88130ea6012402280110316028402c807d00f201c46a2405980320604075404d8a82150c06c80590b12011c026804f135d016629f856f28a2006402c8cb31cb1016635c807500b101f62c88813023501ee973861e80474e740118dce802b00540d24077802a053a039c0151d49000e1a0800280e3005408f406d855a000a035c015028501a600a822280cf00544174065a2ae000a02ec0152485016e00a80fc80af00549484053802a4ada027d1a70005013648f80028097122400140498e9a000a023c75b000501163a4800280871cdc00140418e6a000a01fc01515f100f600a822080771d3c0014039802a2c3201bc3cf000500d600a8103029d))) (q (ReplayFast.packedGroup 4 0x33642c48753228e000c5bf81971d3607cc0fb8a1513ae01149c3815d025a1e4c070400d802e0074002801500da0024027800b19b216243a99147000600a40158451004600947eb85430036040400c800d0022054c069818f222d00ae01380010c7e213c422860f0c260fe40cb81f3138a2e1c5658055140d00a600a806d004e00740048005009e1d4c0058cd9000617cc0118029051e067a014cf590c123a4a011c451004a054c8c84017800200fc00a806d003a005a00ac01d002a0004014803f002f009c07b8038802b002c66c8005002e00a400a40178016336400e8009000a001c00080410052012ca6b8753002e0a3c7e19451003600ac2e18fd70a86382489a80c702020a1c15580230172059c08c402b803a04e200bc04b0ea600140058cd900520024012800d0a7e150c0cf400d8016336400180051026003400b40258a82413c008401b8082157c7eb85ca802f3d24797840d1d25002e0098029004e00140098001003a001c0cc8bbf17162a840cb801f1075000e00e80050026000c06d80010016013c0368753002e00ac00d802d004a00c429382391ebd00b600e801300020014001800b00da013c3a980db002e00ac00d8043005a0d8c05c402d8026002c002800300da036c66c879100a6019c997401b80d2032400d80b719b2) (q (ReplayFast.packedGroup 2 0x14004800d0106004400f863f10a21fdc1b8800f00c2276a008c01d000a275a006c001003a2dfc8c98003001700045238061170d0026002800b152e002409e8a6a80170004009801d153603dc544400980020512001c0490005001601b80038026003400a806d004e005c00485630002001400e804f0016) (ReplayFast.packedGroup 1 0x7000a004c001800900160004004801d04622dfa005c0212326002a002c0130006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35638 : (runProg 6 (evenMask 217) (s35638,get4 s35638 0) p35638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h74 h84 h94 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s35638 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,(R Z5008 u53 53),Z787,Z787⟩,⟨(R Z1601 u127 127),(R u61 Z6011 61),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u107 Z2438 107),Z7026,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3990,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5372 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1760,Z6366,Z1760,Z1760⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7407 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4506,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z5632,Z1129,Z1129⟩,⟨Z1937,(R Z6638 u108 108),Z1937,Z1937⟩,⟨Z2912,Z7612,Z2912,Z2912⟩⟩,⟨⟨(R u74 Z584 74),Z4789,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1341,(R (R Z5782 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2072,(R (R Z6844 u28 28) u108 108),Z2072,Z2072⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z807,Z5209,Z807,Z807⟩,⟨Z1642,Z6066,Z1642,Z1642⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7217 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z288,(R (R Z4118 u63 63) u127 127),Z288,Z288⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5416 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u107 Z1805 107),(R u61 Z6427 61),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2755,Z7461,Z2755,Z2755⟩⟩,⟨⟨(R u74 Z467 74),(R (R Z4635 u45 45) u53 53),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u71 Z1172 71),Z5666,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1972 u110 110),(R Z6754 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2957 121),Z7661,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z646,Z4838,Z646,Z646⟩,⟨Z1389,(R (R (R Z5836 u45 45) u63 63) u127 127),Z1389,Z1389⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6871,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z5269 u45 45),Z859,Z859⟩,⟨(R u65 Z1694 65),Z6202,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z7266,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z4274,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,(R (R Z5534 u29 29) u45 45),Z1056,Z1056⟩,⟨(R Z1844 u52 52),Z6510,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2813 126),(R Z7497 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u74 Z487 74),(R (R Z4689 u63 63) u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u84 Z1215 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2010 71),Z6787,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z7714 u108 108),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z705,Z4865,Z705,Z705⟩,⟨Z1432,(R (R Z5862 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u107 Z2235 107),Z6938,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),(R (R Z5312 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1740,(R Z6310 u28 28),Z1740,Z1740⟩,⟨(R u116 Z2644 116),Z7347,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4407 u29 29) u53 53),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1902,(R Z6566 u28 28),Z1902,Z1902⟩,⟨(R Z2873 u127 127),Z7547,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4731 u63 63) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1271 121),(R (R Z5742 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,Z6815,Z2044,Z2044⟩,⟨(R u126 Z3305 126),(R Z7751 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4924,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u61 Z5951 61),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2262,(R Z6993 u28 28),Z2262,Z2262⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,Z5036,Z794,Z794⟩,⟨(R Z1605 u127 127),Z6034,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2461,(R Z7192 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4012,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5381 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1764,(R u61 Z6379 61),Z1764,Z1764⟩,⟨(R u116 Z2706 116),Z7423,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z386,Z4531,Z386,Z386⟩,⟨(R u7 Z1139 7),(R Z5639 u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6674 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2920,Z7618,Z2920,Z2920⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4798 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5786,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2077,Z6851,Z2077,Z2077⟩,⟨Z3372,Z7802,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z5227 u29 29) u45 45),Z811,Z811⟩,⟨Z1652,Z6078,Z1652,Z1652⟩,⟨(R u121 Z2535 121),Z7232,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z292,Z4211,Z292,Z292⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5441,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1819,Z6446,Z1819,Z1819⟩,⟨Z2764,Z7468,Z2764,Z2764⟩⟩,⟨⟨(R u74 Z473 74),(R (R (R Z4646 u45 45) u63 63) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1182,(R Z5684 u45 45),Z1182,Z1182⟩,⟨Z1977,Z6759,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7674 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z652,Z4843,Z652,Z652⟩,⟨Z1393,(R (R Z5842 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6882,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z5285 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),Z6230,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2589 116),Z7275,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4311 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1064,(R (R Z5547 u29 29) u53 53),Z1064,Z1064⟩,⟨Z1851,Z6522,Z1851,Z1851⟩,⟨Z2821,(R Z7508 u108 108),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z491 74),Z4702,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u84 Z1221 84),Z5714,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2018 71),Z6794,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3102 116),(R Z7733 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u7 Z714 7),Z4883,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1437 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6953,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3500⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z910,(R (R Z5332 u29 29) u45 45),Z910,Z910⟩,⟨Z1746,Z6322,Z1746,Z1746⟩,⟨(R u116 Z2648 116),Z7364,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4418 u29 29) u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,Z5595,Z1105,Z1105⟩,⟨Z1909,(R u61 Z6579 61),Z1909,Z1909⟩,⟨(R Z2877 u127 127),(R Z7561 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z553,Z4745,Z553,Z553⟩,⟨(R u121 Z1279 121),(R Z5748 u53 53),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,Z6824,Z2053,Z2053⟩,⟨Z3318,(R (R Z7759 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R Z4948 u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,(R u61 Z5971 61),Z1559,Z1559⟩,⟨Z2339,(R (R Z6997 u28 28) u108 108),Z2339,Z2339⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,(R Z5043 u53 53),Z798,Z798⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6046,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7199,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z247,Z4038,Z247,Z247⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5396 u45 45) u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1787 u43 43),Z6390,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7444 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4542,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u7 Z1148 7),Z5650,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1956,Z6716,Z1956,Z1956⟩,⟨Z2924,(R Z7633 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z628,(R (R Z4822 u29 29) u53 53),Z628,Z628⟩,⟨Z1374,(R (R (R Z5822 u45 45) u63 63) u127 127),Z1374,Z1374⟩,⟨Z2081,Z6857,Z2081,Z2081⟩,⟨Z3382,(R Z7814 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z5243 u53 53),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1656 u94 94),(R Z6086 u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2544 121),(R Z7248 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z296,(R Z4237 u53 53),Z296,Z296⟩,⟨(R Z1046 u53 53),Z5496,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1825,Z6466,Z1825,Z1825⟩,⟨(R Z2770 u125 125),(R Z7475 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u74 Z479 74),(R Z4659 u53 53),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1197,Z5691,Z1197,Z1197⟩,⟨(R u7 Z1987 7),Z6773,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7690 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4848 u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1424,(R (R (R Z5849 u53 53) u63 63) u127 127),Z1424,Z1424⟩,⟨(R u74 Z2171 74),Z6906,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z5296,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,(R u61 Z6271 61),Z1712,Z1712⟩,⟨Z2611,(R Z7287 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z327 71),Z4362,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1073,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),Z1073,Z1073⟩,⟨(R Z1866 u108 108),(R u61 (R Z6539 u28 28) 61),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z7518 u108 108),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z514,(R Z4714 u53 53),Z514,Z514⟩,⟨(R u84 Z1225 84),(R Z5729 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),Z6800,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z7740 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4888 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1443,(R u61 Z5903 61),Z1443,Z1443⟩,⟨Z2254,(R Z6972 u28 28),Z2254,Z2254⟩,Z3517⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3866,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z941 u20 20),Z5350,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1752,(R Z6334 u108 108),Z1752,Z1752⟩,⟨Z2658,Z7383,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z4458,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,Z5606,Z1114,Z1114⟩,⟨Z1920,Z6606,Z1920,Z1920⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7589 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4771,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5752 u63 63) u127 127),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2059,Z6832,Z2059,Z2059⟩,⟨Z3326,Z7770,Z3326,Z3326⟩⟩,⟨⟨Z771,(R (R (R Z4978 u29 29) u63 63) u127 127),Z771,Z771⟩,⟨Z1580,(R Z5990 u28 28),Z1580,Z1580⟩,⟨(R (R Z2346 u110 110) u125 125),Z7010,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z803,(R (R Z5055 u63 63) u127 127),Z803,Z803⟩,⟨Z1638,Z6058,Z1638,Z1638⟩,⟨Z2489,(R Z7205 u28 28),Z2489,Z2489⟩⟩,⟨⟨Z270,Z4099,Z270,Z270⟩,⟨(R u84 Z1008 84),Z5406,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z1793 107),Z6414,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2746,(R Z7448 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z427 65),Z4566,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5656,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,Z6725,Z1963,Z1963⟩,⟨(R u121 Z2952 121),(R Z7646 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z635,(R Z4834 u53 53),Z635,Z635⟩,⟨Z1384,(R (R (R Z5827 u45 45) u63 63) u127 127),Z1384,Z1384⟩,⟨(R u121 Z2117 121),Z6864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,(R Z7837 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z5256,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z6178,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4249 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1050,Z5506,Z1050,Z1050⟩,⟨Z1833,(R Z6494 u28 28),Z1833,Z1833⟩,⟨(R u126 Z2806 126),(R Z7483 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z4672 u63 63) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u84 Z1209 84),(R Z5703 u53 53),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1995 7),Z6781,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7705,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z680,(R (R Z4858 u63 63) u127 127),Z680,Z680⟩,⟨(R u84 Z1428 84),(R Z5857 u53 53),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2230 107),Z6920,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5306 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,(R u61 Z6299 61),Z1726,Z1726⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z7314,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4374 u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R (R Z5573 u29 29) u53 53),Z1077,Z1077⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 (R Z6551 u28 28) 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z2855,Z7533,Z2855,Z2855⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4720 u53 53) u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1232,Z5736,Z1232,Z1232⟩,⟨Z2035,Z6811,Z2035,Z2035⟩,⟨(R u126 Z3301 126),(R (R Z7744 u28 28) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4899 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1490,(R u61 Z5923 61),Z1490,Z1490⟩,⟨Z2258,Z6986,Z2258,Z2258⟩,Z3524⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3915,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z945 84),Z5361,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1756,Z6350,Z1756,Z1756⟩,⟨(R u116 Z2695 116),Z7398,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4474,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u94 94),(R (R Z5616 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1924,(R (R u61 Z6615 61) u108 108),Z1924,Z1924⟩,⟨Z2908,Z7599,Z2908,Z2908⟩⟩,⟨⟨Z577,(R Z4780 u53 53),Z577,Z577⟩,⟨(R u74 Z1317 74),Z5772,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2068,(R Z6840 u28 28),Z2068,Z2068⟩,⟨Z3337,Z7779,Z3337,Z3337⟩⟩,⟨⟨Z779,(R (R Z4990 u63 63) u127 127),Z779,Z779⟩,⟨Z1585,(R u61 Z6003 61),Z1585,Z1585⟩,⟨Z2429,(R Z7018 u108 108),Z2429,Z2429⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z5010,Z788,Z788⟩,⟨(R Z1602 u127 127),(R Z6014 u108 108),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u107 Z2440 107),(R Z7027 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3996 u29 29),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z956,(R Z5374 u45 45),Z956,Z956⟩,⟨Z1761,Z6370,Z1761,Z1761⟩,⟨(R u116 Z2703 116),Z7411,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4508,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R Z5634 u53 53),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6642,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2913,Z7613,Z2913,Z2913⟩⟩,⟨⟨Z589,(R Z4791 u45 45),Z589,Z589⟩,⟨Z1358,(R Z5783 u53 53),Z1358,Z1358⟩,⟨Z2073,(R Z6847 u28 28),Z2073,Z2073⟩,⟨Z3355,Z7798,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R Z5214 u45 45),Z808,Z808⟩,⟨Z1649,Z6070,Z1649,Z1649⟩,⟨(R (R Z2503 u108 108) u110 110),Z7221,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨Z289,(R (R Z4119 u63 63) u127 127),Z289,Z289⟩,⟨(R u84 Z1013 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 Z1808 107),Z6430,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2757,Z7462,Z2757,Z2757⟩⟩,⟨⟨(R u74 Z469 74),(R Z4639 u45 45),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u71 Z1174 71),(R Z5668 u53 53),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1974 u110 110),Z6756,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2961 121),(R Z7663 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,Z4839,Z647,Z647⟩,⟨Z1390,(R (R (R Z5837 u45 45) u63 63) u127 127),Z1390,Z1390⟩,⟨(R u121 Z2126 121),Z6873,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3760,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z864,Z5270,Z864,Z864⟩,⟨(R u65 Z1695 65),Z6214,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2584 u49 49) u52 52) u58 58),(R Z7268 u108 108),(R (R (R Z2584 u49 49) u52 52) u58 58),(R (R (R Z2584 u49 49) u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z4290,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R (R Z5538 u29 29) u53 53),Z1058,Z1058⟩,⟨Z1845,(R u61 Z6511 61),Z1845,Z1845⟩,⟨(R u126 Z2815 126),(R Z7502 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4690 u63 63) u127 127),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1217,Z5710,Z1217,Z1217⟩,⟨(R u71 Z2012 71),Z6788,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7715,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4866,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,(R (R Z5868 u63 63) u127 127),Z1433,Z1433⟩,⟨(R (R u107 Z2236 107) u108 108),Z6939,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),Z5321,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1741,(R u61 (R Z6311 u28 28) 61),Z1741,Z1741⟩,⟨(R u116 Z2645 116),(R Z7356 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4411 u29 29),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5585 u29 29) u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1903,Z6570,Z1903,Z1903⟩,⟨Z2874,(R Z7548 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z540,(R (R Z4732 u63 63) u127 127),Z540,Z540⟩,⟨(R u121 Z1274 121),(R Z5743 u53 53),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2045,Z6818,Z2045,Z2045⟩,⟨(R u126 Z3306 126),(R Z7753 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4930,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1499 u125 125),Z5954,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,(R Z6994 u28 28),Z2332,Z2332⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z795,(R Z5038 u53 53),Z795,Z795⟩,⟨Z1606,(R u61 Z6039 61),Z1606,Z1606⟩,⟨Z2463,Z7195,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4022,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z999 84),(R Z5390 u45 45),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,Z6382,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7428,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z387,Z4532,Z387,Z387⟩,⟨(R u7 Z1141 7),Z5641,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,(R (R u61 Z6675 61) u108 108),Z1951,Z1951⟩,⟨(R u116 Z2921 116),Z7620,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z621 u45 45),Z4800,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1368,(R (R Z5787 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2078,(R Z6852 u108 108),Z2078,Z2078⟩,⟨Z3373,(R Z7804 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z5231 u29 29) u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1653 u94 94),(R u61 Z6079 61),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2538 121),(R Z7238 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z293,(R Z4223 u45 45),Z293,Z293⟩,⟨(R u84 Z1017 84),Z5462,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,Z6450,Z1820,Z1820⟩,⟨(R Z2766 u125 125),Z7469,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u74 Z476 74),(R (R (R Z4647 u45 45) u63 63) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1184,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1184,Z1184⟩,⟨(R u7 Z1981 7),(R Z6760 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7675,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z654,(R Z4845 u53 53),Z654,Z654⟩,⟨Z1421,(R (R Z5846 u63 63) u127 127),Z1421,Z1421⟩,⟨(R (R (R (R Z2159 u10 10) u41 41) u46 46) u58 58),Z6903,(R (R (R (R Z2159 u10 10) u41 41) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u41 41) u46 46) u58 58)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z888 u20 20),(R (R Z5288 u45 45) u53 53),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1703 65),(R u61 Z6247 61),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z7278,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4312 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1067,(R (R (R Z5550 u29 29) u63 63) u127 127),Z1067,Z1067⟩,⟨(R u116 Z1856 116),Z6530,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2825,Z7509,Z2825,Z2825⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4706 u63 63) u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1222,Z5715,Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z6795,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3104,(R Z7734 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z716 7),(R Z4885 u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1438 84),(R u61 Z5875 61),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6955 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3501⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3862,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,(R (R (R Z5339 u29 29) u63 63) u127 127),Z915,Z915⟩,⟨Z1749,Z6326,Z1749,Z1749⟩,⟨(R u116 Z2649 116),Z7370,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4419 u29 29) u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1106,(R (R Z5597 u63 63) u127 127),Z1106,Z1106⟩,⟨Z1911,(R Z6586 u108 108),Z1911,Z1911⟩,⟨Z2878,Z7572,Z2878,Z2878⟩⟩,⟨⟨Z555,(R Z4747 u53 53),Z555,Z555⟩,⟨(R u121 Z1280 121),(R (R (R Z5749 u53 53) u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,(R Z6825 u108 108),Z2055,Z2055⟩,⟨Z3319,(R (R Z7763 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z758,(R (R Z4951 u63 63) u127 127),Z758,Z758⟩,⟨(R Z1574 u29 29),Z5974,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7000 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z5045,Z799,Z799⟩,⟨(R (R Z1631 u28 28) u64 64),(R u61 Z6047 61),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7202,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z267,Z4042,Z267,Z267⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5399 u53 53),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1788,Z6398,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7445 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4548,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u7 Z1149 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨Z2928,Z7637,Z2928,Z2928⟩⟩,⟨⟨Z629,(R Z4824 u29 29),Z629,Z629⟩,⟨Z1378,(R (R Z5824 u45 45) u53 53),Z1378,Z1378⟩,⟨Z2082,Z6858,Z2082,Z2082⟩,⟨Z3384,(R Z7823 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨(R u65 Z845 65),(R (R Z5246 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1658 u94 94),Z6090,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2547 121),(R Z7250 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z297,(R Z4239 u53 53),Z297,Z297⟩,⟨(R (R Z1047 u29 29) u53 53),Z5497,(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨Z1827,Z6470,Z1827,Z1827⟩,⟨(R Z2771 u125 125),Z7476,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u74 Z480 74),Z4668,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1203 u20 20),(R (R Z5692 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1990 7),Z6774,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z7691 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4852,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u84 Z1425 84),Z5850,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6907 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3454⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z895,(R (R Z5297 u63 63) u127 127),Z895,Z895⟩,⟨Z1713,(R Z6278 u108 108),Z1713,Z1713⟩,⟨Z2613,Z7301,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4365 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1074,(R (R Z5568 u29 29) u53 53),Z1074,Z1074⟩,⟨Z1871,(R Z6542 u28 28),Z1871,Z1871⟩,⟨(R Z2850 u63 63),(R Z7522 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4716 u53 53),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1226 84),(R (R (R Z5731 u45 45) u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2030,(R Z6802 u108 108),Z2030,Z2030⟩,⟨(R u126 Z3201 126),(R Z7741 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4890 u53 53),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1484,(R u61 Z5911 61),Z1484,Z1484⟩,⟨Z2255,Z6976,Z2255,Z2255⟩,Z3519⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3868,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z942 u20 20),(R (R Z5351 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1753,(R (R u61 Z6335 61) u108 108),Z1753,Z1753⟩,⟨Z2659,(R Z7384 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),Z4462,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1118,(R (R Z5607 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1921,Z6610,Z1921,Z1921⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7590 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z573 74),Z4772,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58),(R (R (R Z5767 u45 45) u63 63) u127 127),(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58),(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2061,Z6833,Z2061,Z2061⟩,⟨Z3328,Z7776,Z3328,Z3328⟩⟩,⟨⟨Z774,Z4985,Z774,Z774⟩,⟨Z1581,Z5994,Z1581,Z1581⟩,⟨Z2401,(R Z7012 u108 108),Z2401,Z2401⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,(R (R Z5056 u63 63) u127 127),Z804,Z804⟩,⟨Z1639,(R u61 Z6059 61),Z1639,Z1639⟩,⟨Z2490,Z7209,Z2490,Z2490⟩⟩,⟨⟨Z285,(R Z4107 u53 53),Z285,Z285⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5407 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u107 Z1796 107),Z6418,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2748,(R (R Z7449 u28 28) u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),Z5661,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1966,Z6726,Z1966,Z1966⟩,⟨(R u121 Z2953 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z638,Z4835,Z638,Z638⟩,⟨Z1386,(R (R Z5832 u45 45) u53 53),Z1386,Z1386⟩,⟨(R u121 Z2119 121),(R Z6865 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,(R Z7839 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R Z5257 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z6182,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z7256 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4250 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,(R (R (R Z5520 u29 29) u63 63) u127 127),Z1051,Z1051⟩,⟨Z1836,Z6498,Z1836,Z1836⟩,⟨(R u126 Z2807 126),(R Z7491 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4679 u53 53),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1210,(R (R (R Z5704 u53 53) u63 63) u127 127),Z1210,Z1210⟩,⟨(R u7 Z1996 7),(R Z6783 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z7707,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z683 74),Z4861,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u84 Z1429 84),(R (R (R Z5859 u53 53) u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2232 107),Z6926,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z5308 u53 53),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,Z6302,Z1729,Z1729⟩,⟨(R u116 Z2640 116),Z7326,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4382 u29 29),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R Z5575 u29 29),Z1079,Z1079⟩,⟨Z1898,(R (R Z6554 u28 28) u108 108),Z1898,Z1898⟩,⟨Z2863,Z7540,Z2863,Z2863⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4726 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1265 121),(R (R Z5737 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2036,Z6812,Z2036,Z2036⟩,⟨(R u126 Z3302 126),(R Z7747 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4900 u53 53) u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u61 Z5935 61),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2259,Z6987,Z2259,Z2259⟩,Z3528⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3923,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z947 84),(R (R Z5362 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1757,Z6354,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7399,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4492,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1126 u94 94),(R (R Z5628 u45 45) u53 53),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1925,Z6618,Z1925,Z1925⟩,⟨(R u116 Z2909 116),Z7605,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z578,Z4782,Z578,Z578⟩,⟨(R u74 Z1322 74),(R (R Z5773 u63 63) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2069,(R Z6841 u28 28),Z2069,Z2069⟩,⟨Z3339,Z7782,Z3339,Z3339⟩⟩,⟨⟨Z780,Z4995,Z780,Z780⟩,⟨Z1590,Z6006,Z1590,Z1590⟩,⟨Z2431,Z7022,Z2431,Z2431⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3612,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,(R Z5017 u53 53),Z790,Z790⟩,⟨(R Z1603 u127 127),Z6018,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2451 u127 127),(R Z7031 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4002,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z5375,Z958,Z958⟩,⟨Z1762,Z6374,Z1762,Z1762⟩,⟨(R u116 Z2704 116),Z7417,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4510 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5636,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z6655 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2914,(R Z7614 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R Z597 u108 108),Z4792,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5784 u53 53),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2074,Z6849,Z2074,Z2074⟩,⟨Z3357,(R Z7799 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z809,Z5220,Z809,Z809⟩,⟨Z1650,(R u61 Z6071 61),Z1650,Z1650⟩,⟨(R Z2504 u110 110),Z7226,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z290,Z4190,Z290,Z290⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5427 u29 29) u53 53),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1814,(R Z6434 u108 108),Z1814,Z1814⟩,⟨Z2758,Z7463,Z2758,Z2758⟩⟩,⟨⟨(R u74 Z470 74),(R Z4642 u45 45),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u71 Z1175 71),Z5670,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1975 u110 110),Z6757,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2962 121),(R Z7669 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,(R Z4841 u45 45),Z649,Z649⟩,⟨Z1391,(R Z5839 u53 53),Z1391,Z1391⟩,⟨(R u121 Z2128 121),(R Z6874 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,Z5275,Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z6218 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7273,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z4306,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,(R (R (R Z5541 u29 29) u63 63) u127 127),Z1060,Z1060⟩,⟨(R u116 Z1847 116),Z6514,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2816 126),Z7504,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4691 u63 63) u127 127),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1219 84),Z5712,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),(R Z6789 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7723 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4867 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1434 84),(R (R (R Z5870 u53 53) u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6940,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3491⟩⟩,⟨⟨⟨Z156,Z3859,Z156,Z156⟩,⟨Z908,(R (R Z5326 u63 63) u127 127),Z908,Z908⟩,⟨Z1743,Z6314,Z1743,Z1743⟩,⟨(R u116 Z2646 116),(R Z7357 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4416 u29 29),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5586 u29 29) u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1905,Z6574,Z1905,Z1905⟩,⟨(R Z2875 u127 127),Z7552,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z546,Z4734,Z546,Z546⟩,⟨(R u121 Z1276 121),(R (R Z5746 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,Z6821,Z2047,Z2047⟩,⟨(R Z3315 u127 127),(R Z7754 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4933 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨Z2334,(R Z6995 u28 28),Z2334,Z2334⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,Z5040,Z796,Z796⟩,⟨Z1614,Z6042,Z1614,Z1614⟩,⟨Z2472,Z7196,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4034 u53 53),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5393 u45 45) u53 53),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1766,(R u61 Z6383 61),Z1766,Z1766⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7438,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4537 u53 53),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1953,(R Z6690 u108 108),Z1953,Z1953⟩,⟨(R u116 Z2922 116),(R Z7623 u108 108),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4811,(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1370,(R (R Z5788 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2079,Z6853,Z2079,Z2079⟩,⟨Z3375,(R Z7808 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5234 u29 29) u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1654 u94 94),Z6082,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2541 121),Z7242,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z294,Z4227,Z294,Z294⟩,⟨Z1023,Z5467,Z1023,Z1023⟩,⟨Z1822,(R u61 (R Z6455 u28 28) 61),Z1822,Z1822⟩,⟨(R Z2767 u125 125),(R Z7470 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u74 Z477 74),(R (R (R Z4648 u45 45) u63 63) u127 127),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1191,Z5687,Z1191,Z1191⟩,⟨(R u7 Z1984 7),Z6761,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7688 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z674 u10 10) u46 46),Z4846,(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨(R u84 Z1422 84),(R Z5847 u53 53),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2161 u10 10) u41 41) u46 46) u58 58),Z6904,(R (R (R (R Z2161 u10 10) u41 41) u46 46) u58 58),(R (R (R (R Z2161 u10 10) u41 41) u46 46) u58 58)⟩,Z3446⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3780,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z891 84),(R (R (R Z5291 u45 45) u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),Z6258,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),(R Z7279 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4330,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1070,(R (R Z5559 u29 29) u45 45),Z1070,Z1070⟩,⟨(R u116 Z1860 116),(R Z6534 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2832,Z7514,Z2832,Z2832⟩⟩,⟨⟨Z493,(R Z4710 u53 53),Z493,Z493⟩,⟨Z1223,(R (R Z5716 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u71 Z2021 71),Z6798,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z3115 116),(R Z7735 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z719 7),Z4886,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1439,(R u61 Z5895 61),Z1439,Z1439⟩,⟨(R u107 Z2241 107),(R Z6961 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3503⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3863,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z938 u20 20),Z5346,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1750,(R u61 Z6327 61),Z1750,Z1750⟩,⟨Z2655,Z7378,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4420 u29 29) u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,Z5602,Z1108,Z1108⟩,⟨Z1914,Z6598,Z1914,Z1914⟩,⟨Z2888,(R Z7578 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z564,Z4749,Z564,Z564⟩,⟨Z1282,Z5750,Z1282,Z1282⟩,⟨Z2057,Z6826,Z2057,Z2057⟩,⟨Z3321,(R (R Z7765 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z768,Z4964,Z768,Z768⟩,⟨(R (R Z1577 u29 29) u63 63),Z5978,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7003,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,(R (R Z5046 u63 63) u127 127),Z800,Z800⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6050,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7203,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4046 u63 63) u127 127),Z268,Z268⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5401,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1789 u43 43),Z6406,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7446 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4551 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u71 Z1158 71),Z5653,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1960,Z6723,Z1960,Z1960⟩,⟨(R u121 Z2949 121),(R Z7639 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z631,(R (R (R Z4825 u29 29) u63 63) u127 127),Z631,Z631⟩,⟨Z1379,(R Z5825 u45 45),Z1379,Z1379⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6859 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3385,Z7824,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z6098,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z7251 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z298,Z4243,Z298,Z298⟩,⟨(R (R Z1048 u29 29) u53 53),(R (R Z5498 u63 63) u127 127),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1829,(R u61 Z6471 61),Z1829,Z1829⟩,⟨(R u126 Z2800 126),Z7478,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u74 Z481 74),(R (R Z4670 u63 63) u127 127),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R Z1205 u20 20),Z5696,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1992 7),(R Z6775 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7693 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4855 u53 53),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1426,(R (R Z5851 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u107 Z2226 107),Z6911,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3455⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z5299 u53 53),Z897,Z897⟩,⟨Z1723,Z6294,Z1723,Z1723⟩,⟨Z2632,Z7304,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4366 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1075,(R Z5570 u29 29),Z1075,Z1075⟩,⟨(R Z1893 u45 45),(R Z6546 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2852,(R Z7525 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4718 u53 53) u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1227 84),Z5732,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2031,(R Z6808 u28 28),Z2031,Z2031⟩,⟨(R u126 Z3204 126),(R Z7742 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4892,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1485,(R u61 (R Z5915 u28 28) 61),Z1485,Z1485⟩,⟨Z2256,(R Z6978 u108 108),Z2256,Z2256⟩,Z3521⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3875,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z943,Z5353,Z943,Z943⟩,⟨Z1754,Z6338,Z1754,Z1754⟩,⟨Z2665,Z7385,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4466 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1121,(R Z5613 u53 53),Z1121,Z1121⟩,⟨Z1922,(R u61 Z6611 61),Z1922,Z1922⟩,⟨(R u116 Z2905 116),(R Z7591 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u74 Z574 74),Z4774,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),Z5768,(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58)⟩,⟨Z2064,Z6834,Z2064,Z2064⟩,⟨Z3333,Z7777,Z3333,Z3333⟩⟩,⟨⟨Z776,(R Z4987 u53 53),Z776,Z776⟩,⟨Z1582,Z5998,Z1582,Z1582⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z7016,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z805,(R Z5200 u45 45),Z805,Z805⟩,⟨Z1640,(R Z6062 u28 28),Z1640,Z1640⟩,⟨Z2500,(R Z7211 u108 108),Z2500,Z2500⟩⟩,⟨⟨Z286,Z4111,Z286,Z286⟩,⟨(R u84 Z1010 84),(R Z5413 u53 53),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u107 Z1799 107),Z6422,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2749,(R Z7452 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4586 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R (R Z5662 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,(R Z6727 u108 108),Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z7654,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z641,Z4836,Z641,Z641⟩,⟨Z1387,(R (R Z5833 u45 45) u53 53),Z1387,Z1387⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6869,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3422,(R Z7843 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z5258,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z6190,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7259,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4251 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,(R (R (R Z5531 u29 29) u63 63) u127 127),Z1053,Z1053⟩,⟨(R Z1839 u52 52),Z6502,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2809 126),Z7493,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u74 Z485 74),Z4683,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1212,Z5705,Z1212,Z1212⟩,⟨(R u7 Z1997 7),Z6785,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7708 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u74 Z689 74),Z4862,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1430,Z5860,Z1430,Z1430⟩,⟨(R u107 Z2233 107),Z6927,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),(R (R (R Z5309 u53 53) u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1735,Z6306,Z1735,Z1735⟩,⟨(R u116 Z2642 116),Z7337,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4392 u29 29) u45 45),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,(R (R (R Z5576 u29 29) u63 63) u127 127),Z1082,Z1082⟩,⟨Z1899,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z1899,Z1899⟩,⟨Z2864,(R Z7542 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4727 u63 63) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 Z1268 121),(R Z5739 u53 53),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2041,Z6813,Z2041,Z2041⟩,⟨(R u126 Z3303 126),(R Z7749 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4902 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R u61 Z5939 61) u108 108),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2260,(R Z6988 u108 108),Z2260,Z2260⟩,Z3530⟩⟩,⟨⟨⟨Z189,(R (R Z3971 u63 63) u127 127),Z189,Z189⟩,⟨(R u84 Z948 84),Z5363,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1758,Z6358,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7400,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4498 u53 53),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u94 94),(R Z5629 u45 45),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1928,Z6626,Z1928,Z1928⟩,⟨(R u116 Z2910 116),Z7607,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z580,(R (R Z4783 u63 63) u127 127),Z580,Z580⟩,⟨(R u74 Z1328 74),Z5777,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2070,(R Z6842 u28 28),Z2070,Z2070⟩,⟨Z3351,(R Z7783 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z783,Z5000,Z783,Z783⟩,⟨Z1591,(R u61 Z6007 61),Z1591,Z1591⟩,⟨(R u107 Z2432 107),(R Z7023 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z791,(R (R Z5020 u63 63) u127 127),Z791,Z791⟩,⟨(R Z1604 u127 127),Z6026,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,Z7182,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z5380,Z969,Z969⟩,⟨Z1763,Z6378,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7419 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4512 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6658 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2916 116),Z7615,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z599,Z4793,Z599,Z599⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z5785 u53 53) u63 63) u127 127),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2076,Z6850,Z2076,Z2076⟩,⟨Z3359,Z7800,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z810,(R (R Z5221 u63 63) u127 127),Z810,Z810⟩,⟨Z1651,Z6074,Z1651,Z1651⟩,⟨(R (R Z2506 u108 108) u110 110),Z7227,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨Z291,(R Z4199 u29 29),Z291,Z291⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5430 u29 29) u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1818,Z6438,Z1818,Z1818⟩,⟨Z2761,(R Z7464 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u74 Z472 74),(R Z4644 u45 45),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1177,(R (R Z5671 u63 63) u127 127),Z1177,Z1177⟩,⟨(R Z1976 u110 110),Z6758,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2963 121),Z7673,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z651,Z4842,Z651,Z651⟩,⟨Z1392,Z5841,Z1392,Z1392⟩,⟨Z2136,(R Z6880 u108 108),Z2136,Z2136⟩,Z3441⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3763,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z885 u20 20),(R (R Z5276 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),Z6222,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7274 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4310 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1062,(R (R Z5543 u29 29) u45 45),Z1062,Z1062⟩,⟨(R u116 Z1850 116),(R Z6518 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2818 126),Z7506,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 Z490 74),(R (R Z4692 u63 63) u127 127),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u84 Z1220 84),(R Z5713 u53 53),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),Z6793,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7727 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4882 u45 45) u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),(R (R (R Z5871 u53 53) u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6942 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3498⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3860,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z909,(R Z5327 u29 29),Z909,Z909⟩,⟨Z1744,Z6318,Z1744,Z1744⟩,⟨(R u116 Z2647 116),(R (R Z7358 u28 28) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4417 u29 29) u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R Z5594 u53 53),Z1103,Z1103⟩,⟨Z1908,Z6578,Z1908,Z1908⟩,⟨(R Z2876 u127 127),(R Z7553 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z551,Z4739,Z551,Z551⟩,⟨(R u121 Z1277 121),(R Z5747 u53 53),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2048,Z6823,Z2048,Z2048⟩,⟨Z3317,(R (R Z7755 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4936 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,Z5970,Z1558,Z1558⟩,⟨Z2336,(R Z6996 u28 28),Z2336,Z2336⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z797,(R (R Z5041 u63 63) u127 127),Z797,Z797⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u61 Z6043 61),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7198 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4036 u53 53),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5394 u45 45),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1771,(R Z6386 u108 108),Z1771,Z1771⟩,⟨(R u116 Z2709 116),(R Z7440 u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4539 u53 53),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u7 Z1146 7),(R (R (R Z5649 u53 53) u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,(R Z6698 u108 108),Z1954,Z1954⟩,⟨(R u116 Z2923 116),(R Z7627 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4816 u29 29),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1373,(R (R Z5819 u45 45) u53 53),Z1373,Z1373⟩,⟨Z2080,Z6856,Z2080,Z2080⟩,⟨Z3378,(R Z7812 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3679,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z5240,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1655 u94 94),(R u61 Z6083 61),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2542 121),(R Z7244 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z295,Z4232,Z295,Z295⟩,⟨(R Z1044 u29 29),Z5492,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1823,Z6462,Z1823,Z1823⟩,⟨(R Z2769 u125 125),Z7474,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u74 Z478 74),Z4651,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1196,(R Z5689 u53 53),Z1196,Z1196⟩,⟨(R u7 Z1986 7),Z6772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7689 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4847,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1423,(R Z5848 u53 53),Z1423,Z1423⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6905,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3447⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3782,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z892 84),(R Z5294 u53 53),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,Z6270,Z1706,Z1706⟩,⟨(R u116 Z2602 116),(R Z7283 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4350,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1072,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1072,Z1072⟩,⟨(R u116 Z1863 116),(R Z6538 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2848 u53 53),Z7516,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z499,(R Z4711 u53 53),Z499,Z499⟩,⟨Z1224,(R (R Z5728 u45 45) u53 53),Z1224,Z1224⟩,⟨(R u71 Z2022 71),Z6799,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u108 108),(R (R Z7737 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z720 7),Z4887,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1440 84),(R u61 Z5899 61),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2253,Z6965,Z2253,Z2253⟩,Z3505⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3864,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R Z5348 u53 53),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1751,Z6330,Z1751,Z1751⟩,⟨Z2656,(R Z7379 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z342 7),(R Z4455 u53 53),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1112,(R Z5604 u53 53),Z1112,Z1112⟩,⟨Z1919,Z6602,Z1919,Z1919⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7582,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4750 u63 63) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1288,(R (R Z5751 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2058,Z6831,Z2058,Z2058⟩,⟨Z3322,Z7769,Z3322,Z3322⟩⟩,⟨⟨Z770,(R Z4977 u29 29),Z770,Z770⟩,⟨(R (R Z1579 u29 29) u63 63),Z5986,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7009,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z801,(R (R (R Z5053 u53 53) u63 63) u127 127),Z801,Z801⟩,⟨Z1637,(R u61 Z6055 61),Z1637,Z1637⟩,⟨Z2488,Z7204,Z2488,Z2488⟩⟩,⟨⟨Z269,Z4055,Z269,Z269⟩,⟨(R u84 Z1007 84),(R (R Z5402 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1791 u43 43),(R u61 (R Z6411 u28 28) 61),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2713 116),(R Z7447 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4559 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z5655 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1962,Z6724,Z1962,Z1962⟩,⟨(R u121 Z2951 121),(R Z7645 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z632,Z4832,Z632,Z632⟩,⟨Z1381,(R Z5826 u45 45),Z1381,Z1381⟩,⟨(R u121 Z2115 121),Z6860,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,(R Z7827 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z5251,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z6174,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R Z7252 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4246,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R (R Z5505 u53 53) u63 63) u127 127),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1831,(R Z6478 u108 108),Z1831,Z1831⟩,⟨(R u126 Z2803 126),(R Z7479 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z4671 u63 63) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R Z1207 u20 20),(R (R Z5697 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1993 7),Z6776,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z7699,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z679 74),Z4856,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1427,(R (R Z5852 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u107 Z2228 107),(R Z6913 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,(R (R Z5302 u63 63) u127 127),Z899,Z899⟩,⟨Z1724,Z6298,Z1724,Z1724⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z7308,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4371 u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R (R (R Z5571 u29 29) u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R Z1895 u45 45) u53 53),(R u61 (R Z6547 u28 28) 61),(R (R Z1895 u45 45) u53 53),(R (R Z1895 u45 45) u53 53)⟩,⟨Z2854,(R (R Z7527 u28 28) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4719 u53 53) u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1228,(R Z5734 u53 53),Z1228,Z1228⟩,⟨Z2032,Z6810,Z2032,Z2032⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7743 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4893 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1487,(R u61 Z5919 61),Z1487,Z1487⟩,⟨Z2257,(R Z6982 u28 28),Z2257,Z2257⟩,Z3522⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3881,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z944 84),Z5356,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1755,Z6346,Z1755,Z1755⟩,⟨(R u116 Z2694 116),(R Z7388 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4467 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1123 u94 94),Z5614,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1923,(R Z6614 u108 108),Z1923,Z1923⟩,⟨Z2907,(R (R Z7593 u28 28) u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u74 Z575 74),Z4777,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5770 u53 53),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2067,(R Z6835 u108 108),Z2067,Z2067⟩,⟨Z3335,(R Z7778 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z777,Z4989,Z777,Z777⟩,⟨Z1584,Z6002,Z1584,Z1584⟩,⟨(R u107 Z2428 107),Z7017,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,(R (R Z5207 u63 63) u127 127),Z806,Z806⟩,⟨Z1641,(R u61 (R Z6063 u28 28) 61),Z1641,Z1641⟩,⟨(R (R Z2501 u108 108) u110 110),Z7215,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5414 u53 53) u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u107 Z1802 107),Z6426,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2751,Z7455,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z431 65),(R Z4627 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),Z5665,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1971 u110 110),Z6753,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2956 121),Z7660,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z644,(R (R Z4837 u63 63) u127 127),Z644,Z644⟩,⟨Z1388,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),Z1388,Z1388⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6870 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R (R Z5267 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z6198,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z7265,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4266,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R Z5532 u29 29),Z1054,Z1054⟩,⟨(R Z1843 u52 52),Z6506,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2812 126),Z7495,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u74 Z486 74),Z4686,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u84 Z1213 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2007 71),Z6786,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z7713,Z3071,Z3071⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4864 u53 53),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1431 84),(R (R Z5861 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2234 107),Z6934,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5311 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1739,(R u61 Z6307 61),Z1739,Z1739⟩,⟨(R u116 Z2643 116),Z7338,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z334,(R Z4399 u29 29),Z334,Z334⟩,⟨Z1088,(R (R Z5581 u29 29) u53 53),Z1088,Z1088⟩,⟨Z1900,(R u61 (R Z6559 u28 28) 61),Z1900,Z1900⟩,⟨(R Z2872 u127 127),Z7546,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4730 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1270 121),Z5741,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2042,(R Z6814 u108 108),Z2042,Z2042⟩,⟨(R u126 Z3304 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4903 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u61 Z5943 61),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2261,(R Z6992 u28 28),Z2261,Z2261⟩,Z3533⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,⟨(R u84 Z950 84),Z5367,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1759,(R u61 (R Z6363 u28 28) 61),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7405,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4500 u53 53),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5631 u45 45) u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1931,Z6634,Z1931,Z1931⟩,⟨(R u116 Z2911 116),(R Z7608 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u74 Z583 74),Z4787,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1336 u94 94),(R (R Z5778 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2071,(R Z6843 u28 28),Z2071,Z2071⟩,⟨Z3352,(R Z7787 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z785,(R (R Z5001 u63 63) u127 127),Z785,Z785⟩,⟨Z1600,Z6010,Z1600,Z1600⟩,⟨(R u107 Z2434 107),Z7024,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3608⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35638 ok35638)
