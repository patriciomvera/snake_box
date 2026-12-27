import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 1450151) (lf 94563637755948) (lf 1450151) (lf 1450151)) (node (lf 98530627489893313900199942) (lf 8486511185782886891584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407143526599)) (node (node (lf 1695889) (lf 3539321) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 98961684267060) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 1035945568885194828) (lf 7449862223) (lf 7449862223)) (lf 16040943847)) (node (node (lf 963870386017198226) (lf 136347495596043) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11437512784544503578662) (lf 1080963973643862070) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631495) (lf 8634103164865969160278) (lf 122609976631495) (lf 122609976631495)) (lf 2039929)) (node (node (lf 15101075617) (lf 1008889885857775640) (lf 15101075617) (lf 15101075617)) (node (lf 12953575607) (lf 1035930175722389562) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 101165136936982) (lf 15101321431) (lf 15101321431)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 1116987273641623596) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453701) (lf 1026930672914759752) (lf 44535120453701) (lf 44535120453701)) (lf 66527500738633)) (node (node (lf 1712273) (lf 1026915279751708683) (lf 1712273) (lf 1712273)) (node (lf 12953460911) (lf 1116991671688134708) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 1080989262411497548) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107217)) (node (node (lf 828750302635278484) (lf 7895981166252251250712) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107974297) (lf 9150548930943806783542) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769431) (lf 8855473103149164445786) (lf 66526963769431) (lf 66526963769431)) (lf 140753864851644)) (node (node (lf 12013887651) (lf 8412679151501408124952) (lf 12013887651) (lf 12013887651)) (node (lf 106115557105825) (lf 8486529196882861523002) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025113761) (lf 828755801064947750) (lf 123710025113761) (lf 123710025113761)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458404) (lf 8634103141776224976940) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 8486466154184659615816) (lf 1663051) (lf 1663051)) (lf 131407411765419)) (node (node (lf 12013723795) (lf 1080963973643681803) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 8486529193584326639668) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898670224) (lf 1026940568519524436) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1666396739890462770)) (node (node (lf 12684894349) (lf 8855256894083166552088) (lf 12684894349) (lf 12684894349)) (node (lf 1414164371814629418) (lf 8855473083357955145782) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103971162662587912732344344) (lf 9150666049822886068324) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17249018081)) (node (node (lf 12148056227) (lf 8634112137980363456536) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 101166479114282) (lf 15772459235) (lf 15772459235)) (lf 3391789))) (node (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 7379562419573154644020) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 8634112164368642523208) (lf 42336231399437) (lf 42336231399437)) (lf 62129856929839)) (node (node (lf 12147957909) (lf 119852807847947) (lf 12147957909) (lf 12147957909)) (node (lf 169328347856932) (lf 900819986133090358) (lf 169328347856932) (lf 169328347856932)) (node (lf 48933972369429) (lf 1117019159478976596) (lf 48933972369429) (lf 48933972369429)) (lf 8121147495)) (node (node (lf 6375858207) (lf 8265006119719660945432) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 8486403096093294919738) (lf 12953559213) (lf 12953559213)) (node (lf 122060489179290) (lf 792710506137124876) (lf 122060489179290) (lf 122060489179290)) (lf 3383707)) (node (node (lf 56628540203047) (lf 837764093791649836) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042021381) (lf 1080969471202066496) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497681093) (lf 12348883032) (lf 130307497681093) (lf 130307497681093)) (lf 3424567)))) (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 1515685) (lf 1026915279751970860) (lf 1515685) (lf 1515685)) (node (lf 118210990497987) (lf 8486529200181396406336) (lf 118210990497987) (lf 118210990497987)) (lf 1071983720075411622)) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 1026919677798481972) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 1026940568519524428) (lf 16040730831) (lf 16040730831)) (lf 16040943791)) (node (node (lf 18143619768341) (lf 1053962166686400523) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 1008906378532257846) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 9150621006130030886998) (lf 135804653068439) (lf 135804653068439)) (lf 206716307161176)) (node (node (lf 123708011454609) (lf 1080947480969445400) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819292335) (lf 8043744288718243676218) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 82470352125974) (lf 14967070927) (lf 14967070927)) (lf 3277079))) (node (node (node (lf 2483134469) (lf 3277139) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 8855401020266358947884) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874311) (lf 1117002666804346952) (lf 57729796874311) (lf 57729796874311)) (lf 1925227)) (node (node (lf 1204243) (lf 900818886352863243) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 8486466143189543338036) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298454544) (lf 1117019159478976588) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 141303419117745)) (node (node (lf 12550627475) (lf 9150359763266782461976) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184567) (lf 8634058111277509328950) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882073) (lf 8486529217773582450784) (lf 66526426882073) (lf 66526426882073)) (lf 16577716415)) (node (node (lf 29140078338083) (lf 9150548914451132366872) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602264933595545760) (lf 8855473085556978401338) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709957996704) (lf 882806693175001126) (lf 123709957996704) (lf 123709957996704)) (lf 3227941))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 7379517383576880857140) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509461699) (lf 8265123239698251857992) (lf 129206509461699) (lf 129206509461699)) (lf 1062978719843958954)) (node (node (lf 1220629) (lf 1026922976333217803) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 837769591886659638) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 1117012562409111636) (lf 5839167571) (lf 5839167571)) (lf 2007219)) (node (node (lf 103364831690892) (lf 7896044216647034552344) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559979) (lf 864793388137316410) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 134702523662358) (lf 1794139) (lf 1794139)) (lf 17248821441)) (node (node (lf 11611185285) (lf 9150666008041444212760) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 1008911876090331200) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 909820590197129258) (lf 15504007363) (lf 15504007363)) (lf 3178801))) (node (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 8043645206227906461748) (lf 3154468903) (lf 3154468903)) (node (lf 5436448781) (lf 9150666034429723279432) (lf 5436448781) (lf 5436448781)) (lf 61030076833839)) (node (node (lf 1237015) (lf 126450682920971) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 8412616117599299239990) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385237) (lf 8265123247394833252438) (lf 5973385237) (lf 5973385237)) (lf 7986798647)) (node (node (lf 53330676293657) (lf 8855301930079440338968) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548461) (lf 963872580610654266) (lf 1548461) (lf 1548461)) (node (lf 745549) (lf 909804097522712588) (lf 745549) (lf 745549)) (lf 3260685)) (node (node (lf 12282290339) (lf 8633913990591875072044) (lf 12282290339) (lf 12282290339)) (node (lf 97926681115943860034904068) (lf 8412679173491640680512) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099008066820260004) (lf 7674737355146901635140) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 1116987273641558060) (lf 58827831877675) (lf 58827831877675)) (node (lf 127008023060679) (lf 8855473088855513284672) (lf 127008023060679) (lf 127008023060679)) (lf 62129454243941)) (node (node (lf 5436088337) (lf 819749693805658123) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 1116991671688069172) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972615) (lf 1117012562409111628) (lf 14966972615) (lf 14966972615)) (lf 1974385)) (node (node (lf 10330573015638421454868) (lf 1053967664244621323) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7010591510958326464662) (lf 1080963973643927606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 8486511200076538052698) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284664)) (node (node (lf 2885984291) (lf 1008889885857841176) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028272) (lf 8265123232001670463546) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 828753601639006240) (lf 53332690018385) (lf 53332690018385)) (lf 3195163))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064430763) (lf 8634058105779951190060) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57730333745221) (lf 1026930672914825288) (lf 57730333745221) (lf 57730333745221)) (lf 1630363545428901930)) (node (node (lf 1812127763) (lf 1026919677798285323) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 8486484157588052852788) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353743) (lf 981902372551442516) (lf 132506252353743) (lf 132506252353743)) (lf 9445818464107209818288)) (node (node (lf 119859250946194) (lf 7896017195049270280216) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115288703129) (lf 8486511180285328752694) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526426865737) (lf 8855491120846208843872) (lf 66526426865737) (lf 66526426865737)) (lf 140753998954686)) (node (node (lf 55528894341157) (lf 8486511163792654336024) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 900825483691229248) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 101166210547750) (lf 1859683) (lf 1859683)) (lf 3211559))) (node (node (node (lf 1253521) (lf 3408231) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 8855256909476329340980) (lf 103915460010125) (lf 103915460010125)) (node (lf 128656686538946) (lf 8486511190180933402696) (lf 128656686538946) (lf 128656686538946)) (lf 15906726061)) (node (node (lf 46732801155093) (lf 105558217064459) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 864791189114060854) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 1080987063388209236) (lf 5839151123) (lf 5839151123)) (lf 1859795)) (node (node (lf 2214846487) (lf 8486340027006813945880) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 8265006138411358617658) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6107521051) (lf 16442523736) (lf 6107521051) (lf 6107521051)) (lf 3260675)) (node (node (lf 15369281669) (lf 8043591158634331406380) (lf 15369281669) (lf 15369281669)) (node (lf 46734143692867) (lf 1080969471202000960) (lf 46734143692867) (lf 46734143692867)) (node (lf 8634112179769926238370) (lf 96764003287088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309873))) (node (node (node (lf 11611021453) (lf 3424627) (lf 11611021453) (lf 11611021453)) (node (lf 7449468967) (lf 9150449850652492824628) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 125351037141068) (lf 5436465223) (lf 5436465223)) (lf 16175194347)) (node (node (lf 47832446984211) (lf 123151745449991) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 9150485880549023481910) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 8855419057754612645974) (lf 1761367) (lf 1761367)) (lf 16712130775)) (node (node (lf 10625756967207516225552) (lf 7896107267041817853976) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356211759) (lf 1035930175722324026) (lf 35738356211759) (lf 35738356211759)) (node (lf 1567305452923551820) (lf 828753600833699860) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3211535)) (node (node (lf 15503646887) (lf 8043645201829859950636) (lf 15503646887) (lf 15503646887)) (node (lf 109964384813188) (lf 9150548936441364922432) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892455) (lf 936856481612562500) (lf 1892455) (lf 1892455)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1026915279752036396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035941177416278210) (lf 109956800544840) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 62129454243913)) (node (node (lf 11879456909) (lf 94563100622859) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 1026919677798547508) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434569) (lf 1080987063388209228) (lf 62127843434569) (lf 62127843434569)) (lf 62129454063665)) (node (node (lf 10268893333) (lf 7084324427007554584600) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651826838) (lf 8412679167994082541622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 8486529214475047567450) (lf 48934106603593) (lf 48934106603593)) (lf 2105533)) (node (node (lf 11476967587) (lf 1080947480969510936) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421857) (lf 8412724206189379584058) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510288929) (lf 765702102512386084) (lf 6510288929) (lf 6510288929)) (lf 3326235))) (node (node (node (lf 1613957) (lf 3342681) (lf 1613957) (lf 1613957)) (node (lf 26941055131685) (lf 8634085127377715462188) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512069) (lf 1117002666804412488) (lf 13490512069) (lf 13490512069)) (lf 130307900334283)) (node (node (lf 10403094675) (lf 100061195714567) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 8412724202890844700724) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353681) (lf 1053959967663112276) (lf 132506252353681) (lf 132506252353681)) (lf 974899)) (node (node (lf 10403094669) (lf 819738700702728216) (lf 10403094669) (lf 10403094669)) (node (lf 16711688377) (lf 8486529194683838267446) (lf 16711688377) (lf 16711688377)) (node (lf 53332287234073) (lf 8855473108646722584676) (lf 53332287234073) (lf 53332287234073)) (lf 2105585)) (node (node (lf 10773348927599370608674) (lf 8486529178191163850776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5033746499) (lf 8265042170506912530496) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 91266445148198) (lf 7181492323) (lf 7181492323)) (lf 3195179))) (node (node (node (lf 109961364504708) (lf 3391851) (lf 109961364504708) (lf 109961364504708)) (node (lf 8707655931444491223180) (lf 837768492375031860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 8486529204579442917448) (lf 44535388921925) (lf 44535388921925)) (lf 1080994218402152620)) (node (node (lf 10268876947) (lf 1008916274136809479) (lf 10268876947) (lf 10268876947)) (node (lf 12550824099) (lf 8412580088802280210486) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1080989262411497556) (lf 14430134419) (lf 14430134419)) (lf 2040053)) (node (node (lf 4228112411) (lf 864774696439644184) (lf 4228112411) (lf 4228112411)) (node (lf 12685107381) (lf 900822185156345914) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 747674509863337996) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 125906229436549) (lf 819749695819005996) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530505183301) (lf 1008911876090396736) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727339076) (lf 108863999901766) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473717))) (node (node (node (lf 647185) (lf 3424633) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 8043681235024925491252) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 136347495596108) (lf 6375989323) (lf 6375989323)) (lf 132507192058063)) (node (node (lf 118209782161559) (lf 126450682986507) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 1008906378532192310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 8634085150467459645526) (lf 52232641372183) (lf 52232641372183)) (lf 2023607)) (node (node (lf 12953329817) (lf 9150485864056349065240) (lf 12953329817) (lf 12953329817)) (node (lf 106115691405495) (lf 963872580610719802) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195735) (lf 81370840498196) (lf 123710025195735) (lf 123710025195735)) (lf 3326223)) (node (node (lf 11879637157) (lf 7896107278036934131756) (lf 11879637157) (lf 11879637157)) (node (lf 125357748953220) (lf 8634058116775067467840) (lf 125357748953220) (lf 125357748953220)) (node (lf 61029808136231) (lf 108858631192646) (lf 61029808136231) (lf 61029808136231)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 1515687) (lf 963864884029259820) (lf 1515687) (lf 1515687)) (node (lf 98531217785703672605851654) (lf 8634085138372831739968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135805726941383)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 963869282075770932) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 1053959967663112268) (lf 14027448523) (lf 14027448523)) (lf 131407411994831)) (node (node (lf 117659959230615) (lf 1026938369496236043) (lf 117659959230615) (lf 117659959230615)) (node (lf 11437512784544503578646) (lf 1116992771199696950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631447) (lf 8855464093750886432854) (lf 122609976631447) (lf 122609976631447)) (lf 66528440295513)) (node (node (lf 106113677861009) (lf 1026904284635693080) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575599) (lf 1053944574500307002) (lf 12953575599) (lf 12953575599)) (node (lf 15101321423) (lf 1071957876451164182) (lf 15101321423) (lf 15101321423)) (lf 3162391))) (node (node (node (lf 1597603) (lf 3260753) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 8043744281021662281772) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964805) (lf 1035937872303718472) (lf 48933166964805) (lf 48933166964805)) (lf 66528037642313)) (node (node (lf 11879587985) (lf 1053936877918584843) (lf 11879587985) (lf 11879587985)) (node (lf 16174686383) (lf 8043744285419708792884) (lf 16174686383) (lf 16174686383)) (node (lf 62127843385361) (lf 1117018059967332428) (lf 62127843385361) (lf 62127843385361)) (lf 132507192107185)) (node (node (lf 1269787) (lf 8043555118842196099096) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 8265123229802647207990) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348761) (lf 8855491117547673960538) (lf 53332287348761) (lf 53332287348761)) (lf 17248936127)) (node (node (lf 15235113123) (lf 8486466127796380549144) (lf 15235113123) (lf 15235113123)) (node (lf 141300197630113) (lf 8634103149472806371386) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345490593) (lf 828759099599880230) (lf 141302345490593) (lf 141302345490593)) (lf 3326241))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458380) (lf 8855464070661142249516) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99739700883462732043010058) (lf 8634040106774604464200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1071986469458690250)) (node (node (lf 14161207443) (lf 102259682131979) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 8634112153373526245428) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609906933904) (lf 1035947767908483156) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023669)) (node (node (lf 12684796045) (lf 9150404799263056248856) (lf 12684796045) (lf 12684796045)) (node (lf 1414164371814629402) (lf 8855491097756464660534) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103972048106303450790821912) (lf 8855491124144743727206) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17249018049)) (node (node (lf 15369281699) (lf 8855473066865280729112) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 105558754033728) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1071957877793341482) (lf 15369789635) (lf 15369789635)) (lf 3440941))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 864790089602433076) (lf 3288719399) (lf 3288719399)) (node (lf 5167996941) (lf 8855473093253559795784) (lf 5167996941) (lf 5167996941)) (lf 62129856897103)) (node (node (lf 99516071190661) (lf 123151745384455) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856916) (lf 900819986669961270) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933445) (lf 1080992560946430036) (lf 5704933445) (lf 5704933445)) (lf 8121147479)) (node (node (lf 1318945) (lf 8412580072309605793816) (lf 1318945) (lf 1318945)) (node (lf 1581245) (lf 8855337977568157040698) (lf 1581245) (lf 1581245)) (node (lf 120410617757850) (lf 101164465717260) (lf 120410617757850) (lf 120410617757850)) (lf 3178765)) (node (node (lf 10846928735012479320070) (lf 837764094328520748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 1116998268757901376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 1071978769453793374) (lf 125909316706469) (lf 125909316706469)) (lf 3522871)))) (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 1515697) (lf 1035922479140929580) (lf 1515697) (lf 1515697)) (node (lf 127007083520195) (lf 8634103152771341254720) (lf 127007083520195) (lf 127007083520195)) (lf 1108012517094375590)) (node (node (lf 3288473613) (lf 864774695634010119) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 1035926877187440692) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893198023) (lf 1035947767908483148) (lf 13893198023) (lf 13893198023)) (lf 16040911055)) (node (node (lf 48929945346069) (lf 1026943867054456839) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841239) (lf 1026920777310175286) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568553951430) (lf 8855491115348650704982) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 206716307046488)) (node (node (lf 1008911880453030032) (lf 1116976278525280280) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 864796144299327662) (lf 8265105217603160948794) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14967038159) (lf 828753601236353050) (lf 14967038159) (lf 14967038159)) (lf 3326231))) (node (node (node (lf 4630618117) (lf 3342675) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022243) (lf 9150548925446248644652) (lf 129205167022243) (lf 129205167022243)) (node (lf 57730333745223) (lf 963880277192114248) (lf 57730333745223) (lf 57730333745223)) (lf 61030076604459)) (node (node (lf 1543675923) (lf 98961147199499) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 8855401024664405458996) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461164236816) (lf 1080992560946430028) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1153054011731837136)) (node (node (lf 14698111123) (lf 7084360455804573614104) (lf 14698111123) (lf 14698111123)) (node (lf 12416639129) (lf 8855419040162426601526) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 8634103170363527299168) (lf 53332287332425) (lf 53332287332425)) (lf 16040845503)) (node (node (lf 55528357404707) (lf 8412697165899917639704) (lf 55528357404707) (lf 55528357404707)) (node (lf 9445602264933595480224) (lf 8855491099955487916090) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140752589668512) (lf 891813892429758502) (lf 140752589668512) (lf 140752589668512)) (lf 3260709))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 819754093328646196) (lf 130303739125901) (lf 130303739125901)) (node (lf 129207314800843) (lf 8486484168583169130568) (lf 129207314800843) (lf 129207314800843)) (lf 1071985919098699946)) (node (node (lf 29138736029715) (lf 1053944574500093963) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282405043) (lf 8043618185729653817398) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 1026943867054456916) (lf 6107603027) (lf 6107603027)) (lf 2023651)) (node (node (lf 103364428988556) (lf 8043618169236979400728) (lf 103364428988556) (lf 103364428988556)) (node (lf 105015911211163) (lf 864793388674187322) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087627) (lf 134702523793446) (lf 6376087627) (lf 6376087627)) (lf 3162371)) (node (node (lf 15369347237) (lf 7379508371979579588652) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 1026926274868248640) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 93465468403754) (lf 15504007331) (lf 15504007331)) (lf 3211569))) (node (node (node (lf 9887797121270329483274) (lf 3539313) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4228243499) (lf 8265006135112823734324) (lf 4228243499) (lf 4228243499)) (node (lf 5167947789) (lf 117653516222540) (lf 5167947789) (lf 5167947789)) (lf 110620845065368920025317422)) (node (node (lf 47830433718291) (lf 128649974611979) (lf 47830433718291) (lf 47830433718291)) (node (lf 99517816152213) (lf 8486403093894271664182) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 8412697199984778100822) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575)) (node (node (lf 53330676293649) (lf 9150449835259330035736) (lf 53330676293649) (lf 53330676293649)) (node (lf 1564735) (lf 981886979388571706) (lf 1564735) (lf 1564735)) (node (lf 794709) (lf 936825695286984716) (lf 794709) (lf 794709)) (lf 3293453)) (node (node (lf 15503515811) (lf 864785691555921964) (lf 15503515811) (lf 15503515811)) (node (lf 125907571876035) (lf 8486466149786613104704) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099004218327990436) (lf 891820484265033796) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473723)))) (node (node (node (node (lf 548883) (lf 3457353) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 963864884029325356) (lf 58827831894059) (lf 58827831894059)) (node (lf 127008023044291) (lf 8855491103254022799424) (lf 127008023044291) (lf 127008023044291)) (lf 66527500755045)) (node (node (lf 5436219409) (lf 837764092583575563) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 963869282075836468) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714439) (lf 1026943867054456908) (lf 16040714439) (lf 16040714439)) (lf 62129856913489)) (node (node (lf 1261056275853262868) (lf 1080989262411497483) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9076653869361651925158) (lf 1116992771199762486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 8634085152666482901082) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905708437688)) (node (node (lf 2886000675) (lf 1026904284635758616) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028256) (lf 8412697184591615311930) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018337) (lf 747685504979615776) (lf 53332690018337) (lf 53332690018337)) (lf 3244315))) (node (node (node (lf 1155205) (lf 3178841) (lf 1155205) (lf 1155205)) (node (lf 1053944578930204834) (lf 8855419034664868462636) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57730333810761) (lf 1035937872303784008) (lf 57730333810761) (lf 57730333810761)) (lf 1630361895557480490)) (node (node (lf 5570224147) (lf 1080962874132037643) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 8634058110177997701172) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353737) (lf 1008923970718318676) (lf 132506252353737) (lf 132506252353737)) (lf 1153054011731607728)) (node (node (lf 10805797013) (lf 8264952076524132401176) (lf 10805797013) (lf 10805797013)) (node (lf 12416622745) (lf 8634085132875273601078) (lf 12416622745) (lf 12416622745)) (node (lf 48933972287513) (lf 9150639026026098540640) (lf 48933972287513) (lf 48933972287513)) (lf 140753462083774)) (node (node (lf 55528357404677) (lf 8634085116382599184408) (lf 55528357404677) (lf 55528357404677)) (node (lf 4765294659) (lf 900825484228100160) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 999900283486847014) (lf 6913040483) (lf 6913040483)) (lf 3227943))) (node (node (node (lf 13490135185) (lf 3457383) (lf 13490135185) (lf 13490135185)) (node (lf 130303739076749) (lf 7084387492795500675124) (lf 130303739076749) (lf 130303739076749)) (node (lf 128657491869899) (lf 8634085142770878251080) (lf 128657491869899) (lf 128657491869899)) (lf 16175177957)) (node (node (lf 46732801122309) (lf 105558753935367) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 864791189650931766) (lf 12550856883) (lf 12550856883)) (node (lf 102157552558725185994768402) (lf 1117015860944044116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1859763)) (node (node (lf 4228128799) (lf 8633913979596758794264) (lf 4228128799) (lf 4228128799)) (node (lf 846779546229620890) (lf 8412580091001303466042) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232909840411) (lf 738667310608580620) (lf 52232909840411) (lf 52232909840411)) (lf 3293443)) (node (node (lf 99517413499013) (lf 8486313016404165951532) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530236715075) (lf 1116998268757835840) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876069) (lf 891817192172601406) (lf 1876069) (lf 1876069)) (lf 3375413))) (node (node (node (lf 11610988677) (lf 3252619) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 900818886621462580) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 126450682986572) (lf 6376005711) (lf 6376005711)) (lf 132507192090831)) (node (node (lf 84023517438318590189256710) (lf 123151745449995) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 100061195894838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 9150566962934502342742) (lf 52232775721031) (lf 52232775721031)) (lf 16712130743)) (node (node (lf 87046201075363972919787536) (lf 8265042148516679974936) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356211743) (lf 1053944574500241466) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 747678907909849108) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 127005875298467) (lf 8265006130714777223212) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026930679425286276) (lf 8265123235300205346880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616135) (lf 107759119564868) (lf 61029942616135) (lf 61029942616135)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 1035922479140995116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035945575865450695) (lf 963880277192048712) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 66527500755017)) (node (node (lf 14026940557) (lf 94563637493771) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1035926877187506228) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 1117015860944044108) (lf 53331750395977) (lf 53331750395977)) (lf 1657386792662138960)) (node (node (lf 10805780631) (lf 7379472332187444281368) (lf 10805780631) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 8486466144289054965814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 8634103167064992415834) (lf 66526426882133) (lf 66526426882133)) (lf 2007277)) (node (node (lf 12013838499) (lf 1116976278525345816) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 8486511182484352008250) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510223393) (lf 792723700276658212) (lf 6510223393) (lf 6510223393)) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 8855446056262632734764) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 8043744296414825070664) (lf 14027399367) (lf 14027399367)) (lf 130307900137643)) (node (node (lf 12013707411) (lf 100061195714571) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 8486511179185817124916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069898670280) (lf 1080981565829988436) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 811091)) (node (node (lf 12684845205) (lf 7896026202248525037592) (lf 12684845205) (lf 12684845205)) (node (lf 9150449853405433594008) (lf 8634103147273783115830) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 66526963769369) (lf 9150621013826612281444) (lf 66526963769369) (lf 66526963769369)) (lf 2105569)) (node (node (lf 10773348923200854310916) (lf 8634103130781108699160) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 8412616123096857378880) (lf 13356277955) (lf 13356277955)) (node (lf 7181459523) (lf 828759099868315690) (lf 7181459523) (lf 7181459523)) (lf 3244331))) (node (node (node (lf 106507) (lf 3441003) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 8264979113515059462196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448843) (lf 8634103157169387765832) (lf 5436448843) (lf 5436448843)) (lf 1957999)) (node (node (lf 99516071190675) (lf 5637767175) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 8486367065097252634678) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1117018059967332436) (lf 14698569923) (lf 14698569923)) (lf 2007269)) (node (node (lf 6375596059) (lf 864774696976515096) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 900822185693216826) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 828755799320117260) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 8043600165833586163756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 1026926274868314176) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339044) (lf 108864000032838) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3522869))) (node (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 8412616116499787612212) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 981902372551442508) (lf 7449731147) (lf 7449731147)) (lf 132507192058031)) (node (node (lf 118209782145171) (lf 128649974677515) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 1026920777310109750) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 8855446079352376918102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781975)) (node (node (lf 15100813465) (lf 83568521478168) (lf 15100813465) (lf 15100813465)) (node (lf 106115691405487) (lf 981886979388637242) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 828753600967917590) (lf 123710025195727) (lf 123710025195727)) (lf 3178773)) (node (node (lf 12416508069) (lf 8265042159511796252716) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 8855419045659984740416) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 111057654448202) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 981879282807177260) (lf 12416589989) (lf 12416589989)) (node (lf 98531217821732469624815622) (lf 8855446067257749012544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1108016365720846534)) (node (node (lf 13825851536) (lf 3219847) (lf 13825851536) (lf 13825851536)) (node (lf 16040583343) (lf 981883680853688372) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 1080981565829988428) (lf 14027448519) (lf 14027448519)) (lf 131407411994799)) (node (node (lf 117659959222418) (lf 1026940568519524359) (lf 117659959222418) (lf 117659959222418)) (node (lf 11437512780695877238806) (lf 963870381587464246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 8634112172065223917654) (lf 135804653068487) (lf 135804653068487)) (lf 1693419988264484952)) (node (node (lf 123705863905425) (lf 1035911484024651800) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325111) (lf 1080966172667183162) (lf 12819325111) (lf 12819325111)) (node (lf 122610245099727) (lf 936831191771381782) (lf 122610245099727) (lf 122610245099727)) (lf 3211543))) (node (node (node (lf 106663500726404) (lf 3293521) (lf 106663500726404) (lf 106663500726404)) (node (lf 129205167038635) (lf 8265105209906579554348) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259987013) (lf 1053952271081635912) (lf 57729259987013) (lf 57729259987013)) (lf 13282160193960349040712)) (node (node (lf 14027071633) (lf 1080958476085461003) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607919) (lf 8265105214304626065460) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553310987325458780586000) (lf 1053968763756265548) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507191877809)) (node (node (lf 10404224882845061103626) (lf 8264916047727113371672) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526455) (lf 8412697182392592056374) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 9150639022727563657306) (lf 66526426882121) (lf 66526426882121)) (lf 17248805055)) (node (node (lf 8338730055520019054755) (lf 8634040080386325397528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7121298999747529801888) (lf 8855464078357723643962) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345375905) (lf 8781442903887011250214) (lf 141302345375905) (lf 141302345375905)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 9150611975841031946284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291179273090748661770) (lf 8855401035659521736776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1071986469458690218)) (node (node (lf 14161240211) (lf 102260219002891) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898621072) (lf 1053962166686400596) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2007267)) (node (node (lf 87971266199692) (lf 837753098675372056) (lf 87971266199692) (lf 87971266199692)) (node (lf 1414162721943142426) (lf 9150639002936354357302) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103972048137830297584074776) (lf 9150639029324633423974) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17248952545)) (node (node (lf 125905692565667) (lf 9150620972045170425880) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 963875879145537600) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 882798991359115306) (lf 15369789603) (lf 15369789603)) (lf 3457325))) (node (node (node (lf 9887652990688889487364) (lf 3408241) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 864790090139303988) (lf 4228259887) (lf 4228259887)) (node (lf 5436448837) (lf 9150620998433449492552) (lf 5436448837) (lf 5436448837)) (lf 62129856897071)) (node (node (lf 12147925125) (lf 123151745384459) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 8043681236124437119030) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5704933397) (lf 1117021358502264916) (lf 5704933397) (lf 5704933397)) (lf 8121147447)) (node (node (lf 35736342749209) (lf 8486367048604578218008) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685058221) (lf 9150485882748046737466) (lf 12685058221) (lf 12685058221)) (node (lf 794715) (lf 1071957875780075532) (lf 794715) (lf 794715)) (lf 3195149)) (node (node (lf 10847144907794593103878) (lf 8043618180232095678508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 8043744292016778559552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 130854232637544) (lf 130307497435301) (lf 130307497435301)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 101166882275492) (lf 1053936877918847020) (lf 101166882275492) (lf 101166882275492)) (node (lf 118211393167559) (lf 8855464081656258527296) (lf 118211393167559) (lf 118211393167559)) (lf 1108016365720617126)) (node (node (lf 5435957261) (lf 83567984181255) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 1053941275965358132) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972619) (lf 1053962166686400588) (lf 14966972619) (lf 14966972619)) (lf 16040911023)) (node (node (lf 48930482233367) (lf 1026943867054456843) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 1035927976699134006) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 9150666042126304673878) (lf 999917328870719638) (lf 999917328870719638)) (lf 140754200477940)) (node (node (lf 1335331) (lf 963853888913047576) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 8634040099078023069754) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973774) (lf 765696606027989018) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 837765199746654370) (lf 8265123224305089069100) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933703852101) (lf 981894675970031688) (lf 48933703852101) (lf 48933703852101)) (lf 1630363545429098570)) (node (node (lf 1812111379) (lf 98961684070411) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 9150548929844295155764) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 1117021358502264908) (lf 123709085573321) (lf 123709085573321)) (lf 1153054011731837104)) (node (node (lf 14698373275) (lf 810731500911099928) (lf 14698373275) (lf 14698373275)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 8855464099248444571744) (lf 66526963769429) (lf 66526963769429)) (lf 140753999085790)) (node (node (lf 55528894275619) (lf 8634058094784834912280) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933327044768) (lf 9150639005135377612858) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564843680) (lf 909828290939273254) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3309861))) (node (node (node (lf 1253509) (lf 3539301) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 819754093865517108) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314768067) (lf 8855419050058031251528) (lf 129207314768067) (lf 129207314768067)) (lf 16175177963)) (node (node (lf 46732801122323) (lf 1080966172666970123) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 8264979114614571089974) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1035951066443415636) (lf 6107619411) (lf 6107619411)) (lf 2023635)) (node (node (lf 103364831641740) (lf 8264979098121896673304) (lf 103364831641740) (lf 103364831641740)) (node (lf 855787295844221098) (lf 7896071256936496496698) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6107586635) (lf 16443179096) (lf 6107586635) (lf 6107586635)) (lf 3195139)) (node (node (lf 12148056197) (lf 810742496027377708) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 1035933474257207360) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 101166881636400) (lf 15772442819) (lf 15772442819)) (lf 3244337))) (node (node (node (lf 9887797121270128132100) (lf 3359091) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449468971) (lf 8412580087702768582708) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 119852807913548) (lf 1695823) (lf 1695823)) (lf 13503521126143398363182)) (node (node (lf 47830836387863) (lf 136347495530507) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447589) (lf 8633977046484216512566) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704818709) (lf 8486484176279750525014) (lf 5704818709) (lf 5704818709)) (lf 2040055)) (node (node (lf 10625612834976808763408) (lf 900803493458673688) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356244535) (lf 1008908577555447866) (lf 35738356244535) (lf 35738356244535)) (node (lf 794701) (lf 76972793987084) (lf 794701) (lf 794701)) (lf 3326221)) (node (node (lf 12282355879) (lf 864785692092792876) (lf 12282355879) (lf 12282355879)) (node (lf 125907571875973) (lf 8634040102376557953088) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 891820485338775620) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 981879282807242796) (lf 58827831861283) (lf 58827831861283)) (node (lf 127008023109831) (lf 9150639008433912496192) (lf 127008023109831) (lf 127008023109831)) (lf 57731273498697)) (node (node (lf 1187981) (lf 900814488306286603) (lf 1187981) (lf 1187981)) (node (lf 11215908654132681342992) (lf 981883680853753908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 1035951066443415628) (lf 16040845519) (lf 16040845519)) (lf 62129856913457)) (node (node (lf 1261056276323049494) (lf 1080992560946429963) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 9076653869361651925142) (lf 8043744286519220420662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 8855446081551400173658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140754200461496)) (node (node (lf 3422904355) (lf 1035911484024717336) (lf 3422904355) (lf 3422904355)) (node (lf 1441187619047604256) (lf 8855419042361449857082) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 828753601907441700) (lf 53332689952801) (lf 53332689952801)) (lf 3277083))) (node (node (node (lf 1220741) (lf 3227993) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422562) (lf 9150566939844758159404) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99135754527527676485877828) (lf 1053952271081701448) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13355938164155175485482)) (node (node (lf 5570256915) (lf 837769590141796363) (lf 5570256915) (lf 5570256915)) (node (lf 16174817457) (lf 8855419039062914973748) (lf 16174817457) (lf 16174817457)) (node (lf 123709085524113) (lf 1026938369496236116) (lf 123709085524113) (lf 123709085524113)) (lf 1153054011597390000)) (node (node (lf 10805797005) (lf 8855247886883911794712) (lf 10805797005) (lf 10805797005)) (node (lf 16711622837) (lf 8855446061760190873654) (lf 16711622837) (lf 16711622837)) (node (lf 66526426865689) (lf 9150666047623862812768) (lf 66526426865689) (lf 66526426865689)) (lf 135255903944894)) (node (node (lf 55528894275589) (lf 8855446045267516456984) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 7896107289032050409536) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 101166210678822) (lf 7181475939) (lf 7181475939)) (lf 3309863))) (node (node (node (lf 1646737) (lf 3178857) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 7379535397975390371892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128657491845314) (lf 8855446071655795523656) (lf 128657491845314) (lf 128657491845314)) (lf 16175177901)) (node (node (lf 10182981044251920580612) (lf 105558753935371) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388643) (lf 7896071254737473241142) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 1035953265466703956) (lf 14698602707) (lf 14698602707)) (lf 1728691)) (node (node (lf 6375612447) (lf 8855274908481676066840) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 8633941019886220738618) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765570287405265141786) (lf 828753600296828940) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3318163)) (node (node (lf 125906229502117) (lf 8855247897879028072492) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042021443) (lf 963875879145603136) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139264549) (lf 104465953521726) (lf 57731139264549) (lf 57731139264549)) (lf 3391797))) (node (node (node (lf 94567664820356) (lf 3375481) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879702699) (lf 900818887158333492) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 128649974677580) (lf 7449747535) (lf 7449747535)) (lf 132507192090799)) (node (node (lf 84023517546404981246148614) (lf 125351037140999) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 963870381587398710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 8412724221582542372950) (lf 52232775720983) (lf 52232775720983)) (lf 2023655)) (node (node (lf 10625756967207516176400) (lf 8486403077401597247512) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 34638576148511) (lf 1080966172667117626) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909938767) (lf 891813891221798932) (lf 52232909938767) (lf 52232909938767)) (lf 3260687)) (node (node (lf 127005875364007) (lf 900814488574951468) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 8412697187890150195264) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616103) (lf 936857580050448454) (lf 61029942616103) (lf 61029942616103)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 1053936877918912556) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035945575865442498) (lf 981894675969966152) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 66528037642341)) (node (node (lf 1319057) (lf 981879282806915083) (lf 1319057) (lf 1319057)) (node (lf 106114751783085) (lf 1053941275965423668) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418185) (lf 1035953265466703948) (lf 62127843418185) (lf 62127843418185)) (lf 1657386792662138928)) (node (node (lf 10805780629) (lf 774702703892070424) (lf 10805780629) (lf 10805780629)) (node (lf 106115288719541) (lf 8634040096878999814198) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 8855464095949909688410) (lf 48934106603545) (lf 48934106603545)) (lf 2007229)) (node (node (lf 15235063971) (lf 8043744270026546003992) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 8634085135074296856634) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332287299617) (lf 101166076461092) (lf 53332287299617) (lf 53332287299617)) (lf 3211553))) (node (node (node (lf 11074117765) (lf 3277149) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 8265105225299742343240) (lf 14027399365) (lf 14027399365)) (lf 131407411962059)) (node (node (lf 14161191059) (lf 981884780365135883) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 8855446060660679245876) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1117010363385823316) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 811059)) (node (node (lf 10805747853) (lf 8264961083723387158552) (lf 10805747853) (lf 10805747853)) (node (lf 1531963) (lf 8855464076158700388406) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 8855491123045232099428) (lf 66526426767385) (lf 66526426767385)) (lf 2105537)) (node (node (lf 10773348927598900822020) (lf 8855464059666025971736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713411) (lf 8486403099391829803072) (lf 13624713411) (lf 13624713411)) (node (lf 7181459491) (lf 792726998811541546) (lf 7181459491) (lf 7181459491)) (lf 3260715))) (node (node (node (lf 221195) (lf 3457387) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 8486340042399976734772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 8855464086054305038408) (lf 44535388921869) (lf 44535388921869)) (lf 62129856929895)) (node (node (lf 12147925139) (lf 5637767179) (lf 12147925139) (lf 12147925139)) (node (lf 6863008549520194945170) (lf 8633941017687197483062) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 1053968763756265556) (lf 14698569875) (lf 14698569875)) (lf 2007221)) (node (node (lf 4228112407) (lf 7896071238244798824472) (lf 4228112407) (lf 4228112407)) (node (lf 1548475) (lf 8043681238323460374586) (lf 1548475) (lf 1548475)) (node (lf 122060489244874) (lf 765688908372852748) (lf 122060489244874) (lf 122060489244874)) (lf 3514795)) (node (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 55530236715013) (lf 1035933474257272896) (lf 55530236715013) (lf 55530236715013)) (node (lf 1603336999258325028) (lf 1071965575314260038) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359031))) (node (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8486403092794760036404) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 1008923970718318668) (lf 6375989319) (lf 6375989319)) (lf 16175194319)) (node (node (lf 100065759912082) (lf 131948912214023) (lf 100065759912082) (lf 100065759912082)) (node (lf 30239992635415) (lf 1035927976699068470) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943)) (node (node (lf 12953329809) (lf 963853888912982040) (lf 12953329809) (lf 12953329809)) (node (lf 12953575611) (lf 1008908577555513402) (lf 12953575611) (lf 12953575611)) (node (lf 15101321435) (lf 891813891356016662) (lf 15101321435) (lf 15101321435)) (lf 3195157)) (node (node (lf 1368229) (lf 8486403088396713525292) (lf 1368229) (lf 1368229)) (node (lf 56630687899719) (lf 9150566950839874437184) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 114356189331536) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 1450149) (lf 1008900880974053420) (lf 1450149) (lf 1450149)) (node (lf 98531217821735768226848774) (lf 9150593972437638709312) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1108016365720846502)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1008905279020564532) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 1008926169741606988) (lf 14966989007) (lf 14966989007)) (lf 16040943823)) (node (node (lf 1253401) (lf 1026940568519524363) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 981884780365381686) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 8855473100950141190230) (lf 122609976533143) (lf 122609976533143)) (lf 206716307161192)) (node (node (lf 123708011454617) (lf 1053925882802569240) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325103) (lf 1116994970223018042) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 936831192845123606) (lf 14967070935) (lf 14967070935)) (lf 3227927))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649251) (lf 8634040091381441675308) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933703852103) (lf 1080973869248512072) (lf 48933703852103) (lf 48933703852103)) (lf 13282196226605860028488)) (node (node (lf 14027202705) (lf 837768490630152203) (lf 14027202705) (lf 14027202705)) (node (lf 12953460909) (lf 8412679166894570913844) (lf 12953460909) (lf 12953460909)) (node (lf 101553901283135817486237712) (lf 1080990361923141708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507057660081)) (node (node (lf 10404368998033136959498) (lf 8412490000317058220056) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288719513) (lf 8486484158687564480566) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106505241) (lf 9150666044325327929434) (lf 48934106505241) (lf 48934106505241)) (lf 16577847487)) (node (node (lf 1351717) (lf 8855401009271242670104) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 9150611983537613340730) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668560) (lf 855785095410728998) (lf 140752589668560) (lf 140752589668560)) (lf 3195173))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 8855473077860397006892) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416439491) (lf 9150548940839411433544) (lf 120410416439491) (lf 120410416439491)) (lf 1071986469458493610)) (node (node (lf 7748434236364146507923) (lf 981886979388424203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 837769591349788726) (lf 3691405347) (lf 3691405347)) (node (lf 1728595) (lf 1080983764853276756) (lf 1728595) (lf 1728595)) (lf 2007251)) (node (node (lf 103364831690900) (lf 837753099212242968) (lf 103364831690900) (lf 103364831690900)) (node (lf 11584834533905444192282) (lf 9150666024534118629430) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103972048137830297449857048) (lf 9150666050922397696102) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 17248952513)) (node (node (lf 12148121765) (lf 8855491081263790243864) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 981890277923455040) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 882798992432857130) (lf 15772475619) (lf 15772475619)) (lf 3522861))) (node (node (node (lf 9887797105876965343236) (lf 3457393) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 7896071253637961613364) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 8855491107652069310536) (lf 44535388872717) (lf 44535388872717)) (lf 61030076833871)) (node (node (lf 810731505810817156) (lf 125351037075467) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347742228) (lf 8265042165009354391606) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973385285) (lf 1117024657037197396) (lf 5973385285) (lf 5973385285)) (lf 7986798679)) (node (node (lf 35736342700049) (lf 8633941001194523066392) (lf 35736342700049) (lf 35736342700049)) (node (lf 1548469) (lf 102260219150394) (lf 1548469) (lf 1548469)) (node (lf 745557) (lf 7453376395475658784780) (lf 745557) (lf 745557)) (lf 3244301)) (node (node (lf 10847144912192639614982) (lf 8264979109117012951084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 8265105220901695832128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820260036) (lf 104460584681534) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1080958476085723180) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 8634112159970596012096) (lf 127007486189767) (lf 127007486189767)) (lf 9076870067985174806694)) (node (node (lf 3288604689) (lf 810742494416699403) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 1080962874132234292) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 1080983764853276748) (lf 16040714443) (lf 16040714443)) (lf 8855513644349823500462)) (node (node (lf 48930482233365) (lf 1053965465221333003) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802505322647) (lf 1053942375477051446) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951382) (lf 8412724223781565628506) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153058410315284664)) (node (node (lf 2617548835) (lf 981868287690965016) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 8855401027962940342330) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 84669375381530) (lf 1843297) (lf 1843297)) (lf 3162395))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981860438178) (lf 8412697176895033917484) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729796874309) (lf 1008916274136907848) (lf 57729796874309) (lf 57729796874309)) (lf 1630363545429098538)) (node (node (lf 5570207763) (lf 981883680853491723) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607917) (lf 8265123228703135580212) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595529) (lf 1117024657037197388) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919390896)) (node (node (lf 120409073868947) (lf 810731501447970840) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 8412724203990356328502) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332377) (lf 8855473106447699329120) (lf 53332287332377) (lf 53332287332377)) (lf 140753999085758)) (node (node (lf 29140078338053) (lf 8412724187497681911832) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602263833815416992) (lf 9150666026733141884986) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140752589553824) (lf 936849888703545382) (lf 140752589553824) (lf 140752589553824)) (lf 3162407))) (node (node (node (lf 1646725) (lf 3359079) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 8043600170231632674868) (lf 130304007577741) (lf 130304007577741)) (node (lf 119860593516738) (lf 9150566955237920948296) (lf 119860593516738) (lf 119860593516738)) (lf 15906726117)) (node (node (lf 29138736029701) (lf 900825483422728199) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170915) (lf 7379562420672666271798) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 1053965465221333076) (lf 5839151171) (lf 5839151171)) (lf 2023603)) (node (node (lf 2214846491) (lf 8412553050711841521688) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221082) (lf 8043645209526441345082) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6107586587) (lf 16443179112) (lf 6107586587) (lf 6107586587)) (lf 3227907)) (node (node (lf 15369412773) (lf 810742496564248620) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 1053947873035124800) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 1071957878195994672) (lf 15772442787) (lf 15772442787)) (lf 3260721))) (node (node (node (lf 95117487743109) (lf 3391859) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243495) (lf 8486367063997741006900) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 123151745450060) (lf 5436465227) (lf 5436465227)) (lf 132507192090855)) (node (node (lf 47832447000599) (lf 119852807913483) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 8855337975369133785142) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544182333624451366932) (lf 8634058128869695373398) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16712130791)) (node (node (lf 10625756950164884619280) (lf 900803493995544600) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 35738356244527) (lf 1026922976333365306) (lf 35738356244527) (lf 35738356244527)) (node (lf 696397) (lf 675621313871790100) (lf 696397) (lf 696397)) (lf 3162383)) (node (node (lf 15503581351) (lf 7896071249239915102252) (lf 15503581351) (lf 15503581351)) (node (lf 125357748953282) (lf 8855401031261475225664) (lf 125357748953282) (lf 125357748953282)) (node (lf 1099008066820014244) (lf 936856480538820676) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1008900880974118956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 963883583378350274) (lf 9150666030031676768320) (lf 963883583378350274) (lf 963883583378350274)) (lf 66528037642343)) (node (node (lf 10805715085) (lf 94563100622855) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678124) (lf 1008905279020630068) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 1053965465221333068) (lf 1712209) (lf 1712209)) (lf 62129856716849)) (node (node (lf 88520954929301) (lf 6862963498122637312024) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076626847213796245654) (lf 8265105215404137693238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 9150593986731289870426) (lf 53332287348821) (lf 53332287348821)) (lf 2105581)) (node (node (lf 11208532131) (lf 1053925882802634776) (lf 11208532131) (lf 11208532131)) (node (lf 175926222913568) (lf 9150566947541339553850) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510288977) (lf 828755800930730020) (lf 6510288977) (lf 6510288977)) (lf 3293467))) (node (node (node (lf 1351813) (lf 3277145) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 8412724198492798189612) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1080973869248577608) (lf 114912455614661) (lf 114912455614661)) (lf 131407546245291)) (node (node (lf 10134659219) (lf 100060658843659) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 9150566944242804670516) (lf 16174686353) (lf 16174686353)) (node (lf 132505178546321) (lf 1035945568885194836) (lf 132505178546321) (lf 132505178546321)) (lf 974947)) (node (node (lf 12684894363) (lf 819738700165857304) (lf 12684894363) (lf 12684894363)) (node (lf 12953526425) (lf 9150593966940080570422) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769417) (lf 8634112179761805312100) (lf 66526963769417) (lf 66526963769417)) (lf 2105593)) (node (node (lf 10773132750418740527108) (lf 9150593950447406153752) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570601027) (lf 8043681241621995257920) (lf 5570601027) (lf 5570601027)) (node (lf 6778806339) (lf 1071957877524906022) (lf 6778806339) (lf 6778806339)) (lf 3162411))) (node (node (node (lf 1646745) (lf 3228009) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 837768491838160948) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053962173398212802) (lf 9150593976835685220424) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15906676909)) (node (node (lf 83418980840614172431630340) (lf 109956800512007) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 8043645207327418089526) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1053967664244621396) (lf 14430134467) (lf 14430134467)) (lf 1108019663920054450)) (node (node (lf 2080595991) (lf 7379562404179991855128) (lf 2080595991) (lf 2080595991)) (node (lf 12953559227) (lf 9150449853951027707962) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 7453232280287582666764) (lf 122610245066955) (lf 122610245066955)) (lf 3326211)) (node (node (lf 125905692565637) (lf 819749695282135084) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 981890277923520576) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 107764488273988) (lf 57731139018789) (lf 57731139018789)) (lf 3424565))) (node (node (node (lf 385041) (lf 3408249) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 7896107282434980642868) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 131948912214092) (lf 5302214727) (lf 5302214727)) (lf 16175194343)) (node (node (lf 100615582834835) (lf 125351037141003) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 981884780365316150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 8486511197877514797142) (lf 48934106488855) (lf 48934106488855)) (lf 2023639)) (node (node (lf 10805780625) (lf 8855337958876459368472) (lf 10805780625) (lf 10805780625)) (node (lf 11732412989545260630046) (lf 1116994970222952506) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 855765298966937620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293455)) (node (node (lf 1035927981531652258) (lf 900814489111822380) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125357547602052) (lf 8486484164185122619456) (lf 125357547602052) (lf 125357547602052)) (node (lf 57731273252903) (lf 936857581124190278) (lf 57731273252903) (lf 57731273252903)) (lf 3473729)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 1080958476085788716) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 1008916274136842312) (lf 1646665) (lf 1646665)) (lf 62129454227529)) (node (node (lf 1450129) (lf 1008900880973791243) (lf 1450129) (lf 1450129)) (node (lf 132503030849709) (lf 1080962874132299828) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 1053967664244621388) (lf 62128917192781) (lf 62128917192781)) (lf 1657386792259289136)) (node (node (lf 12416458905) (lf 774702704428941336) (lf 12416458905) (lf 12416458905)) (node (lf 12416639157) (lf 8855401025763917086774) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 9150612001129799385178) (lf 53332287348809) (lf 53332287348809)) (lf 1941693)) (node (node (lf 11476983971) (lf 8265105198911463276568) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744801) (lf 8855446063959214129210) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490641) (lf 90166933520420) (lf 141302345490641) (lf 141302345490641)) (lf 3244321))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 8486529189186280128556) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362699792580) (lf 8412679177889687191624) (lf 114362699792580) (lf 114362699792580)) (lf 131407411962027)) (node (node (lf 10403111059) (lf 1026920777309929483) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360086160) (lf 1008926169741606996) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 679987)) (node (node (lf 12684894357) (lf 8633895965198249279512) (lf 12684894357) (lf 12684894357)) (node (lf 34638576050203) (lf 8634112154473037873206) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048137830297584173128) (lf 9150639028225121796196) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 17249018097)) (node (node (lf 11611185315) (lf 9150611964845915668504) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 8855337980866691924032) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 101166478983210) (lf 15504023779) (lf 15504023779)) (lf 3309867))) (node (node (node (lf 352267) (lf 3539307) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 8855274923874838855732) (lf 1433647) (lf 1433647)) (node (lf 5167996997) (lf 9150611991234194735176) (lf 5167996997) (lf 5167996997)) (lf 62129856929871)) (node (node (lf 10268876933) (lf 119852807847943) (lf 10268876933) (lf 10268876933)) (node (lf 1482805) (lf 8855301946572114755638) (lf 1482805) (lf 1482805)) (node (lf 981902380672499858) (lf 1080990361923141716) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023543)) (node (node (lf 6375596055) (lf 8043645190834743672856) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 8265042167208377647162) (lf 12953559221) (lf 12953559221)) (node (lf 122060489244826) (lf 765688909446594572) (lf 122060489244826) (lf 122060489244826)) (lf 3547567)) (node (node (lf 56628540137507) (lf 8633895976193365557292) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042086981) (lf 1053947873035190336) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 114361558040656) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3408183))) (node (node (node (lf 1433745) (lf 3506553) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8855337974269622157364) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 1026938369496236108) (lf 7449731143) (lf 7449731143)) (lf 16175194287)) (node (node (lf 117657945956498) (lf 131948912214027) (lf 117657945956498) (lf 117657945956498)) (node (lf 34638307581975) (lf 1053942375476985910) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 8486529212276024311894) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577650871)) (node (node (lf 15100813457) (lf 981868287690899480) (lf 15100813457) (lf 15100813457)) (node (lf 106115691372719) (lf 1026922976333430842) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162959) (lf 101165136805910) (lf 123710025162959) (lf 123710025162959)) (lf 3227925)) (node (node (lf 12416589991) (lf 8855337969871575646252) (lf 12416589991) (lf 12416589991)) (node (lf 56630687948871) (lf 8412724209487914467392) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214755541699262988326) (lf 130849266532440) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p31566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3a41ac87310ad205643988348f5321cc3d4477f90e61dfa3b7c8830edd1d2e441874a8ff7220c40a47f98ff61fe23edc7fb0fb51f1e3fd87c6908b21a442e484390d2214a409c869102520f6434884a8d83222436047ef9112213a269c7ef09a520e63f78838904f1fbc41348058fde201241bc84510c51eb642287ac8ae321842b8475790c21d5a415c861108520a643088368f4321843d0474d910a1d323ffc8850ffd1e9e44287a68d8321b43604571907a15c2269c82b09a51d5e41484d2802f1d5c00b47538ea6005a3a8c751002d1d3e3a780168e9b1d3400b474b8e96005a78dc14f1e351c5636c87149c671b647194e358db238d22f4c6db0bd10bd636e82f485ef1b7417b45e78db6179a2f7c6db0bdd17ae36d85ea8bdb1b6c2f642f38dba0bca17cc6dd05f10bc636e82f08e271b6438947118db21c42791c6ef0e1938f636e8e3c9c730f0c71c4f218e761c8278fc2851dc13c7608b8eaa9e37017405681249e3317340124eb7848a1f643e2c8690f893a7e08d80fc905f0994047838f05291ee675b87b88fdb19c43dec7390e651e563de87948f67029425f43ad84de056419f8e9f06ef0ddc3d988730fd90e961d6871907491e3e441878e8f6b005c41787b49c4703dc06347758072388a0f2c04903c901f63ba807c9e2f08dc78ac033012a01d2789c0a71e23121c0424f0f80420fda786c2a101093c2e15180848f0321843c04f098d2e129a783c38f02d93c1625986b49e07026c0a64f0190d61fec3fc83969dff0cac18948518bf6219c4284817910a205a77ec27501093bee051808485630ac404247d180fa1f4407947798ef201f2716c5951c591dbe3b7807c9d470ad41d5486f9d460792433c88710de1b020b9c07d10ce05ca77cc7870f253abe00b807d1d5e1d323dfc8450f7d2006439880090231fbc4084ec79d8e01f23b8c77100f93ac619f807d1d620492716c07d095238b43b74ef784f21aaa77ac7f5072d085e19f82169de7017c10b47e7910e1f9a3dec8610f793bc641387ef0ed93bbe3df88450ed51fd643c87f49ddb1efc00b882f908a1d4a3aec75d105d20ee443883a90f321ec43c47778eee01f2416c88710591f9616082e28ec30e443b087e483f307e41894eeb9d160b82774c18107553b9e16082e09dcb14d45874ee38c26385a770c48901093b7e18480fc9db70b0476d47b791061eda76ec8730f653b6e1708e8106853b6644487e49daf0b8476ace8b0e0d390e01a8e429da73a343834765910a1d923e4c7c905313a9e3608ea7108d3af602f804903263af410c87b11da322143dc4ecf83020eba766c03d1d97026c03a4ec980923af2763c76f11061d8a762c033006a052a761c48308a51dce3b9807c9d8301f42018773101721cc4054ebf8f6a21144074ebd8326079275dc065052a3ae63b28eb7910a1f2a75ac48301091e1e43987868fa31e1c43987728eab1d543e8478391061e0a759c8610f291e464428790900f220c4034eb18f223abe44287709d5b1e6c0b7486790ce1e6a755c0b701f93aa63ce877d910a1df2753c88910d93a960c085ac90b3221c42c4ea38f6a01f43aa87769d4309f41184e9f8326078a74ec0bf02613a6e14a87c980fa1f24433c8830edd1d6e3ad88669d3315cc2d64e97839e394a3f1c7390cee1cba3afc75f0fc53a0674087e48ebb1d7443f4e9581f20c5a749c6e10c361c1273ace750fc93a461608e8f8e123a361718e8b90ee1f5644387d49d131b74744475990f21d643fa839089f71b9c1fe84fa9d130b2c17947f181920b8a194c6f30db21d0c19487108e1f1b6439f870e8e1b1b6439f870c833b067401247618ec21fc2743c16907253a161c983031d071fc43eec8890fb93a0644487d29cff0afc1714e7d81de0c0a73dca370ad62862438c8710d8139e6376872e9cef160c735478d8eba1e3273ac88910e939ce25c85ae9ce31b643864e6f830216ba418c889106139b61a7835105b208ba3ebc87b0fad39ae15c82a5010939a600f80210ba1399e0d1827f045d39963628e1c9cc709f41164e618526059c1cb4e5f84f608ba262c3e3002e1ff4441874a897712ec04084c49cbb006401083f09cb70d3c1a98e598332395e13e822e9cab0d841ab89e08a270f0c2894e538dba0cbc1af82f09c9f393c728ce510c2218746544e51995e184c6534e4f9946328430b8c9c9c9b2dbc5bb861d16e91c563a087148f5f0014000826303ca0a643d788830f91392e1ad83529c931cf4723c3610e4138ee2c68e3b0a21391620c86fb082d390e04e811d00b139060038003000211c421384f7080203cc71fc80d0f1321843c44e3d86b20b341784e3b8dee16320cec19b033a1b5a71cc48b082d38de24a80849c6b1d0c38a4e338dde1c4a41fc883107d38c636c86ed0e2138be25288071c5b220c40e45138916113a286c5130d9a1432715c5a50e41167e2cf87209c531b740e785ee9c4f0ef47104e25890a10dc1dd84189c47028421e80589c43120c2274e1f890a10ec20b4e1d86c61c8270dc27f046138660cf822c9c2f1c1c2ed8e1590ee212644388489c2702f406281469c2312b425a80849c1f1b8c29487089c1b3834668851b19f53836290852d1975382e37287089c130a3c34f4e07858a0db41a04e05833e09ec0fb4e03851e0902700c49d0942326a21ac3fd0869) (ReplayFast.packedGroup 6 0xc8480c50778df20e0483b50a787b218842ec42e58c3a429c41e85db0d6e1af43838e8b05c9429e3ec887d05ca1ae43834ee98e3e1c5c7744f738e3e05247b98146a14b16fc2f350a38dfe142a850c65d0b7218b284fc3eb07da009284ec0191e1d426e6d08dad0c5636da84cc6ef0e85425e37a8710a12b16d42ed90939ffe2132848c1c704a9423e0e382f88fc71bd43f1508d86d61cba845c35f05e1356e11f8d5a830f061c1d750898ca61c82843c1b11dcd42163268646a10714d40688e8ea10320f43ec507f8cda20dc3bb507d8fae3b9a83dc8770faa3b9a83cc5b50bb539f63758e7ca0ef1cf4398507584220d1431787eb908a1faa3afc3030ebe1c1a839c6e506061c243afc75f11013f9636e8fe4a0e305e41d446f18de21c42837c5810b551d0e3a18710a0db1bc4389506b8342068c36b506980be09843bb506786d23b2a832c0a70981115e8038456a0c702641248074a0c3124c20d424784ea091c82fc19904590e7613b839d0715417601b8058a09f062c827886e98c7188430e8c6298bb185c30d861318b9349e2b38d269bff186c6ff8db90bf237e282dc5b51c2d41662b38d1ea0af18742ef90559c2a1c1a829c73b0b4d41462048024a09f062c14287230e563b842d3504d89aa3f6a825c5b50bb9412666290478ad231d2822c56717f1410e2b38d24a08315bc648503f9f5e18ba81ec69d20771d6c43e50399f8a382a81bcb0f206b159c59450338b6616e459d5031889e192a817c4930e5940b62a984429ddf08ec0328eef1de539c639b8e70a0571d940334f2f805e3cba814c27d01091f4602387d0a04f011401250258e761cb2811c6f120431d04738501f8b923ae637e86d68f73098414a87b91de5100e23f85f308050a6675c8298a03b02fc082501b8922106a801c48b20054066165836705e5405e1a5827d071540561a58e62849f093c04c8074a0270ebc7af85aea02316cc2ed500f867238d2806c0e105e5402e0e382f0a0131d0c390500789aa157a802c64d0e41400e1e1841887f3194c35a43ef87de00741fc5001877a0fc27ffc7db05c13ff636985ec9ff7016c02f82429ff3075417b4ff786620be27fac12d02953fce29b87089fe31bfc28a4fef8e8e0ad43564fed86be073c17c4feb8e8a1c827f4c745096616ba7f3c6d10bd2179c02283bf07e13f961af87209fc708947254fe18b82190a7efc18107513f7637f80f90a1d3f6e096855e9fb31c7c38c86aa9faf1d1c15a83ae9fab21dc3844fd38e8e1c827e8c5c50b860092318c6cd0ab90ac6030805f0c610a7e14f82b09f9f0d6c3904fcd9f8616b27e5c67f0cfa3f260428fc3097216b27e3c67f01093f163fa83929f8705fc04248f982c616b2121c28f048523a6474856f11f13f060e782f09f7f0dac1c94fbd8d8a190a7ddc2250c893ee6112834c9f6f0b041a24fb584fe3ece0cc822e9f63018402f8fa69f5f21e442d4fad854e0e9a7d5c729069d3ea624384b901093e9e2da86329f4b123c347447b80c211ec3b74fa3812e02127d0c76510113e7e0528f109f3b171c3214f9b84f21a947ccc4890d1d3e5e2c28f9589aa15727c9c0651eaa05ba7c8c4d50af215727a5c3bb0a0e3d2a7a7c64f1e9d3e3e01f80749f1b0e740c54f198b9e3c627c5c021017602f420e86038c02180c36b4f898df21cb27c3c5810b4d0f1e1e383c50dad3ac602f826b1d613e161b382f09f071eb43a943a390e60fc21d0c3a307421c827c0c48508313dfe12780749efb19f43964f7b8d961c427bcc2cb05e13dde248841c9eeb11cc3b74f73807601d27b8c5a103153dbe37b873b0b021cc27b6ce8307213dae343872c9ed317042f34f678c9a19c432346a98d521a9c3904f658e7a1cba7b0c33f04d61e3c3db8f610022086a7b1c099007a093403a4f61867e05640924f5f84ee3c4a436c191043221b40dd4f5d8b3a12927adc3b308013d6633980849eaf17c420c4f558eca1e72187c30f06161b5a7a9c2851c6d3d46248850708353d3e2e086489e9b1dfc3b34f4b8922105a7a4c2c106813d1e7738e8106813d1623380669acf359c2fb8d688ed708ec3b54f43890a105a7a0c2e10faa1fcc1c84f3f8b3a05ba79ec0f30f121d4279dc4850979094612982510e413ce61dd83f087e7008c1f94f378f4205ba79ac59d1d5b1dbc7564f338bae06ea798c0dd03820092797c4eb01a93cb639287209df303cc77c81269d7b3af41c54f2b81aa3ca63c087509e4f15240934f258d821f4a75fc38b0dee3af6142872c9d771bdc39648898ca2095a443c5b31c2d0966013806484ab096438f8254910b025c03a4883803e030417981da90f70a1404243f587760fd23b5c2190f7e1dac032487387820efc36b48718e6e38c2437c73b0dee1604396486d8f521eea42ec08b005208fc42e4869863203fa431c04101cd0c6637f831286230c44367831890c33afc201485d80b63aea42bc04910dd214e01a80e6875b01241d6421780be085a427c2691d79049602e812483c701240f1406980b601a2036c05b00d9086602f8218824f0174093440580961012201c04b0805019602d8064888b0184222440180961002203c04b080d079e02481e681e7011c07940f5808e03d2221c0610885019e02d806680d7016c035421b80be086a425c87b10e11f8643d87e08f83221c3e0474f90e6)) (q (ReplayFast.packedGroup 6 0x484615f82e0a30b0d748c250d98792436267ac51b0a5a33d2907c4b30d5548363d481b6a41711ac12246c78abe1b1c3905209891e0212903c6cd0abd481625985a6a4070a1c12b50b38c2642ca900c4830b4d47fe0f8860a8ba30f2c2e84e8b9d161c128fec36b072147ee241848f0d6104be26e812f0abd47e63098706a3ef0e1437c8730a3eb1bec30251f38786122c22851a586b604b42af91830d8e13741e48221234a3f3c228874501020094039814b0292037c0c551f18396095a8bcd1790e6147be15f8eeaa3db0f2406280249e3b3c7428651eb8dee1b5a306c60d0e1147a635e8632a3cf0c9418851e5826616aa8f1c36d2071478639b919ca3bf048c7db51dd8042007407351db803e04c23a0c6d90e821c828ecc4d700493bd677a8708a3af1d142d351d581f214328e9c2ab04b947460f88608a39f1cec85a51cd853e1ac28e5c4970d35472639e872ca26f16e43709136a38f0f2c1de85e6a38b068c0cc85e8a2cf1b848b390a098a714b42988c52a387185c85951c18a5a14c462a51bf8da21b2c28551bd9dd61c2a8ddc85910ca1a6a8dcc5210a6e30aa3fac7f5072d18363068876a36f009416d91b589b21b5a8d9cf7d0e7246ba8d8c4d901f63fc28d7c6c30e4146b62089156a357187470b51a9855a0972804c6d920113a067db8e811dcd469e1fe85faa34b0d847e9510fa21e382a8a1c2af228534a630d8d28a347072c2f751a1839617a28cfc27f0d5d067e0cf827b046946763768730a33714ac2968517188d4666290898ca32f14b428b8aaca1eb184487a400584ca001286bc53b21ad3e4e0448f929e630734798476b81161daa758c1591d61220e05b888288af123c22b50bd8c2642f2897c08f225d437e1da90de9fbb13547ee4f8b89263e2a8b4c6d322d1454637191509f1b028c7c65125815a4492890c0292241318e3098c629e8b02347a2519584ee3bea837c73b20dd3c163a28f04a01b0d9c8065127804e449a87ec74721f93fb61978fec9eff026c7bf516d8e7a45b28b5c2cd22d53f863278fe08de31d04378432181c20c8285bc739216d399e31f8e669cf31cdc73c4e1984f63862472c8e50ade23ca8c6d17f231a01d28c9d18111914646229845100460f247ed8232a31f082c357518d80360074117808308a1462e38b872d0e661b341a5855ea31304b42b051878e3e461609691838abe1b541a9518180ba017c7db517f80fe0204117802308a145f624a917b84fe02128bcc6cf069945de0d88244a2eb45d4450864f114545d632b8651122145ce1698312a2e3125c2d74f1da1463c728b7c37d0e5d45b61c08216a2d70d641a64f658dee3d928b4c34f06aa0d6c73351679f5e1c228b2c6d30c15458e2e0864f0bd1458634f915fa0761c2a827c39b209d45761668359069d456e1d98404a2b3123c13f86410d1d455e37b84d50b0e142a8aac587200d454e39d8730a2a3146c26484fe9a77187c30c86231a7525d64bc861712e9453e37f8507062d3196308861f0c3a319262ecc5f18ba3162092c0c50249453604a8f52a297063c13781e2a2931b5c43991478b9600928a2c3bb1e85450e3a386b088af190422b514182f63f0c2bf80fe9cbf067c72f43e5806210bc2eb83e49f133e241c5513f817e3b7a7fec3651ff944561b487452229065e0cb81f6a27b1e9c3d8513b80ba02c40ab8eae8a471474291852919a542f637085b3217a1c1a89cc613226f443438342718bf209c2834cef30f7e41a289ac4df0dad44ce39c8720a263057c27c80f28feb1fd4385512f847e0192896c28f072d44ae10285e8a253050439051278112019a892c02701a9448e3bf87929e9b009c0448f4ca24308fc034511f90fa1c2a88ec18f03c5446e1088e06a2331d7438551178dc61c22764c2691d911f2e3d387caa22b195439051138dca3b5473f5111825a0b4c1a7510f90ee1f5473f510d8d8221d2885c80d10161e243b9800d01e544262df85e8a20f1b443658510a1731d1c85c460d8faa0b9a304c60d0d9618221b7c36f068144163ea82e08bbf06c42ef4f4d80ce3d3406a51038c9a1142880c6530bcd43fe26484faa1fb0d8415783ae9f433e8403350fb8cae392287cc6570e413d0615f8f40a1ef3c9417050f5a1264042738c6ed1ce143ce1b1818aa1e30d740968146a1df1f541714ffd8cae07547fe82f0a1db16fc3054e8582ae05647424e839d060e4a875c6d10daa0692874c235045e439e16990e586b60d3a871c3b308461002138c27103c94386019809500b1437e237845908860f8c4008818a1bb124c20c4f7d8e723df2777c3bd089d085e37c872e824b15640984005867e08ec00281250006004477740058f2e3acc3df8769042e001403250db86ba1c82777c2611ddd43661e586d6822f045c07f46b38ab6144a357c6af0e2e1aca86bc16921ab3f1438550d3970a15bc5ba50d19c22169a867c0851f86026c866c369219305240a680b90261430686290c110de3e4424790c8a197123c31e83cb08a143267b7886f050a1cec863cfc320dd431686285690ace31da862ccc7218715bc64750c18dc632ec2b78c84a17f0c941d450bd90ee21242ec50bb8b6a16e464e50b986ae1c8285bc677216b1bd439650b38dc21c12858c6ff0dad391e3a48e46a15f1bcc1968710a15b0f6c855c5b50bb142a637f850e8643) (ReplayFast.packedGroup 6 0x212990c57309f94c7e09691870ac14c7693d8cce8a7314e461c47f78eb61fda98dc37d22d608bc041827f26331cf47b2858d0e654c5e37a872ea62b135c8f5531386664032988c33120193f0619a8fc0a61f073c2f5530d89ae1b5a985c13905ed4c263be880883b303940ec82f681bf0b7c73880dea60f221401f814aa5e74b6472b8e5b0036008c1f885eaa59f427c2f3432d865a1c4a965c28f0d394a961f685ea993315bc64c528381a2260288cc3cf2231037e94180df254715ac2b68a80a507037c90eca971cdb15bc5434c9b99361fc206fcc8706ba04b406f88e386fa4a8a06fc0df11c6326e2b588e58ada31e2471c0df0fe3334c2b78c9a8947123422840df990e04b41ae915522664a1c06f856b02ef05dc290856d18d505de096835d0ada28045e18c7715e60a3c15f86e511c5037e1ae8c87226604b4943915501be15bc58b8a071792326463e8af9051e146c15f88e281bf0d74643812d250e455458b913309464b6450b8bd919a232cc584828f057e238c291899111ca162406f871702ee0d441a792a51cd905de096835d06d60e1c1c880850fe605dc3ea87f1028d037e1ae86db0e424c1c39280df25760fac96548e5825a0d742af85610daa461c97948e38e123a3c44080c90ff248740a344a38a3e128c2b5928289472c5c384887d0eb64b3c44087f910ee1f54472856f192e281c4718c1f1792326463e8af90c460a3c26482bf2422382434e83970722219c74781af03521264251827302a616ec0668eaea59f30bc50b8c6f17b2334424e8623051e4b3a983c885029600f401f85eca5074bc42b6853714022f0c9418c76a60b15b463a53038cfa12bc355530183d6182a97fc1fd0c154bf62df85eaa5ef1bf497b52fb8ca6442297cc6530bdd4bde208860aa5eb05a41cb4885828e22140a5524d8036008c1f84c87990e4932979d2d91cb617a275cc6db0b7e3ae2978cc190ada30ba977c1d10bdd4bb62c3904ca5d70a3c3ac52dfa5be466a974c52d0a6214d44b9503fa07e1c1a973c53719994b9675b82e0a5c7159c2b58b22a21b1b842dc910d23854b862b28c2ca5bf14bc2998c56a5bb2cdc2958af0a233446427752db857e1b9418052d98da6171472b52d797b214dc5d951b9961214c4573519b936e25e4295899a987b16e432e922c8a3f30f48cd91b90a3d4b562b28cc6a5a30b641a652cd834a089c0424c3da5a230f496652d38aca3322968ccb319a6149461752cf8d3e334261ec51b0a6230f2966cc570a3233f2965c5c30bcd147e65e851f18714b260948e5aa58f123494952c58b72197431752c3875208141d54aafa57a2aba960c35d25514afe3118a7ca57b15b42b28a84a5770b641a752b9892a163295bc1291cad4ad61ae928702520d7407f929e85b30b6416d8024a56717140d252b18e124abe37286e315a94ab60c58148a5470d3c36792a2a5570df41d452a9828e052c04b818aa54f07442f552a58d9e4a82951c73d06fa39b41a892a184fe1cba58bc6e30dca2c5a94fc2d3070a1be493a831aa53b1c5c397529b8106163294cc34d1cce1b5a94bc0d51d5205ba94ac73d06fa1cc2899c6db0ca644ca949c3bd08a14a469308450a51f15b4647528d82fa0eaa945c6fd03e216fc30351b38dfa46ca944c60b0c0e124c20b4a2d945a15a4503528785a60e141a7528585a60e141a645df8362177c27682e4a5070a3c250862322c14a0624b843ea2931bd48a44455877a115290ac7372429441614781b11e81415e70b88770d7a44122efc1b10c3a415c2ef90938d72424a93fc7c110ed49f607e85149a27344c93dc56d0aca3232689cd130ad2325a93cc65b0d593f3e32a8fce9a2f15b42b28c88992332442b485651935324668b856d192149de1008608955f2a1c2b48aaea4eb397c1a64e5786a6395c1a75273857e3a3a938cc930ad2343a6f4c433086210ac6f4526f8da60d32936ce150e0949ae0648e7ea4d317140e185e8a4cf194c85252658b7248b2931c6fb0dad4206840904aa4c3194c8e3525f960e1594584525d942a159450b525b95e615a45835259899a284a8a1c65522851d663ac8706a4732f5c91ac5691785462e8c592392469495e661856918e54956660856918e148d691a918b2499494e1698354a0ab415485552518ad231e2926d24d0ad21594637524f98e615b4666524d98da15b465f524b998215946655249952a15a45405247899233ca922c5670ade3222921c56f2475490641b880ea47f159c2b78c8ca47b159c2b58d12a477159c5025235a31648d491ccec323ad48de2b392369fab0afc4338fd4a46f15bc5425235a316321a919c56b0ace345a8d2c5670ad62aba643c5670ade15ac643519189661aba8c5d1a50caa461e8c39191091e462a918c56f141148be2b78a88a40b1c5c902522d87fa186c292922d0e111fbe3f78874a45b21f442185fa9f7f058c7df4ee38b661b84771522b857e1ba43605229856e1ad2913c2b5074d420684082e69def3bdc35a52258b7e1bf48ff5223836247be8f78e0a9dd70afc7758708a4430adc042521f8e1221dc42487d5209613b417346c786ba04b436350af8e7e42ba90ec163072d486e2988e0a9e170adc78552198df6104428552178c4242b28d9c1f11dfd46968d291b2a42b1bb439651b386ba46148d99190a3f31b848fc52138362))) (q (q (ReplayFast.packedGroup 6 0x188492b915f18314c7e2da8c6d160e382c43b88492626429c4c780fd185a4d242598cb101de2ac492b8613217a11946c34ab1a16e19dc55887e2a3fb160437b934aa2bf42dc33b87e309662ac62c186af070e48822efc6c726ea1c3406f85df21824dbc8af8ab10ace348a8afc56714652ac698f85671569177e36393750e1a4ddc8af8ab10ace2acc2ef8a309563159c2b78a050b6a187414793790ace187406f873b156216049a491f714f2293c1ed86e520a92ac606f873b15461b8c382887d11021d6c3fc869d0cb619748fe8ab0a2bf18748af8a9d143a06c48de86bd1ffd457e8af937d942a4dee2b48a00a2bf16d430e828f22be4de60d88ffea2bf037c9bc886f0cb6457a9bcc0df0e762a4c371870510fa22043ad87f90d3a196c32e8a9b23fb1bd48fe872ea6ef1c3430e86c726ea4de42b38a6917f24ddc4f853798c3a29945ef89ed26ef06c4471537581be0d749b9c6dd26e31964790536f998e15a463b536da3560bc29b5c2c91d5d4da626584c917c9457e8af869ca543037c1c28f6f25414d9e384870b0dc61b9430e8b1ea6a30f7c9a84e7383021d140968e731ee51a8e1be83ab0d461cba9b2c581216d4d8e364835d0cb21c8439d80dea6c3159c55b535f8ade2a729aed23724914d6e2b48a94a6b315f47ed51a78cba469a9abc37d1edd4d261ae873b0b024d248684f878e763e1a826c5792099413e0bd904ea6ab037c3a4818106ba395c0a4801b1d9616ba646cc8d208f159c8234c8d991a15bc66252518ad231aa810c6ef20411c36363870d20831d042b392508e834104664470d81be1bb41ae87410e1a19629a9cfa90b5d4d461ed8c28a69f0e1c33f872ea69b160c399534b8e763f2c3965349870e0d3413f8732a4b3132c92c52b58996133465e52a186424ad28c3c38725420d32363c0df0e7615f48c491870d8d4d1e2908cb4a2ff0d741be917f0e5d4d16584856f15f14cfe594922314614ce62b5856d15e5424e84985daa6571bec36b91478b92451a980c5cb26014c7e0d88d32a63704b41a74fff9ffe176a979c325244d4bae50a89db14464b962648fd4a44f1d1c91352d38a4214b450952bd851e38242cd8396a56f0e1437c9274a4f70afc972521f8dc61b9458a51ab8382073401247f18dfa07c42e4840b0c1505de0bb8e710fe1447e19b8fd682ef15ac0bb48e589ae407a0bbce7111ca334a06fc177223e037c8d2d2b7199545fe33e9342a23f05dc99550f78ad64ca23e3c61d0f8e380a840c61d25d541a639c8677216e1ab47af86aa9fff20f488f4e158b161cb259bc69d047221320bbc17725da321a471ce150e151bae130906882ef3ffc1ae817711c604b43758b370ace33a259bc1771e5a1bac1ae88e3025a3ffc8bf851b09922cdc8408567164542067ea85b524792cde7ff817706ba238c0968b3723493ffe1ae817711c604b43758f2d1ce2333c6698a17196632fc58485b5162e133459b90f7152d1bae2b586ea9fab1b947ea4e6d841e196c31746eb82ee0d74471812d06fa2cdc3758e6d25793cb61be835d0df24ad419392749cdb3cb4736927a9e5b15946584e6d8dc6148473681b124661594309861d19861f8c6634e6d8aca285259bc17706ba238c096837d059a45ac98d81991ca528e60778d888dd70d744718e7125a505de79681771ce20d747ff86eb166e4bcc7368a3919f22ccc0d8851b23dd39b658b85b51a6606c451289dd0a3613247ea4d33a43e139c2749080966f39c479681771cda3ffa375ce7106ba34cc51e8cfd157e06c437592f3166d3ffe6678cd317b2285c54b8cb30b6a06c43718e172356184c3108cd1199a30bc3f18677216e0dac1c3838516124cfc7a08589050e3ffc04252f3870a1be495a832b24e9497615b8fff896e1aba0bbc56b1e5a39c447281771ffe4bcc2b292bd24ba4ce465881b10dca148477552f38e720e1437c91f70e5e19f42c64fff86ba04b4943856d25462bcc63582bf0dca14843848881140206c47ff41779ce23cb447281770aca4af493d92d524ba32c40d885b50c3a1b8c70b41779ce23cb4472835d025a4a1c0bb92a2a5a704b496952338e0a385670a9078933f14d428d899ea2ff39c49194f2d990e0d7409682cd1cb638f472b801b22ba0e1c36e8f2d0e721c8498f92f30e56463a796c35d059a04b472d82f701c20d4c8ae86dd01be1964796917ea68719fc7359341a51a0212375c2bf0b6a132437552b78ade324a415c07d105615da93ac2d324ea45ca87bc1b1057e43da792c35d003e4ada375c6eb1e4a484299fccbf152e32cc584933f099a1bac15f8f24a67f285c9098b08a67b0afc06882e2a677048c0a3509986724262389c3350e254bd614792f4a67315ac92f53378aca15ac50a52e583624b92426c5b50c5d1f1e83c87c710994cd668e856719b14b562b592d4a5c315ac970533383624252780cf010d3d1fde1478e090fee0e42998c01f01cd4cbe246858ca65b1034347532b8ad6037c994c56d18e14c9e9098a00a58304b49605325866a21c296ccb0b132603bc65a52ad8cb21c828c6c147029200ec07340df81be321c956918d25b22a5a8c6c0df231a4a8a979cecb1f3e0522956c56b231a037c736518da5b2321a61ec6e3187945fe2b0918d22fe4ab296cc12d22ba0d74166835304fa396c96c85e925e64c7c2c4932380aa) (ReplayFast.packedGroup 6 0xe545a19133240a2cec7e290b2872b185c383861710ee220442487f9072a277c32b8b3b20662bfc2ec93df87be2c3a1cac28f0729481658e8525240a2bb27e3c67d1f8d3bee13c8efaa7bb0e0c04253db8e760e0c39782791dd14f660c483aaa7af15f42d652ab86ae4aaa953c2d705aa16fc3f8909f254e334a629cc53186a14dc66751a980e246a29eac03f00860512883c0fb220d4f4e07d8511272a143a9e8c0fb062d4f3e18a81fb063546d666991b4a79b0a8c33d86aea3b70a8c33a86ae978f476c5e3856f17ad00160458004a79717bc2f485c307e14f2636986cb06294f1e0f481a4a78b0d8c0c0814ca787194c88485bf03e22ee40e88f3895774a8c55d4f979f2e021260fd2f10ad615bc60f4bb98dfa182a573cae717714f062e281c50bd147168e28234a77f05340a480b910c54ef602180e6a7770b5c09853b9999200929dbc5c51b2d4aee012812925753a561698e94a61b1bfc98653b58a7631ba120c21104814ece2bc9235026e16aa94fd29f0a3614c45da52358af2401a8edc567246936f61ae8fea9b7729642b78a569b3708e41c84a6394ca15bc5314d998cde19126cbc6530bd1356e6dd8d5b1b2d35868ed822c9abb1c643564d539aa636f46b0823d1b35354e6a98239047e35726a9cd53047636629d8c56b0ada2f0a9d7c0e103154d4e0959352a163135485853ad84ea09e432253ab84ea08b29d4c21106813d160158f44a74f066411953a5859a0bca9d1c0bf01f94c461669310a71b0ef40124b5fa71a2d7c2988b7ca71b14b49c653a1815603ca9cfc94d273b14b44a3539b84fa08d29ccc62b04310f261e4844ea37303fc18b4ae7a37214dc5735397a006128c28553958922106295ac5c10ca63f843248199270d491e16590b090d321a41884f819f0243743574cc989ba04ac66484a30ac533262af812b00492bc695a924719912b9e5718ae70a5a2bc29c9c6fd19a61b5a9c8c3bb23354e3e3298233270e3f829c6c53716b54e2e18b938981861b5a8dac6ff23694e1e324867504594e162f486d30b86171417b938381ba009296fc9fb0a5a27da8cdc2cf05a20092669c2d505ae00924bcc487097925ce4b9896f0a7630ba4b9c5350a5a25ca29cd2df233614e4669496b92f225aa96ec6ff09b20b5c36b52d78262052a74ac6ff1d2903e607c8310980f038417c4bc18daa0c4a5dcd2dd162514ae5dc8bc117c614ac6034bb9a5ae14c42968bb8a703010c1f880e7059621ca9bfc0bb017a1b5a9bcc08103154d9e16b8312a343170432891a0a6c70304288535580e20522866cfc3010a01c4866535389ba157a3dbc7b70f350dee1bd808492d725ac5f1534f82f63fa24bcc9790a3625e429a895c8a6714cc28d853513394d267ed918925d7136c22849a5a5d6146c29a89a4988f14a44cc497997aa14a44ad4533931e14a465845278a4e25e4299851d188d2fc667389c90a3a34324b5cbf10a3a25aa99fc5310a7a2632490d33f0a3614d4490533f942614a448f52eb997214a44cb52cda54214c428d89f8a543284c29289f698874a84298851b18854a8661a852519714a7e5d9852517a9488e91185310a3630ea911ccb10a4a30b2293ccbd1336149c61c497992f214644d4517f944228ac28e8928a2bf03f4288496795ba259c0778beca17f16d48534a31941a15a45184f2d825a158a751c14d1ce7026c7c74d7f82f616ba6a3c73b0b4e1a843964d338b4e16bc2c18fc2953b16d4316470da0ba0832351c6151a8d177e2ef8d331d46177c69992231afe1a8c54e870c9aff037c3a4835d25421b2473987209a67177c85f86a301be177c3a4870d06ba35fc8af929f254234ca351c0df0bbe1d240c0835d1e5a1b2436787210d46037c2ef874906ba3cb48afc6c925593cb62ef915f1e593a8e06f874903020d741bc8ea2a2bf037c3a4915f0d8645fa85fc0df0e9206041ae8379217d3cb606f85df0e920604386835d26ae0df4796834d0756083c72f8275045e4d9c0d1819910ee2164426865b0e66160c15992cca54304b49aa522381be177c0c0835d1fae35fa8afc0df0e9206041ae837d07561aa473b8ea49faf0cbc7eb4d7f8bbe037c559c7490d8f19647f245df8d8e177c16982cd0e1a35fc54ecab3153a159c9114a9d8ace2a72363c6c70bbe0b4c166870d1afe48dc8af92438362490a8afd1ef2283159c792c56f15ed35fe06f86d526b1293e0778d7e8d8f177c16982cd0daa1c3406f86c7149e16d49ac92a0949f4d249bd46c7a6c6177e2ef870d0d8e457c7929141149e34ce2b38ab3a67e2aca527cf2522be1b1c2b385b501be293c4e891fd25d5293e2b7934f149e06c48fe921f1a654d3e70588770faa484c54251418bbe3c94386915f22824a7e54e9223943a488c58751418d8e177c792937926f93c9606f87451e4a0d7494f86f923ee4d3c8a09352a6f31c342ef86c722be16d495093498ad22a040d891ef15e54a8654a8a1503623ffc8f78613160e330c1c287e2a2bf1b1c06f92a122be159c2b78af723fa382c63d887f0f1a4c4c558897f191603bc85e931f89da044a8afc0df25421b1c792904906ba4c7c2b48af30dca382c43a887f10621e34989897b22be48cc0d382f701924d2460c8ab118e647f463584cd01de0ff427f4ab1a16e1f8c55883871f514d269a48c6b26ef03bc089515f8c26)) (q (ReplayFast.packedGroup 6 0x3c44e6870f09920344277875d222d38c60bc8363223d220e2c28a031ce250b450845859ce228442c286fb1416186c4fa8a01110639c450885850df6282c3098a090d96185c50786530bd2069c37f89d70dbe03c477589cc8b0b16147388a1113ea188c50786211412186c5058a0d8ca64f8a33cd2fb034e499c77593c313ad16167388a110b0a283c30b8a0b0822187450485bf0c1619e40fe85ea8cf339c45088585141e185c50584110c3a28242df93010db6427c26c93630dad16167388a110b0a282c3098a090cf2103419187b58ca61ebe3a284b31e0a3bdc910467b88de129a33cc5851416015c48e8a011ce2284429a8e711422184c50486530ad6281c7828201041650122c2c5850cf219ec991458588221ebc368860903de142c92e80850afe1614a158a048f5f104433b86048c3f034450043238e22281a078c0f114220cd41918a090c3e1cfc50786111c66282a388c56b1401187e0788a11066a38c2191c335039e0c8c178871f0e323dec2f443238d9e1b4c38887170bd103c60788a0b0c26186c30b8a0913ea283c0e7865322c638a493483ed07d6427c500856719922812078c32313ae17c430f8a090c3a188450789f51d12069ca1789eb0cee497485b87e320d20dac3269437140603c4503816b89662ac49e6838a81e3282450685b50dca226444b85211c1621dc43a888110921f9c3ee87f92096177c4f082c50602381c81c839120e6219c0c98ec902d61ebc07883b70f6950de208858b0c1207bc0425435a336009406d82f2a85f0d7c15a832f244e19dc92e86af095e0214140843b0c113a2674489eb1ca60ad419786cf0da608340f78055010a19f420786049d131bd4744542d8a362802744c9d70dca3a2450088831c1621d43ee88310cee181430383fb08220774501830122a227840778e3d06662472744c9d71d12280291dc35905ed3a262e385b10da23a244418e0b10ee21fc3c6923b14061044288843f01d2015c259891d140e05a408a523b94121b942648867058a177c4f04e89a4761b4c744523b94021b944418e0b10ea1f7474486cf059a278418081dd1f8310e43054e898dba3a24021836705ed3a2684e83f7077e4522441c5350e1f015c48e461f8646275c36e81cf0b7e17ac97d85e9079e283c38f862313ea0fb41f5919b14020bc417b83330192247429a8e0b10ee20b427784c709921b5c37d8a02864748ec50883230de61c4438c8f791d1201043878a0f05963f04504861f0c2227d450587f103e246ac4418316a4770b2c18f942d2476282aa16c31f05961bf40f88313062e50cc504861d0c42283c4fa87f1285e07348d5942d110550ce0e785bf05e21c7c2f4470f86461c3aa18c5c90826182aa17c2f1285b1c7c834523b8c26186c30b8a0913ea283c0e791630ca60bd42f485ef24d2427c05c8a01079648eaa15c565140d0f2e368855f0ac60f2c2514a3d891a113a492d42b124a14b448f4929944228f42978928a85714ec29a8a16a2ff24848bf54298aee049c3c88840a3f7116434d4673a3f619cc321542386be508aa13c44d0ab950960d78ee6a8470c747bc53f38b6a20f442293f30bb546ee8dd862c9bb701149c64bff8b0e3e522fcc5f90bea376a114cbff0ad62f6a10ec229043a037a784c0931e11508622c83e4a83f057c27a93a0a83b11f4871541b88e213dc87140d78f0a1df406b4f1181423c4213dc27b0109506623b83b90801505e21b8f4aa82b02b40a78126834708c411681a30c850e661cf83990e41504e1d98423282313ac1f1540f8b821912a06c6710d59502e3388644a813171c7dd5407825a1b541a74fab8d9e1b340968fdb06ba3eaaa02cdd90bee36c20f0c1e10bf9500e096940186ba0d3a138c47f031e09c29ffc64108a14ff67e780dea7f70b041a153f98fce0d0281dd03b0e0d4fde16086c0a40f04cc90353f58e72085a180c2c506da0c029f9c84d034e083c12b53f18caa1d1c15786ac9f730d6c7dc526f9f7608949374fbb8ca23eea8a5c18f0f6a452a897c027225d4fae08493eaa5571cf49554d998c9a3662603c367180d3f5e1af8fd6a7df194c97741d986ce0762752c7491d494fb632b91a2a243022c8904259811209628cec73723394f0632b93c0a74b0d649d24117816e045a7e5c7391f953a160a78e84a217011c8854861805a10ac1d985d709d60f9a138c5f910c209c29f5c1512741067601b819c855b36f406f429d855a0a7404253d78e764f5a9f4c5c9082d4676376872d050a46729f3c03500b1402e1b2900aa7cb1bd4346872e95ff1cec2d54395872a2bfc39d85ab0afa15a45944f9b9f361cca9f1d0690fc54f862f39269213d4f7e0508057097d4816587856f15fd42ce32d869aa06b0d943904fc580860fc2576c0a51dc10e561ca8aed22a61cec3968b3f850a3f0c24485a6963b02942d34aed8afa40da4efc18927b90e564ef8b43072a2c3c56e87bd0afa40d256ec67d0cfe3f0a4efc6ed168a060456e86f5167e1b7c36181630e76185c38388810ff244b44ef8aed06d21c82576c65716762bfc9ef90bc872b1bb45a2818115ba1bdc58e86f5167e1b7c0b1873b06d61c9c39483950e3e2bb45a186171d273f143834aed9f8a3a4c29285a709662bb2749ce93241e2bb21cac72906d61bb45a2818115ba1bd459f86f70dbe1b0c0b1873b0e42) (q (ReplayFast.packedGroup 6 0x53c62e085eca9df194412e4ee1814e3b82a76c48d0ab6113aa75c641280953a617f81e2a34f171c8d350e5846a439411754e7a1ca397c1aa54e58e5a1b2c3214e2d82aa38b2a71c47504e61dcaa6ac27929a93b8613c8ee0a73309b49cc510ba21610027adc4211eb5130e35284c2a9c341ac11a54df8b8e190430354dd8f16204420354db88de0ed422254d989261a3a33dc6990cf550861da9420a71303049c44e2d88e638b2a6bc03907e1535604f8084a04f21cc81354d381261a6425454d184fe123c320915908a21ce401182351f9e08baa67c7391f9d533641b8824905f0d740a647cf905e0e3c0a987ce86930d241b48e62a9970da4038814ca9931ce40428fc71efa121c35852e9856e028435a52758df21ce41c283590e5e19c493a45398a7225ce4b992e90a7a14dc4c854c78a6a14ec66548838caa0aaca4a47efa3f21fbc2d988829253249449454c58766100aa61c4710b3a109c25454c18b063df23d5c7810f5552fe02283f6a97b116433d862b103e205c222467b88b219eaa5dcef1094d52e63e8910b296f004c20053e781424f9aa5ac4eb084625baa59c5d7186152c6615856f183552be2b78ae0a95b30cc2b38c4a9beb10bc6fa543d8cb6125ca1e52258daa158a73ace0b1cea381a389c41124491bbe3778712a9571b3c3698604a95308443b054a7899a48aaa52c6d30bd5528e101860aa2cb1b3c8b2477990221de2a50c6fd03e2182c3698312a93f0d5c1a843f38dea171c1f9549d8046008416e549b838e301aa4cd26d2155525e310942e853b0da414e549586ca071c12b4ebb8b0e3aeaa49c09d20b947fe36286c3082247faa48c6db0dba524453d861314f9524636d86dd0c42186c56040f5815603d276ac6e51daa4842a47c6bd05c14d064038832a287450c06f429d853a4d02a46ce89080d522e1428aeca91306042d544d3876e1d2c00b87fd09a615a41f15487876e521626980169d4f3a9c2ec548389d2332aa40c3e30ada1502717ce2f283151fe2d9922a9f430234a0c845d1f4151f60ae93a0a8f713a42a054799f8e21baa3bc6e51d2551d62c58f7ca8e730c430e8c36a8e3185c4de546f999a14ec4ca49b18a5a14d44d8546d8a5a14d44da546b99b6339c3088ce0a8d315b46395467854619fc3565329a652332aa32c6170c3a3352a31ccd90c26337a4d0c5351341518625b86b4a8bf06142d75413805e504aa2ec6fd0635516e160945984220d12a2bc6510b8e1912a2acdb51b020bfc6ea503f8b72197430b903ea8a70cbc91351fb8cba47ec850545186da381c1c89203841e480aa27d37f00493eb639e836107023eb2a26c37d074d512e1b58340a8930e44846c65b2119511e0d88584a3eb171c208868123e90fce34086048037006c1f954458d0245b24cfc99f1321510e4c0856f132151060e5943f8cae17a28dad1b500493bee24a8efaa87b194c355543b841a015c19d51a78dea1a0430351298c32469a561c6db2252195c7c749d393a629741088ac29b4b09b413482611b4950e62ca8170a86f1c7c0a452978156054494b542fa42e14c49364d998b8e3662a16c0b9017a157aa15c31f1ef105160a29067028d374e29691ee9a13374c2fb8da6938b34244e2851d19c12f063668bc09b1b017c02e8d8c8ef3054c0488778a81f1a3c24a8730a80b09fc11a53c3890a106a3b0ce0706da1d829d6c1f104194d8e1ec85d8a5331afc27f52678b4e02942d54f55a0761a7a0bac089224e3d540ba47cf82e21e843e75241816203ca910c5c10c9e4eb4789520186c605228a2d06b0459447e2468eeea1df08ec1308294a12741ac7315069886e451282bc483252540e616283428f73064411c87b89ef7008c01082dd10e53a6e02f826104723a6a379c8050ed90cb6379832c9e7f024479f4f5d817e03fa77bc09d0315107624583c308393bae2138f5c9d930f2c2b1855f258e17aa744d2410cd539563298fee9413193ca074897808e012418248838c2617fa3aec71f0d691d3e3c3874f099e4e82387c57d0abd19e605b81008c3f034487745d58af648042ae45858b0a1adc8494585a0ae1c1a1bdc6e1110d03c67388a1106f6283c30e86230c2e28244fa8a0b0db616fc2c285eb034e070c0e880f113ae07c437e87f1254e00949c5832b0ba903c67388a1106f6283c30e8a090c2e282c2c285bf0bd6069c44180f123de27322c2ce7114220dec50786230e1e27d21bdc8831ce228442c28a030dc603c44e6837b13ea188430d8a090cf2282a1bdce71142216145018057123a0dec4f58e0f11021fe43888a070c3e0a1c1cb81631fd1187e3888a07096639c45088f050d5e194c50486130cee282a2eace7114221614501891d01e2273444186e30c3e18321bdc0f1139a39c4508875d1106161450182b50e8e175450486db0ca644047f785ef0d6a1b4436986cb034e12bc25b911710ee1f5477389e11caa0dec94c45d5856a03c44e68e711422015c48e85851406184c5058e0f10ee1f542ea89d7064a07c437e87f1041a00dc0d38cd31dce0c4c1bc89e08bab39c4508861301e2273474481b5035a17542c28a0301de03c44e682bf1ce2284444186e31132225c707907310ea1f74182826f03ca1ec47ea84cf09a21d32744c0f1139a220c73891ef1421065e14181968ebb39c4508870f94020f3c44185851406) (ReplayFast.packedGroup 6 0x190c324849322f54cbe2ad932eaaa702240b7524182ae4902aa8c35d06d24eaaaa7c43d1ce6072c1f754c584fe19047d9429981160a64032507f884a53120b0c16120fd1a76a8b87e28ccb0a2c332869caa9b0db4aa2532d864a0ea27bcc0ef1ef1142e37b873d0e62486428583832659552e1b19549856605f41d743a98e7a0ea2a30c65328c1422636d90889efb16247be432786c60c9aaa3c1f3034955161628e7ca0271d241b190131fbd550e0f681f10d1d40f681e8706a677032499d5511884254428f3c1f123cd550676693be9d5f05ec2d640ed81da03ac75750f98db643e2527c529149d4d7e7b7887b10dd2a369af8a8caa7f0e2410b55118b6618542fd51f18cae0d8415391f09b9f0d843a395109b87499c25f85a69acb370c6b2823b1b9d130e24484c290d321a407e553d810a162434391c89f2f3e5c2258084aa771a047ce864b0ca2386299fc6f9237130ae1ae812d110925c64b88525267d25c64b885290a6a30aa4b8c96f0a3625c2a9cc0a3031554de28880b722bd54d611581a4aa671a0473c553186ba04b472b433f9b420cfc6d3552f850207da0fcc38103f10ea61d48730aa5b0df41d49294aa570dac39a55298306548aa78c64f29e1513639e83572899523e16288669fbb161c7ee503b8dc240ec34d46f380560f8c37980668bb706c442487d5291e176aa93c521222d5496650856f19b1548e15983aeaa4305440b7551f821e3cbaa8ec6f50b0642a6345872c9daf184c3708ed6a0a342a485180fb20a10ea639e83a9074e3bec3974d5b80c608ec6ad551b878e105aa8bc2810715545653d8a7307be29d2838c0e501ba451a193c32720e1544e04e902880f315044198815100e1e7c200807b00f205ba9a0c47d0b2613cc20093410a81529637a87309d7b3af4398457788f2164c2bb4ea9821e3cfc7548f2ea05b11e48165467829200ec0a353e1808200f40a552ef80fe0e2a8ecc21125891fae05e91d88bdb18bc3f5834083ab3f440ea85ec9a831d148024d3b8dee1ce43974c5d891e3bba351cc5d1a761a8c310861b1a711a8e69d8d410ba634ec351412586960492952c333180d474e7e885ea83a703940e941c98caa07248e9521f81ca48ea868c6710e5d431e39c94669ff34f849348fd1213e4bba7fbc7470caa0abc35a4f598cea3d6261dc36523360bda58ad4a51d2d2a8e1af8ff6944716fc952499d990e0616371818510de288c55186e5162a1b7c3708ced03e20c7c61d8321133930ee1658317020e03fc05b90189447061443786e30dc233b43728b15251633ac36f873b0e5e0e1439685830712021451180551875288e3109447219a288a7e4c369028d3de638581110f1a21fa661c5c908261812591c5e90e3e3de24d4c41121d921961b28ff8863b0d940e3942a830b330c33b89a92a262c8c0c28c8683f30d7c1659423063a07e41d341d383a648ea0c2c68b0d1a1b9436f88651f92487c572858108221434285808509b238440c280fc9f9321947e485811ede431ca8d50cf8ade3072863c6df08221434851830d0da2182a7e4c68d0d1621943718c3b0e7638447e185ae830b06142d44f2587023dba432c73b0d161a343718865218e33ba435d26701092196372886510d63f247928b069f93160483b8bc690d7219437186e5162a2f941c0886b1fbd2bb61088dc090d71b8c37283251629219620f868d0cb61b8c37286b710ca21ac7b78b1517120b4c57692230e1533a61ae834c95db21dc43e88590eb618bc34e820f051e0d341ad8a2290d71b8c372886b162a0e145c4486b8e561cec2d38aed20dd2196345868d0cb61b8c35b833d19d2125c34d886510d621643fc862f0422433c7e48fbf20dd433e7b78fc9a19e288a674c73b0d161a3432d86e320a616040428ce90a7a16bc0c2899c99d31b8c35b870b10ee21f442c875b0c5a1a6c22d8c7a99872c8ca8986e30dc21b945938d1119da1cec2c08f6f20ee330c1b5828517ee33a434784891dfe312c29885ad02c6435277fc5810e764342674c6e10dc647f46764b238dc61b8459189a90cee19fc39c867d1a2233b42c08fc896471b8c37086e50dbe187431195151dfe31246748b231a1e10440f890ec9dff1a2c34686230c3a1b8c36f80852a3a545c2c0872b19d630ec36d85bf254e07c436b8eff28ba030c07f551d8dca01545725517aa2e3844a8dcc1d2a3315bc61655178e763f32a8acd1119da312c2c0873b1ede0a1486855138dc21a0466186e128df15bc64549a9a1823452291c523135214d429d8cb2a7770a0c90449b1936251ba67ec48d010926de38b871f074d26a62918cfd0a4614bc65e499f933e26dc4cd85171351466616993ba933f267c2969198931725ec4c0852d13153f7e3a483631fbd544615783a6aa1f016c130823b0f91543632a84beaa170d9416880dd1ff140d636e9034aa13197430c869a8bdb195c2f655078cb62822a82c6510c85540e3bf80d49d93458c76455018c9e08ac84f8f689df302c477c54ff8ade2a5a51cca3913212b361088acca9fb16d47ea461f857e187c43b8e0ea9f7006406e88849ac3358409993a4a9f31b4c3658312a9ef195c0e591089fa70d8c7e954f3811e53caa7ac36307553dd61dd8fc498cb09e435282ba98c702447ba4c5d98ba318c6328c68a4770b3491d54f384ce1dcaa6ac48f29a9))))) (q (q (q (ReplayFast.packedGroup 6 0x1cecaecd5bb1b86575e36685d4abab1be4add55d3986230862b78c20aba3382489688f9892e23e25b2cb5f16c9573e36786d3059e57368688e63281508d611a940504fa1cba81ac7392069572e1b68f40a65b0e0499651cd8b063a920fcc6f903f1424e0f891a687931ce4a608fa92399068e13e81a30792424a7b3c099029128f67b38a3d281544e637085b3058a44e2a72c64d0ce21ce4355940d29ca190c7af86cb21a1572637c82172b8f3d7c39655c59c860ebaae1c6f50e76473ca8e91530cb60a148e5d1cb1f9954ee5ac856f16b53dae1f991a70a2654ea1e4c6cd0792155c7b555c18ada3122ac5c6f50d024a74ab55519aa3230742b38c18aa3315a4a8c540786b6562a796c35d280e3cb2adfc17b21e13f8e1ac812d1fc63f6c07283528c6f39e431b8350a6a315bc6134c5f98724d4462f542789ba509c0124fe3a4760b341ac812d27c23f8c442463d8afa1b44365855d0c7a40927fac35d1fe956f678c86d6ab7715f49bc9024ab33136c77b9024a8131a04a0450258afa40920e9c1d32b690e1e1c386890e5d28f62e68a3caa0f083ca83540d8c9a5032a52d2950d861b3439e837d294a1ccc1ab959922f156e634090b495ff15f457f55b78ca21c82adad1851fb6088426e538381ca4e0a907c745241d56ce05b80fea7134e2407f51298b7244a2ad8c7491cdd56be30e9446ab5b0ecc1f14f798a523de2ad5c74707f13b3e3a483631d9d56a60688e90ab4f1944322493b859a24eaad2c7452111568e0919038ab431974965511186ba4442acfc47108015676145959b8c2e566a793c78f1e4e113aa42c54f2909366e1b68d9b1c0d566e370865d20794c5e39d9316ab3353442ae5597899a13f298dc2cd2635565627b8db0a06b195481a55938b7217b2ac8c65d0d35563e2d986110bb156361078882a6ab05f49aa43538daa13741158352ab1719441128fe306a21b2436987210e463eeaa96c3572a5956269ee83a8aa530cdca9451458c86192413f9144818b031444244998cbe126434d4b138cba2c4c34d55879f8e4f7469d5585870a4342969d2d3144a146c50b558380424064798942aab0334ac1088b98aaff34d48e08cd0a9bb10e4a5cc0391e7137d68e4838a884b10946fa510b9be637e42108dfc801f52e4007910a8aaf155c24683c8a99b5374079466da7fe53343364ef188fe101a336c47504ce1a5c336406988de11742528ef100d14c3632a8f04a36b4c348da499f8a46267aabec40b29553b06025847f1d8155ee2668bd6a89f513c2c6557989d600bc1f355138e764f9260bc6d709bb137460b4fc982f63f2260bc4db00492ebe5a38c1706da2ebaa27c73b0e5d4ffe23a869709514de639d9153167e16aa736c71f0e2e0e149428e6d0e5d4cc6383887710b240f411c862e8f731b8432e91f9207e0dec81e887d0f721d6c049869aa387212442c90ab08be428281fc6e1207d423e25c86b09a1b383469a8d0d0a2e339a0c9c19304d208622e7c6510b9e088c322507b86ca423a7d7ce191d420c4a623c51b188d3bde24793fe96431374063467b812610bc33d4b1388b218b24a1d07b0e0924ee1be8357069918e68e18faf258915ee01a944e8a3b00e41fb439b8c9a1ab21ccc5cd089a192a08ec11d0732250c28d893a8733147429a8b20823b24e458285291625013604e81230af64de4a89844d010a21ec140804d0abe4d4c36886d50c8a1c7c3288ec5110a009408e88531e620692026c1230af6544c226855707361b4c36286390b9e0e6409187250afa1c8477b9557027e031c02680248737048c04e857b2a264de443d8a09010a0a048ca844d0c8a1c7c3288ec5110a04742be8ef707360834798933103b5544e2b085630da21cac3255379889615842b18f530da2192a2bdc09d2a26112c2bd85610ac63d4c36886d509ba136c321871f0ca23b144428025023a214c0cc8e5326f115ee2bd85608a1f400c37d850eaaef1c5c6bf55758e7a0df4a7a540d8e725032ab2c6572aca4f0484f5019863e4062ab9c6cf0da6181aab8c1a71dcd4d8e30a85b326c54f1e11185cf278d55be37c857d22a555b61c493e49c470b5c7114e8b9d161f92817c6f7077640bc20c556b8d023e72ab4c6f72acf160475e475d8e321d72ab2c5e71fa2075c2f755638a260f242884ebf8b023afaab0cb850c2e2e023f7c6e10fdd40e61b69038a12b0b0484a555f96ce14b45b652cf8da60b5c96753b58a6a4ed2297cd350a5e339a135c26f04d63682aaec26110d9432e865855ca3cb48d42bc91e4a05f162c817555b81820412aacc6d30d9e1b54835819f280a181aaa9c14f2aa554ee2e3953a962b073c58a54e984de53a2a61c091298543be04590eea51b0d8c9464f0988ea3c22339c64d0ce5332600f8cc8a3530d8c8d445df8ba6177a002c1590009536e22c94da8987029c26154898e9252227adc4711eb506162c78184a1a31ce48684cc38df6330a632c0a718c9526e199949a9f5b0c947d6555782363bdaa18c6fb2861507e085941ea83b13cca0e540b8c9a502aa8ec73b2a393da63278f68a8eb1bdca3a53438e8e4d0a9c0ce5d27014e161b39384a5770d7495d538b85ae4e2a9c3c64d270d5556371922ca277011c89d4cc9803233229d9c7192765413e0bf904e8ed709843b552478dba491a293c9710a4d4c0e39c9302a2f7) (ReplayFast.packedGroup 6 0x34be2b78bcc934714d428d89a298435914697861b1862186c6104d2f9a5e5914b23ccd5193b15bc64e4bbb9812186c5dd56458c4234bc3098c332c8715bc61151a5ac864694b218d2f0c2658ea694c6211a51590e87b8d2f0c2651a2b20ca8b0ade2a6aa34c56b28d1444632d93f4984f309c888563f935e14b44c9563d8ad62dfab1dcc950ade3332b1cc04307ed58de2968cb6ac6b30042b58bdcac67195414f86b4a5e70d5c1bc92f2ac5f006403a561fa8ce01d490053e9895e12dc0425347a68e332a99ad37f05ed357638f8d5ca61b0b2c18480ff016e0bca8ffc6090c0e12449f44c3f987e146c6184b918ace15ac5c851698a62433a697c0e91a5e441e9b287390cee3aec6434d2f9a5e03a2498c931125e14a454949318a3614d44984e5185564c32697c1f10dfa19dc85b87e30712181c30485c90922105c62ad25d01092af67ae916881d303a4b179335157a184c30e8d2f0e0215b47284bb98ad634ba55ec0e9266a188455e8bb922712af699a861d0c42441c62a8abd2669441e07492f70da207c4208916523fe441c027932aac2f33442b68c7681d31c0407493350c3a184c66f94738ade393a7dfc35d05a61be439d91872c493cc6a8e94a528bd3a1e54f8d0d8ade2a3a4dac4c901a21b8c88b8877105a26d2613cfbf21e126d64da860c81d303a468693350c42309a686d4a52c4903a699a86130c3a03a4b0b8d2e99f741dc24a916c81d34cd430e862101d2315455ec61d0c4251ca555ccbb1556269cad48b8e936b175c27740e980ae443438093350c3a343479889b51332334465d8be11c1e22043fc8e8706d603a24dac1f10dfa587c4da856b157926d62b58cfb173e26d437195a8ac632f842b58c049dff3dbc1c48efeac5f1bfcb16c58125712ee62088f6f0b0246fc286830d177106260c490e9864a0acc1d2435585a60e1418d8f5d01fe0d5400f90e8a8bf1cec708945eac5714a428d8992ac531c642d75335ac4258a4aea9334a5731cec95c5629ac52185cb1095d51a321c042b48e4eac5354943119621294a589489c56278ade260ab12ce111a6533ae675856918fd588e2b78bcaac4343dc8d2561f85a60d7494383852c3b3d7418d5019870a4442590c12b16413cc637e832106ce0b2c80c9583063e50ac0f88f31062e50c407f561b8d1a58663458084ac2f1c042b68e4e81d3549c43f878d0fe207c40b4804f022a334c074945cac2b47443f881f10dfa013c02a8cd306264e2e1c48084a3a3103c34591d0a3734e2c8dc52f783e24bda937c35b24dd31362b3904d189951ce2b58c36984f1874613856f28e5498e3f59262ac270624a915611ac0a0a1c7aa560f866e404a0c3c337030d5836166832f2015582e1b5931aac1339fc546410982124a5a342c3670d09514e3378fee9f2b0d7ca29450fa00e13542878f9494e715bc5395607889a190a287d3a30a1e1432ad4c5352b5158163a4818129e9580e197907a830f1d240c350138302404ca44468582f6051c74e81208d071a0c3428084ac03539c18d41a38e7219c432681a321a117b61b685eca53742dc94d87e2abff19c435555fd84222132afdc5511f4d28f67d48d328347068c51e55f9a81e1cbaafbd5292b11517ea2f8084abeb4e2418855f384223e9a94dd29b071557be14d82a90109561e03f80589f133e24399544d8dea1a0439a4e6d8df239b2854c6f70b1642a2886c36326593a2e098920090af032474545758b060e0c8664371a89a31520b3c28f1c1e22043fc839110ea20c43ee86e31dea059c0b284cd057e47bc0778371221a06a427e83050aea215aa52c3892a254de6376937924293a0e1b681691d065512a26c565189943ae0f590eaa69b4d3410653d9841a00e49a6c09f00b14c669d192a8a5e3182c944949d2a354ae69bc872c9e073f347e18f030109460e39e918327b23f1a8c1c2b90e7a460a8a1c37d0e7a4a348a1915da8ea561a8a1c37d0e7a4a348a18fab1f8e1cba8a1c37d0e7a4a347e3915d26321ccc36584870ce6450a8c1ce6b1f8e4d328aec37d0e7a4a5495c872e9e1b0acc7864f138e7a0604aba82a129123c4c2d74d618afa529249dc37d22ba24ec166832f289a4aac80582a11ac144e660f913925e2460c60c85692a7630b2af6c65527c557ae1ae91151a82177aaedc3851edd54ee2be8fab26954bc68c1953b25e156662b48c18aa77460c39d8c190ad2576461655198b9a4c527f1c57d1fc54fe678c8fba9b8721bc2c0873b1f0e12246e15183a306307a699c73b1a65460e89c835d219e15f47d5812d26b24624acc9182a19f159c86752eb8afa1c3c9758560a27339c4aed953b2a3244e461895f318722eccaf58c35183e15f4af690b72bde44546198ae313ee0b141b691f904224fe443b5139aa32576c89c95f3983e3ba61b1857d1d4a57b479086a7097212c49ee8ee8abe315bc5d8455f8ce21ce43f6872d0d9a1b2c37c855f202e502a89cd139183d57be37c934aabdb15f4361934aa2733084aed95190afa42dc39c953b2baa55a42b78c291836308c57084c9227157ae31e8c1eabd31b741b390048c7b19c42be90250c7a1fb436686f92816405c38755e782464552af2c1a720f117b610885ecabc74d4461b55e18ad63152aefc5b5291d4cb637c932cabbb138ca47552b8cb654aaaecc57d2bb1576ea8c8c1f0afa)) (q (ReplayFast.packedGroup 6 0x33b689c86210c4633b4a924f11875256244ef952299db33b437a80e90cee1f8c85b95ed23fe0a04788869d1562037a788c2b51e221aba865c5250a6232d2841c4c929f93e961088e749aa72aac5854d2da5da55a2676d1390c46188437d910719b215acb168d2c97531b9415f908296c713947ea4b23ac462f6a555c56f15f525d619986dd059a38f49d281c1039a036c8a3926290c7060406f40fb9752186c5b140e98df203a436d80fb0b82193c8b18f69288249a40e8886300420b5c36b8c1701864f3c1c28e631dfd218e32785c10db652b207dc0e901f60d560e7831f062b0b2c7c243098c36185c4ff40fb86aa03ec37c80e922020c2439d8b231aa607440e18975062a218c1b58389070a38445558fa5178e33b444087f90726058c2d6858326453e962be902509ba3e942ae48638df203ec88083090e76454c2be80e916460d54afc81ed205e354c0e8886300fe070c4ba81cb00ea052c38f92cf04120c4a817cf5d1f7f466418d43158df21b6c1928cfb070245b418a9543254d25d60748d53034e0c24591910106aa03ec37c902f2b763efc1c289749f7f0c2437c80fb220256ec1aa80e9164640bc6a981a70e761cbcafc827f12ea0b4c9298f5d279d25d653f87010a4e183438488770faa3b9cab0966501a2188c4ba4d5386124afc6a94f818da215f486590249aa703a47c0830916461cec880835501f61be439795f904fe09e47df8aab1aa6195c1b482569aa70c2437c91530afa03a47c08b230e760d54afc807f0e5e09e4027807504fe354c07892dd8ade15a450a4aab8e06268c30b8c471555445e1b490f899db445c67687089f0303a41848b2322020d5407d8f81257f0e2437c8d331e224ae27c0c73b0df257e4ac38019007203fc7c0497792ea25da953d4f927110c5637c8311062a07b496787172bf1218e36d88632cb24dfa944cf9f0749475678a814c99db1b8467651c193ee186c50d4a2da66e28b2880c05706121cec880838902f616ac78885aea2030d540748b230e760cac37c91532bf2160c03f81ed097e0c4408d85aea1db3b2ca1b502f81f6430437186e10c463102591c73b0df24fd4a6083f987f20212184c35501d23fc432983090cfa4fd439c92e901090d5607485bf06aa0c7c0e78b2286ab03a4945868d0df207c42df80fb0db640bc39d910127120d549538e1128ba1cac2d3435581d216fc37c902f0db603ec88081f125161a341aa868b21da53dca8d841706e20b5c00e91dd0bce56ec38f91b182622212880c0e925161a3434590dd80a20212851c131286d40be074902f038607442df86f90db6428c953964ea14703a45068c1f0c46585a817c0e90df207c487680fb25fa10e41b84eff94123d3c343844e955f00f4020814c8e27517c2c192b886e316fc87683bb25110c2639c86ab2b921ab207dc0fb06e203a41848713039e2abc53f471381f60dc43898aaf9dfe3fc2389c0fb06e203a4184966314fd03ee1b880e90612194c39c947527ea3c2c86e808528c203ec9f88fe7205e428c2c38aae86e303a436d85bf03e24b7497b91c086130c2477f871306e23fc6b1d96169f0317ac2f786d30e2e0c32389c30901d21ce4a3a93f5010a0adca30437186121c4c074430d8df20c6c0f695f8861303a4b3092bf05be1be436d8f8106e21cec7b7886f0b0240bc1c48385236247549de90dd0d1e123c7c881310612070cb2f902709ae0c2c7f84309a3aa0c247f886d11fce510438f930686130c2418693d8a1bb1ceca3a947907f33c2c25c83f886e33e0407492bf0db6437488081d10386178c8da8cd307760dc2880c0e9272e17a42e19100a72f1c5c8178371a2ae0dc2880c0e92cc21be47f3939717fe0dc286ec0e90ca63f9c95f8f810e7240bc9e990a29f034afc9f7802121ba4afc9f784d91f0203a438b80fb2cc244029f7c6f92c5a1be407492bf2cc24fbcb2f85eb0da24e5c5ff8c86a7df4afc07496611f0203ec38b84d7220344049e9c587190d440637c873121461cb41c494d8a1bb21bc2c090dd23613e0607485e70bde170cb2f92bf0da24f4a07dc6f90ca61ce4a3a92f922024fbc78586d30b863f443568f8101f646c439593cea7eb0e2433f93f4a57f03a436d85bf25ba07c48e0d4312cbe535c97e4ac58e0258b4abf91c10a6e30da53fca7f0c2e4afa53fca7f0c362b12b37c12328b54ee636d90b10b8a4ee2b36c71f1ff138763a48e1cacd7073ca1556699332599e2b78988ac77185ca34d4692c7559965c285671729585eb0b8c998ad63262a36d46d19a214ec4cc5663a7e21c7ca1556618dfe1b6c2e0864f22c63da4b29944124d252b6b2f8ddb204e0efc169914486e30dc430b862329590dc61b8861b1771597e0e881c300495976884926903a20092861c5672185596e05e93bcacb31b4c3658fd1016e0c6a5dccbb919bd595e1b38feaac0302dc05c9600acab332464356538db6170496e56518a5a146c63e564f982e321a8cfc22f04ea467ab26d09f1fa2179ab25cb790a422df2a45c43903fa43b29f8c31f0596073c71485e905ea170c7e253d38dfe4f4a973c53125cd46961778fc50bdd373e9f88ff72916373a610c2b52b5503a607491a50df2530461084b31e161abc02a8fc6ac5715a46604ced996e159c67649a1ac56268465a49a3934632dc2948994ac9315bc4c2564597ba) (ReplayFast.packedGroup 6 0x186c1848d390db6195c5dc83691e410c2607d83a306d20c24899861b0c420e8c64e430986d2195430d862119aa0aac0e5825d051b01cc9e540fb81f6037c184828d07461c042658c050a3614d44bb817b0c5e185c6268c448c5f41bc62044cb81f6037c1ae874521120a3489c4309851a03ec1d184cb292229fc53e8613061229ea265c28d01f60e8c3178b35180a037c38186170996319a381cb350e02443c2b380c901a2312c878817b12ed18be14680fb074603a406f835d0bbe1d148448c3118b62ba462c84cb8b722d8c887428d81f60e8c31086230c360a342988cd519be1b6c184428d8c36188407d83a3051a2b04a488a7f0613194c156428d8c36188c07d83a301d20a345a08cdf0dca0afc06f85671d1e348406480d121e205ec4e1428d8c36188407d83a301d20a343a2835d2112335459c86e5057e3a3c2b380c901a23464adf89b8851b037c07dcabb147e132c07d8a7314e903ee38183a30e0218bc59a80fb180a14d44bb960f1096185c1848c67051a2efa425cc6113fa0a345de462fa2720fe632990c71a6612c41fc44cb947e03a489c8abb0746291c5468a7f14fa29d44e58a4914aa08442dc8fa50ca61ba41628a611fde196c31790751fce216c091884b0e1e132c53c4a47947e2aec1d18b31180a0e8c59a86e501f62d6c523927309ca185c7ea85b918cd2d6e1d18b350dca06041b18b5b0c2e0c245d88c6696b731845d889fc96632aec0748a3f22721b6c3298e1d166227dc5ad8ba515c52cc60748b31295d2d863658f8081f703ec30b8b60966b03a4575861715dd291e63089fd16c23e945de4a3f874603a4311861b147e1c0c298853d153647045c08b0d19be33744ca828d1c622f7251fca3f0c360e8cb204a3f8c36188c55d83a318361b9451f80fb148e350c7d28c1103020d8c5d84a3f98362cd451f8653218e47bc0d38d970d9653041fc4a3f8c3618841d18a3f1a6e2e847d28bba9837186c1d180e90fc32c342b78afc851b084415f8e0706da1d843f487e7051a1f5c3f087f30fca5094181839309d2166494b4abb9576307a602cc330c2e30da598d1ef034e44e46cb87390b623f5460d8b3113ee2d6c5d2cc351f4a2eca598c4e5221d2aee1d1861b25ce186c1d18c051576186c31183a3177203a41d187390c362cc488791ef034e365c2d88c1b16c62e9260dcd970ca63992598cb0d0ad62cc2602c61b0c4233542b58d28974b0e8c66e8bdd23823e945c04a439a7a2cf45218ba51f4a30325d8ce910e12032443b81470fce59ba5cfc1cf25490fe63a283f896b32bec2b48b24966b1b9493980c915c33c549e2496dac7a2e621d1cced29ee440467685bf0db603a44b68ae115c630d44fb8c37166a4c3c0e78b5917660a3c1d194a916b52d665708c1b166b44044b68ae1186e27dc0748ae314ea2cd40d3921123de1f543f98b59176644b42cc8c2f2b3230125accae112da29d40748ae3166a069c90887d31db247bc1b18b590e9206048098e6f066e55025acc9f70e0230bc28f92a72bce4b8259ac96d15c227dc53a80e915c6440461b8c3519da4bf4884871718322cd45d98c1f16b215a46024b59851e0afc3728e8f1f4a3bd42b480c916b6058c8788c2c966b397460f9013257e0cdc9de4ae199da25b488086230b7e2b8498781cf01d22c446718a1f0db64a944cc853d166a2f847d283a317092cd619790132c2d2b864b691010c4603a45888a9f2c2e2b840d391ef0a4a32ec37d962c95c333b4880896d0c4603a45888ce3153e2b845f0961725fa442438f8b350a4a370c65d4b3598ee287c15f86e51f4a3a3c5c285690192331c096930695c344044b68623153e03a458886e519da2b840d392110fb622045ac8b3523dd2d667f98cd095c32a7c58882bf0dca4bf488487172c2e2b8459ac53d20260cdc4cc4ae19d1e032495f496d99da2cd40e78cab173e2cd467686db01d24bf460f83a312da15bc5d889f5184a2b847d28b5887470b3490f86f50745306e60d8c1e99572cd467681cf173e33b48808b350c4614c407492fd22121c7c9268caa9d4704c4698c57d1d7932ae2b785671956283c5808bd1191e3e945ba812d059a395a60dc32f20252e7e59a8ced039e2cd467692fd22121c5c197835f05e20be4072939122ca0804ae24b6582f641ba59acb9f22023c0c59a80e90ace4d445b28c058dea58b4add922292db15bc29a851b25fa442438b9169183625b48f28c0496cb1c045738c530a564b7c06f828f29522d92602c71f02f63a8cabb4b9f966a29cc6768f03166a15bc5cf86e523de49cc38481a7019221dc44092fd22121f9c3fc871f260e433c4fa8bb1025a366c5ac4b9f81d22b8259acf0324a614c4311910119da03a42b5856f14764304384887711021f9c3fc8b0123de49cc0d380c925fa442438f930721862f44507812d1b362dd251dc0df1a62301459a8a3b1f4a2e7a781c6f51e0614c460f95bb22d13c0e7818a731e0633b40748c1f1ef6069c8f794ae9ef71bd478986db1ef64bf2781cf0324a744043118d0c9ef73dec1f88fc5007e4f12781c623220203a478181a724a54b3e2b58b349e070d8c311873d0dea440467680e92212159c967951d21824f6c2b78b01191e49cc2be80c91e054b3e8809616a57f39bc73993c4a54f1c0462980df28b62d92929d1ef220f15bc5805101941a))) (q (q (ReplayFast.packedGroup 6 0x754067861701d259041d18cdd24ae0f9c2bcd2351f2215e49d18acc87cf265415f88e90dca268c8f7910f0e1200b443b88750fba225c65b80cb01de39f4182818f04de07943d8874d0b76133c43343a38ade2ea44c242f5aa3a4baa0eac0fb039e31641b382f701ba07648e9909f079e03240ea8e9705ea26d40f583a323a60fac36d83e72292330c26f49b5819e185c07d89b5185a268a4dac0cf0c5e03ec61686e50e1222043fc88750fba21dc41683670c2e250465b8bdd132a286c92b954d051e5584b058390928315bc27784c9190107569e0950b213e075249ad435003e4db247ec73d0dee57da342c14d06ba3a72312c05701f5033e07d8057019d0bd60e78c5906660bd417880db2cd904460708684819f1894088862f01f603a449a8cd90c26337c06786fb082225049b740cf926a18bc0888cd90c26338c2da899916b623f447f90c1188e32ec07789b5153e0afc707910f1faa47bc8398875019e032c26781ad0fba1d3418287b104de07924dac62f126a32ec0888cd90c26337c4cc8b5b01f6383c43a87dd06ce1cec37a951d134e2f84aa68b85059a461c63b8fc31c2215a462049a78e76319a49ac935022218bc07d80e90e02159c2b78e4f191e1bec20889418af229e249ac1110c5e03a46238ca1136a25044e389bd134e420c49a49b5994218bc0888b63188e03a45288b3d136a2c7a5b1cca10c5e2d8a661c57d2a3a1cec8e7868d1f9932863178111188e430442a8cc31942599a661c62f01d2441a650c62f0e02382c43a87dd1062159c2b78ca1191e32145e884c901de553427e8e4d0ae6074c2ef4ab38c5e1c04a394855865e3b3c1538ab2822318bc08896168c4b18bcb0b44b58ad628ea088c0fb185a03ec20f85d3096a17c4312885529ee0444074862f2182311c6618b1119c6266447f88fd19762a7c50f91ef24e606a40d780cb0e9616ec2678fd49987044466144b581f630b4074862f2182311c08884b50e1221d43ee8cc31622338c4cc8be119762a7c66f8c772a9a16e49158569170a131c9ac8cc6896b18bc08880fb0e9212d25b1cba91a192c566188e6e896b12d41b186db1e42060400c81d107da519c2f586cb16c24f6cafc837d026112d61b190f90db63c840c08ae101ce02e402a8f72822303ec62c81d916c6073c1b382f701ba3f44a2091d3079e032458a8c2d01d218bc86080fb188e1c2443b887510fe20b43ee878d19562c444cc8c7717c232ec2b4954d01de331c5c28111025a058c7b984b527ad30b66168f8698b31b4c16782d1213e4c3a58acfed1d2e2c540728c58998718bc0748d0d220e18bc5d49668995713bc2b784c91909329e6188e1327ae137a633c32f18cd329668186131a0d3276197835f0dba071c153960d2016556412b4c678dea54747884c5b81de454262cc3eb2335038e0e680e31545088611081a498a31a343034c4d83a2288a623cc47197614d44d34c41a7ae331a539c6f52b7524f61628344900b24f4296853b127110de2c38a7287cf16fc37a92fd086e18143468e10802f005c40283e6968303a459e861316812a96296851b154930ce7cd83aa986312b425a93dd2a2638420c3c361054e061a616c4b51ede3c7c4374c2599b2146c6814c1b8dc61b9458f4c11844243aa5adc0e916221874585462f8c5e03ec5ad8081096e1ce4b194c0585561954a7b81cb23462ef421e8ff696b718bc155865516b61ce435a4b5b8c5e03ec2578b5a977b50ec702825683930da403981c896b71ce432a829f1f8e1ab2599c4af0cfa1aba3d7c5b920e918be07d862f0ca64c0c3d7862f0ca62d6a4d4cfc71a7518be4d480fb166612cc9a791fd180a18bca9d8bbd1797491492a4bbd8c26268c2ef462f81d21c0c31789a10e1221dc3f38b6f174215bc0788afb17963e9464f4b6f96fe15bc5b7462f81d2184c4d1862f0ade2ef2602c3631d4a2dc42c18e6b0d5d2ef65c08cdd161a2f747d28a1a9777321c5dcc5871d792e9667a934697432c2c66b8a1922362f6a5b8c72b23051c0e370870296c7073c9c2493d927a14d45844b5b81f62cd67fc80212ca92cce4d494690c265882598c2db06b2073c72b80b924752ba6a63963e959b47cc28649dd959a27724d4c0fb0cee1f8c4d484b30d5e09dc69949a9a16e321c2c386f51efa19dc07d8f0b0d5e26a42058e1e95a3194c36d8fd295834a8c90e4abb958e15bc5644a7f95a615bc5684a7da6724d12523ca55039a07045234a7b966615ac5874a7989aa29ce9a9927c8fd70d9c9528a6105ee03943f5953694c31b54168915e94ab0d9c7c282f901ca466a524ccc329564e0c17b4a4786ce4e0c8cd82f29353182435781ef27d119b63f186770dea1a741c586070c124f342e484111c3d1206049866c82c312040b0416b82d61f8a4bbd3e90d5d0e8e37d89a881f70e8c07d8977180a590c30b935092ef0e8c07d86230c36329c2b78cde81f725dc07d8a3f227125de07d8977147f194c4e5c1cf270a365c36981d892ef0e8c30d86212c8d212e1b286551106071c1558e0504ba083419990e08e071b8c3728b1a8c5f32941848afc899715a42b68d108613282c5e68fa516e103ee1d180fb061218bc89c8c050db6195c1b484cb0c2e3c84af044cb874644e432b83690db63c84265462f861203ec1b491332271132e2b58c50861303ec1d186210c46) (ReplayFast.packedGroup 6 0x1b4c02881fd07465864303429188261bd421b9139019e0a444b895bb0ae240dc5ac8499255e50bc56944998e7612642b38b05127214ac4ec4571819e1b94382887710fa21d43ad87dd10622d6c2b38a25135a525c5c88a2e8a570f7470744998e7606144ed870507bb22043fc887d0eb60a3ca2492ca852344e42f880cf13ba0a4453d86e50e0a21f443a875b0fba0f742b584a117be382459b43dd96c6510a148c0cf0a56152414883dd093215ac2508ad322c20a3c4ec4499962e50bc58443dd961615ac5974291819e1b94382887710fa21d442488590eb61f7424c87f71f6216d491990ab242e429c1ee83d315722cdc7d3884d0356110c330881910363b742b881e509421a7c704829117aa2d2c4ad88d301da0b1418247f7845239ec372870510fa1d6c7d28e0909422e62295c0cf14922a2451686e50e0a21dc44088490fce21643fc852b1a26485c5c58b4b128e4bd45be452b845239d45c4441395660ccc4ba841306be1cf485488fc88271bd4b16843715660ccc89c852b06ce4c4c07092a505a2069c523841322ae033c52492d7151228b403186e5048a49fc382452b819e1c042958ae718a614c429b8b5f06da1b9450b8ccb20aa10b43fb4ab38dea2acc1af832f0e7a0ea4854954927b92ace9ba84370fc21c0429c80cf1566372c524850f8b0e143a5c4cb990aca2e4a4eec5370a7a510a21bc43705961bf418f81f1062647441c49322886f0d9c21b832f148e1724205862f8dea0ea430283830e561a2c042817d0c5d10de9ba805706ce1b7421b937113b926b667789ad2a9a2fe2512cb89129613245124b918fce446c9b495df17e92d6e06786e50e0a21d441887dd10fa1d6c43b88590fce2cdc5ad8ba117162f7c4cb954d19712e2e162911b04220d14afd8bd696b72de45bd8947099a289607793212b85277655980cf0e02267c6e58a2514f61c2c44087f916b615ac4ee4b5b961224e456992f513b1289638080cf133e2acc6e586e50e0a21dc43e887510921d6c3ee8831157215aca218a2516c62d6c10883fb18b62e2a5b1cc0319f255345ce4a2593e6279caa68a2496b7560410890ab16a20f3c9408e089573033c380899f0dca1c1444087f910ea1f7443e875b166e2ae46678bdf132e32e47418b82966f27b44f18a132a9a247a55cc21116964af45be4a49949228b2559ce5f046608c42e583a29493292491e82111721292698e821116f615945be4437882210dc3f08a4915134b8c92f4a498dea4c0406786e515661c1443b887d0fce21643ad8a2d149215ac91e85671722446c5f94a49819e4c749258a89034e292432d8b3694930d9c5244ab38fc21bd457487eb034e2a242b5853528852a2637280cf20b64c724dac0ef253239f221bc6f50822135421b4935aaf62f52485c73b1a6123d6199919b12691f8639d95688c4b00948d581eb034a386c303429d83024f1405c9200818b1b5c9bf80c4844307ac11040fb8e7a0df485493e5053903c620886fb2602498a067c0cf0c2e03c407487e101d203ec31280f111ea159c2b789b515ed23d607880fb0c4a03a45798569136a2c1a317c6f50e7a47241d483af0d160acc9ee462581d203c453e45bd9a2e49c22ddc0cb156503c607880cf0c3a588407880cf0c2e18742dd8cd514e649522ddc5bb01e2033c30e80fb0a3618946168a7319d516ee31780f1019e187447a93290dca159c2b58ab91216243469591ef221e1c2401684e5019a21dc7ea87e70b7a16ec3a8874b1d661e940dd823701be2e64ac0945b1e92056409348f581f6015c31780f10dca033c30b861d01f61c2443a8a8911ee2a644c988f519ae0afc8f7910f005a032c5598c2d19692ace3ee80ef1cfa0c140c7826f03ca1ec43a685bb099e1b02544c0cf0c3a03c42b789830ade033c078861d17522a22317c62f01e2033c30e93290c3a21562b7856b192518be07d862f00ae03c4067861d01f630b44d0462f8c4a03ec02b80cf01e21b9430e80fb0c5e2154384887510621f741b38ab317b6264c39d951d0dea30b465a80ef2a9a2dfc16691871c223f3466185732b2e3302559c61d0c5e21540749245138f1ceca8e86f50afa4d2475e462581e2033c30b861d19aa03c455941678dea305a078c0fb0c4a059c3808c8701e2015c4e34b158ade59424e3d1ad133d03c64e380fb0c4a059c56094f701be31343728709221e47bc43b80c9034e1f9c884871f110a048c078856b0ade325c503945b16d903c60788acda60a333a078cacd0ada03c4a2d8b66959b285ca2d8b7c949f15ac2b79282938f03ec31294f70b7e059c0e78c59261e44241f5871f05ee037c9c181eb034a0e8c11846258c5e3fc40b3c0fb00ae059a1d1c6f518a1059e07d83a3185a03a44e3816703aa15a44da853283ab25ec2948c6a82cf03ec06781d50746271c31280e9189a53dc8f7910f034e0324884871f110a4e8c884871701f603a461694f70e022c544da833b178e293c2b488dd01e225ec635816718e9293e4c78a4f1961271e31280e901f60e8c2b3856f175226d44bf462581d203ec0ea83a3185a3134a7b86e5151a24c4384887710ea1f9c4188625150215a454a89b58e76547437a8b150afa42d48a993490d1a0e2a312c56f246e27344968a8301de132427e857326a63fe4073871f1856221452b812307cf0b14a2c43a38c4a)) (q (ReplayFast.packedGroup 6 0x21746b6429785be1a4411b81c70556220c6cf8dd11c0a00c414b8db90f9a077c9064aed87fa10d4a1e85fa948327bc6de8b4d04662bb222dc65d2142116c34d469d8d3a2902537c5b92455199ea4787b887ff16e433383ff0bf507862dc866903c128a6514911b171d16de4748a6f12ca2fac8f785b7221d2b9e81f959b041e0a1c8708254958b2cf459c8b3b0dce2c62561c65d2a22542255cc6f72c592ace3a2908e95130d849aa4a7b86ce560a521c09327fd289636495588f4b02443d246fb81221bea4eec35d263502960528f70938b0084664474f8616556a076c04701d902ce059874e934f11bca5e49a38092452a4c1c363268525d6045950e92e3056ca144949850e356a2bbc1550aed23960aa8c62909b0d9ca7d47cf811e1f3a3f5c9a31389025e04b8ac28f4b11c477546fb82aa50e2373c6e722511a7e85f949715011a766cd8ba28d17446c52b45bb867637822dbc02d0fba0afc44b85ba87a70f4c2db85d88cf30144336c7010676033c6f0462f8e760f72312c7451f9d14f63728415857e3a3438243d187a214d4298895687a3256c29e8bb285db033c6678b0f132e05a47bc40f181e2146c29a894881e3251c2948b7880a30144a4d8051038e03c491d8e3d059a41c417682212706102c83886f529450f361e686cd0c1506960f581a485db014418e81c701e248ec36e82cd243e037483882ed0cf253dc06787010a4e362406783ef0e02149c6f99139103607be1ed83d903de2bca176d26318224caa0f7c97b01de31aa088c6f501061a2ca8e838b0e6a162464340f180a2071c1b286dd01e2327419796031ca60a9c38b9559212204f41d740f181e2014418e811120f6402c36a86cf03de1044a9b41ef80a2071c08881ef019e1c041768a732a3a4332176c99f1bc107be0f7829b041904460788051063a071c08886fb08224c043f5411180a20bb4078831d038e0d9411b841505ee080c16f85f1019e1c0483883d10746267c1c58110882b014407881c705d2080c8b2840b009e30ea1e8c6f50dba037483889c70dae182c20584de85db03c402881c706ca53dc36e86f505da0bdc439963885db080c21c916483cb3f0c0a341119b72379c6cf8df3031e09bc01881b7227a0792078c051063a1b74067811120161b3caac80f105520a6c1768a61082a0212176c70105d9044602894f706ca071c287831d046e0f446e1811087a30fbc3809139019e149c6f98d9f07a20bdc33c8d890e16206c43a83db07b21f745e18c6b16ce18944bd43d180621b7416f82d12ab20ba40808dcb1af2362402f81910156011c0db87a50e960f441e992d88c4b5534579450f8caa0aac870825c81e34384848405180a22e7c02881cf22121c7c2df930f01e20cbc7f68e9700864e4431740f18dea01440e791090e3e59ac2df930f019e1c04078943305f20b3c62c8fc507761fac176c5271bc103c637a8051039e16fc98786dd01e20bb4166923b10e63f12176c0f10dea01440e791090e3e59ac38b85bf261e0bb4101837085db1bd4ab381118a1e321a078c6f500a2073c884871f2cd616fc98786dd189a0fac08882cd247603c436b937f09be271c06f411180a21bd42df930f07d631340e791090e3e1b7462c93350c490146088805105960c7c37e81f10cee42dc9fa8609229e124462a91fe822301441768111056a3f5c199835f0d3d0446176884d00a219dc37a87390fc642dc34e866d23fe3afc08842ed80a20bb41af832f056a3f5c34fd2270cee42dc1c18f9f0d5d0bb602882ed15621a7a40dd2d90ade2bec63f80ef13051b4636892ed24891b4663892ed2c551a7e02882ed26ca05aa295c3db07b22d9a0b5c6770dea42dc34e816b23fd0bb606f8051022219dc37a929b0d3a55cc30386d10d3d044633b87e30d3a0e2c304807f279a104479d405180a20c84176405182220d7c4d380512c2d0c5e2c588fc82230bb402880cf062e306c29581110e0a21dc42487e71036213616693129037033c521836701c24a940bd81a7028e41e40918b43175640e460941118a56306c19980cf184a206c67185b51c2e069c71e81109037306c067851b09ce4154685411186661bd4add81108a57037c7068970862f0bb402889750fc225d44b886fb00ae2b12176c2ed05961bf418f81f106260c5c29582cb063e1b744728a46882716d482a84e30d810bb6209805105da277436e884d188e234c2b389c71035277662389ad81be25c651d856b11a72f845888ce3143e3e945c2484d86b24dc240dcd2317f62cac5ca8fa514650bb6176836726e50bb6176913900a2277451d850f25a90bb640d82ed109a3e12176c1fd05d9206e17684110dea4c040fd884d06ce206a426c4110dea298240dc6dd05ee4e0c40cc5c926290bb620886f50c160bb48b283670da21044a9b82f285db104437a860b0da2459417683672a6e0bda176c4110dea182c3048e670b621b448b2930100a2069c176881910361cac3918515227e395c75e481b819e45ac7ff8a4290331b4490c858128d91fde26a932a8d8f5794952469f86ce1b7436b85c920e20bdc98c8b21235515c636e92ac893307c42b840518932014418f81f106420b2c37a857186260c5c295c3672619126636e8051059610de472831f148d014602884138e7a1b1a028d37500a10a461ee870680a30a4437a9313254a) (q (ReplayFast.packedGroup 6 0xdd42f442638cda28fc0dcc66d00a2063c705887510621b940769139292e591c2b7881b18fe0ff48a8418f8452382c43e875b10ee216442480cf0cda01440c786bf123205920c7c66d06ce44cc0dc866d00a208a4705887510621f7443b87e70dca03b489c818f132632d466a8ba116fe2f2c1fe89dd06d626d20c7c6e5019e063ca4c41b9a06a19b20c7ce0b10ea1f7443b87e70bbe44e459b911b0a55045634f8a7481db063c2dd82290cda014408a80ed032b033c381870510fa1d6c2b78b0113ae568457e40ed8cda063c2dd8229019e014408a841f0f9a1c0c382887d108621dc16f81b9099215bc45b8b0121762bec57e959d207e219ca4c83d507c20ffc0ca84ed126e22043fc887f0f1a3984076811283731c0c382887d0eb6210c43b87ad1631063e08a85bb09de033c08a866d00a216ec0c78b0f09920d9c06787030e0a21dc2b5856f21762bec57c856710ce48cc2ef84b315ee0af40d3890b05ee4f5c2be9206831f1c0c16f8237038e0aac4418e051b3e36e46e8818f04c6078c3d887a7037206dc1f094988b7708a43368051022a2c342dc80cf0e061c1443e875b10ee21642dd8b112b4227643e68b0b15e62c4ca4c45bb8e060d9c067870510ee216457985bb13b229f43a29089161652642ef845f2be62b222ddce510ada2c22277c56f15e90b1e2b7897c822b033c1148e0b10ee212442c887d0eb604543368051058e1afc3f3841f0b76073c3e684ef145215bc3dccc812b42280a277ce0b10ee20b490f923b01be032406e856723a60f3c27784c70ade4d6463d45bb85be382c43e875b108621dc37280cf0b761eb642c92330b6a52642b783e1190a3204ad0903f0cba42840c885fb28321bae0db87ad101d1afe65d8cb70b72568481f959b1426083c143949518d6195c58990ab1969152e5988ff8858f19b41148115058e2c3c08a854b0b7715bc63f454b819e1b9491981a71c1615bc43a854b16d20b14209454b86ce177c32a82ab2606431c164c25d00e20212163c2c916f20b34163854b19690b1e1648b79058e31aa164cfa51cea563450942c78dba57ac14ac56d19650a4e2b78a8283bf2a4c509911b288e2de465a86531b7904561148e0b10fa1d6c43b88591092033c33680510cf204540b284c91c1621dc41681df039e31641b384c905ee076406480dd09de0f3c8e941dfac920d9c16f8e0b10fa1d6c43b86e5019e16e489b948f057a0b2416381df137a253cad0903f2b36249c1078287038e42449858e4a83bf382c43e875b10ee216437280cf246652647d8856f07aa0f840ef85df12aa568448b41df846e06dc4468f8282cb26544cc85b92b4240fcacd891f041e0a1ca4a897b0cae2c4c8558992822b045470588770dca077c0b28b0f1371059626485b502ca523c4a841df8992033c89b82bd0a9613243728e0b10ee16e4a4781df0ade25120efd62702cb1b742b795eb0ad6260208ac995161e033c3728e0b10fa210c1ff81e10b7221dc4c98115291e251c2ef865505561ce486393e90d69045606786e5293248cc0188e0b11021fe443a87dd10ee1f9c26386bf099e13344c78115128e0db481c91e31cea08541c88303011e44ea08ac6dd2bd63f6c4ee872527f901260778e0b10ea1f74aa6887f0f1a21f43ad88430dca16e41ff95a1207e1974acd85fd052601240ef86eb02ca0452114d2af019e1c043828877109208a414a8ad3159e485c56c85bb159e2b54957870510fa210c56d85b907fa1b9c91685ff15be196c0ee91331fb24f0c6ff42958e02033c14a85bb80a216ea14ad2af019e1c1443b822910fa1d6c42188490f722ed45ea8beb242e2fa442e82df039e28fc14a8bee86eb1b4c1ba47b9a55e033c382822910ea20c443e88430cf2256c4b2895709920bf62dc913707fa17fc17e91508cf3033c48c466797ba2f843738bb2845308a453f454b839e194c1bac1d9270908a633c841f255e033c382887d0eb6210c43b885904521f2c2c7837517aa2fac5f785b90cba4284acd95910bf611bca0c8093101620842b784a486eb19b411492af019e0dd4b2281cf0ba60b7c957870510fa1d6c421895d052b0a546cf4375ac8a033c3828875106221dc42c85b90cce03bc4ae903f2142083c1ba8bdb099213f4a47857316a646142a58bf486eb1c1443e88430b7219742fe80490eb65644acd8093207e0ffc43a87dd24661ee474d83752a8925765f0856f17a121764ae8ba914cd1f2e42e866d05be08a495780cf0e0a21f43ad884312d2174c0e78d9f2c6258d414ac5b903c240fc32e959b2b2206449988093052a1f2c0dc4969a55e033c38288772c6a199c48cc0ef02063622333c5b9019e256c4b489630992199a2dbc7010b7508a61148e510b6e24643298a418dba595a48cc229096627bc48c80ef1646033c95794990e0a21fc3c681031b0e119498f8bc293df2f54495c56f178924664ad856f12b116de95780cf0e0a21d4380833b0b6e353c2dc89190ca649a45208b1712b64b9449549198e020cec0678919162e27bc5f4944714cd24664958963288e246258bc0ef02063602114c0cf0e02378419d8229161f073c3298e2907da4e123e6d50b2ac908a606792af0e0a21dc42496350f9a0f3c855822890bb2f542b58be68f9b033c3808de1067637cc957870510fa210c0f082970416082478a8dd11b3e) (ReplayFast.packedGroup 6 0x6e40288c0922ce11042b38bff17e908560e9822901d6012410a8e0b10fa1d6c43b80cf0dca52642ef85b506ea014455c856b1476138ca478b9b07a756844f343759c1621dc06786e5293203b42ef85b50ad6138c3f0948f14b50bb61628a52842b074c11480eb0dca012410a80510ad616d406788e3157228ec60089f30cba4cc210ac5df0dca033c382856b10ee1f543f082148453074c07580490e720dd417680df04510dd62ef87e104510bf62b58bc885db34b4922421594d6484c4f941d380922ae40e9885501d5074e02480eb019e16dc0288e0b0dca03b4a4c92330b6a21f41b4823703c2074c55c946883a7382c43e875b10861b9427881d3157232620e9c0310cba40fcac885fb03221bac7ad40ed9c1621d437280ec8373033c372870510ee1f544b1933d14d903b615f841281d701240e98e0b10ee1f9c0758ba1042903ae02480eb00a2074c0dc80ec84c7455c8018bfe8373033c3729233293200c4705887710b23ec42da887d0eb61f9c42484f10bbe0a5c131913907a606e42954263883e177c0679233293200c43f0822904c6234a14bca1b22362e02131d5a122ce564450b856521bd08a637b8739177503b65ed80cf0dca1c1443b85df10b21f9c4f68b4b04223e9c0768b8a83c72ecc85f8bc283a703ac0288049019e074c0f1913904c6264c1148ccb0e7634b45e542639c1622043fc887d0eb6210c43b87e71092071c1b286dd0dca526485f8c73158631dc32a9451299e14aa0f1c0cf01d601440e9804903c6264c1148c2d199508a686b836d042b1b445bf41e3883e382c43e875b00a21b9402480cf2466526401881e31572321c92796170a92459c86f959083c7107c43b885910fa071c1b282ab110619541078e0527e63e9c106865b076a463c21d8db904e237e20f0c2ab0caa1ce493c93f283a71b945ed8bdd0b6a1c1443b887d10922164421875b215607845e1829716262f820dcce0b10ea1f7443b87e70dca0b1481c8e75042a523c44b80b5290906567d2836d21ae28da0c7c6cf14c210248cd40eb8dca0124067870510ee1f543f380eb031e065450c8ba116fe037c37b886f0e7616041ee8fcb19b1065606786e50e0a21d43ee887710b21f9c3ea884909e242ac83c8113139e446c2ef8a588227484c089418f97b627b49098a64822b1a2c4e640ed88822ffa075c0cf009203ac076811518e215b45e585791995045627886e50e0a21dc4249079215608dc43a87dd10b21f9c3ea8115022700c47d885b50dca0afc73f81ad1faa225c1db80af0ea61d443df87570a9a153c54e8fa7207209b477940ed81da43dc55c8cca81db107c372870510ea1f7443b88590faa212427885b51f6242ac83c80ed15722b02076c0310dca0afc73f81ad1faa225c05784d281d72f0c55c856d17b101260758049240903ae02480eb037232e2075c0490cda033c02887030e0a21d4076887d0eb61f74089818f032a03ac06787030e0a21d426487dd2a9a073c0e9856f16e5074e91d921f0192037488c91d2832b15bc5e7418f839e033c4cb8bdf143a55345c1923b01920bb47bc816301ba487c7e88d9719c6382424b93d72091044e33680ed039e033c028870300921c1444087f910ea1f7443b87e706ca195c089818f17da51445c6856719de0b3436e81d328061c9486d418f809219b402880cf0e061c1443a87dd01da073c32b811306ca1b7433c819482270d9436e899717be32e4aa68b832476032479082ec81db033c33680510e06012438288810ff221d43ee887701da044c0c781e30fce033c6828a271a0216cc7ff8d9b0bbe2e320f1c0490cda014438180ed019e1c1443b88750fba044c2648679138226ec2d9948f0bbe254a0c7c0cf0e0a21dc6078bed181616cc264948f0bbe2d52089ccd7132e2f7c65c954d0bbe2e0a076c0490cda014406787030e0a03b4089818f037315bc641418f809219b402880cf0e061c140768113031e03aa0cacf210ad626ca0c7c0490cda014406787030e0a03b408984c910ea20c43ee954d01de13f42b9923f0ade074c5b94113819e1c0c382887f0f1a21d43ee81c7132e32e4aa68b83247603249bb40ed90ea20c443b870317be259c6078bed181616cc264948f09fa2d542b981d3208903ae2b78986809308a407680490cda01440758113147e06540c7411381d6033c33680510e061c1443e884310ee216402480ed0cae212c0dc818f03c62c7c0898b1a83c715bc57e865706ca1b743738f21259d06e65758aef0227566c9628287041e5252075c0cf0cda0144381870510fa210c43b8849009203b40dc884b2272044c381870510ea20c443e884310ee212449c88b911762c145858b0d13b248cc2da83d32aaa0ff40d981ab0cd217fc0f187b10e9a134407584fe83731c0c89c8ac5292e063e5718b05161a30f45884113a42e2aaa024c0ed0452033c705887d0eb6063c131866d00a206e40e78375009215bc08987b91909044e705887f0f1a21d4418887d10860bf4184923b01920f84089898485fb132437282fc8093382c43e875b019e01242b793512b42308a024c9fd123627e402489fe86eb19b40dc81cf00a2098c0c78e0b10ee20b4076865706ea17a436985c3234a21921f0c56f07c10b7e0e782de87c303bc4c486e713090dd61b281cf05f23ff406483cf19562b9c4a042df8cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c0f180cf1daa069c97d86e50e0e21dc3ea8e7f0ba621d4024810722660d74a3485b9245613942098b7d09c715b45b344139daa1b9438388770faa39fc01682bf10ea1f743f38fa506da40e473a8303016206440dd87ab01a9044e02480cf0226104c2718aa70a362a62271c6e520aa139c267c41502f61cec2d5857d249110565528a930a422a5a209c107072e015c8658c3e8227104c089922f1531044e20981130092033c267841489a336ec08a8fa50ade273a267d34f0dca05ec383887d0eb621dc74384cf15fe48da267ca81238615a454d83091529105637280cf0e0e21dc42494990d3e5452209c04902261b940f180cf0e0e21dc3ea8e7f0192041c076804902f61b940f180cf0e0e21dc3f38bcb082643c47e495a316dd104e37281e3019e1c1c43b87e7179643c45b78fa524622e82089d62103c6033c0248107158203b63729233293200c4383887710b23ec42da88750fba1f9c3ea82bf1cfe06b47ea80ed112e044c26784d11e550f4e4b68fa51cf50bb69b4893483c701240f18b9f03be01240bd81e3019e104c02b86e5253e1c1443b83d3178e43c4176892b0dca271c26488670b7234ba1e9c6e50e0a03241e94413973e2f540bd86e500ae29942098415253e12d438289ed10fa47bc42181a70cce442438f8bb1178e43c45a544b58db6152a20ac6db0ca61d145068bd514ca4a7c5d98dbd17ba1c145a585b910fa250c4098843034e2bb41e792f888271b940648a65253e10520f1c1e3019e012402b86e5253e1c1443b8849164642b4af843d390ee1f5473f8a6283c7033c02486e500ae4a7c93681e317b50c165cf804883bf4ec45ec856f17910596372870510ee21243634049809205940ef8ee5127d077e0b281df0092265c29689b3157205944d2804883bf077c024853b0a6a05940678bdf199e12d45c1904d2091077e02485350a5232e40b2c04902ca1c0408e8ab9100905960ef830500920f4c0b28ab90dca033c38388770fce1c0449480df22364e7a163c52d129905960ef804902ca146c16341658092033c18281df07a61c048bf86e50e0e21dc3f3911b01e2104c4d084e312620b340ec835d10fa1d6c42c884912f615a44c789c5025a3f4472d8d9700a20592271c35d0dca1c1c43b87d51cfe03244bd8569131e30ac0968ec4882701241e986e5019e1c1c43b87e7060a1c048bf911b01e2267c0ef905509ce25ec2b4898f07c33eacadd43d387c2077e06783d300920c1429a853b096a13bc55c84e30db60c1402485350a76033c1e984b509de1b9438388810ff214a407881df059a07641ae8a1318d615a429989c513ba04b47e8836b1cb6365c1c8828f188d077e29a852914261b9438388810ff221dc3f387d51262077c73f8413188d138e02486e5060a14a429a853b07a6033c25a84e3157213be06f8b7c89c7033c383887d0eb621dc42c88490e02149c5098cb3134203c4a23905520f20d7454981a718d6014416682f708ca11ac35f84b31fd204f46b54413821e44b21ffc95b0a5a25821cbc6e50e0e21dc3ea8e7f1daa21d43ee82bf112e138a182c369060a1b741ff84fd07fe0e5c37283051572033c383887d0eb621dc42c8049134216d482a90350826146c1ef897c88271c040248c47019e25ec58980510fd50ffe1cb86e5019e1c04024830512e61f34574905513160f7c1ff43d186d244ca1cbc6e5060a0e5c0678049096a0f4429a85291572033c383887d0eb621dc42c884900921b74078862500a21afa1e8c04912e61f34024853b0a6a033c383887d0eb621dc42c8ae90b6a415402893b5199a2c4c81a8cd0872f012418280cf07a60f444ad86e5072e1f344b14397a0aa0f7c4ac43058092033c1828413072e033c02483050dca1c1c43b87d51cfe0afc90888750fba225c27184ef0db6104c2a5c36909fb195c79044ef89d2264a271c02d0e0e21dc42c85b51f6241540d68867015e0edc7948f2e8827104c269c92f0a5a24ca209c6e50e0e21dc3ea87011cfe262c27483ff8ada2642182c3050db6195c1b4804907fe033c25a8f210a7614d4380852316fa4ed42b492ed197d0c16067804907fe1c0419d8305082512d6372870710ea1f74162836d06060434a3b4305860a0e5e55c8930860b1b9438388810ff221d43ee88770faa0afc9088e7f034e042c0878305072e0774143820c882714ec29a85290dca033c38388770faa2ba454b88f311e216d482a8e17057e39fc01881ad10ce032c9da8569290d0ffe1e983e180921c044ad896b0a5a2ae44b042ed857e0bb21e9c0490a7614d4380896b15722f621bac3731d590c262be95c281d72d9c24f8b7c8093012455c8a7d009203ac55c82df959a15bc114c56b192d08560e78d970b86194c9348e290a963f1491d4195979e15bc5ef40eb819e01240758195042a19b402882df0dca1c1443e875b10ee1f9c55c80df135a08a42b7856b06123e9481c95e714590c261e98308852f1a6c862422981be0a5c46991670c7211045ff8a48842b033c37281950e0a21dc07580490cda014416f8ab910b2037c0e984b50ad627cc60091d916a1074e4f68be117ba47645a541b9894256420cac0eb0ca6272c33640eb83a608a40758049042a06e406786e50e0a22043fc856b0ace0dd406f89af032a2e621bacf6f0e760dac69683911a3a0a3c51741b9981a) (ReplayFast.packedGroup 6 0xea41c19589075e04f47f284cf1cc616ec32c44478dba0cbc1af82f921161b3c36982cf284615ec26580550e861b5471e82a1054e08b4ac48eab0b76162c4cf8de10bfe111c312c5890ab917fe0678c908beb10741de8449098210fa2ddc6d30d9e1a1c8e4848d0c95162eac4840d0b1614522dbd05d00b200d417c44cb865e132a267c25504ba1944a7044cb86be132c0bc80e129364752265ca47003a0d7c26784ca8af30f641ed8a008a9f1704327917a8a9b193435a40d78156035c9d044cfa926133a29bc12121c1132e02c82b3099514b66348c29093e315a294d3dd18650c467ae83108a43373c87e44fd842240fa277c4ef0bea17dc6ee44ef9b5617cc6db44e18e8e4012268cf190c89133e72182f882e702240b9423d9b2a355411e8da089971cf41d7449b8e92584a209c4f91bb90ffe1088a2087c3126c65743d38976377a1cbc2790d1d0dbe6ee8db70bee3792182c4cb1916159464a41b983721b9c63e42c9924615a448e42ada46e4d6a114c9e50ace278a109c6f92049072680f914727250656371926482cb084c1b7411587fe14ec29a8bd881db069c12240b3a282496a024c0ed016601240bd81150ade159c57f8af6822b05ec579856915fe2c1a089cee7159504460d3858481db29f4059c11101da2a3415f80cf0dca3b4c06481130166174c0248195022a05ec64690f116e615bc5c141158dca1c1c43b87d5242222043fc87e71b360592059c0b302230124089811507a102ce088811501da012454681c9020e02cc15f80cf0dca3b4c064817b21e208a468d8569193d08a6067944714610726024810701da04540888a8d01be02ce0678ed50dca1c1c44087f910ee1f9c34e86e5019e1c1c43b87e710ea1f7415f8ed31daa00b444b9447035a228c4f4836d2072381c180875906063a141308219109e1eec2d980b327ed0596372870711021fe443b87e71daa0afc769802d06da381caae8390822b03b40b280490226044437280cf0e0e21dc3ea81151f921f9c091903916e604b491f8c7482cb044437280cf0e0e21dc024811301da1f5408a8fc90dca033c38388770fce048c81c80ed0ad215bc5c1812d1989045606480e12c11044e08980ed045215bc089c0ed159904460ca80ed81da044c5b2804881db044407686e5019e037c0ef870710ee1f9c0b281c90ade045450341c9942e446c27741658dca1c1c43b87e70a5a15b45008115a236557a088c0492936012408980ed0dca041c06781df0e0e21dc43a87d5022204540b2856f150e53dc73f8c9509c229ba0b2c6570dca033c38388810ff221dc3f38369152e31bc76a8569034e32fca2892ed055a2d7a08ac0cf0092041c07681110a6e14b42b68c19055a321a088c6e50e0e21dc3ea811115820e5ca418e7e82232b041cb90f681db07240ef804901da2e7c0b240ed8092044c0e480df03be382c43b87e7020e033c07685d30db60b2408a8c8709aa0c14b0b857928d22ffc08885bf08a252748f54305a2661c6437b8bb8859315bc560856d08262df20e4c04929362b041b482c90392033c76a81a70cae15320e4c70103920da460242c98092077c08380ed819e0b242b7856b158203b464942c9958203b499442ad938a559214fcbff23e6455a0f1c29f0591044e156804902260f4415683050dca078c067870710ee1f9c26843d182f603841b391d4860b044c1b38305009205ec070814d055a3c520b3c5bf02cd0dd67da87bc860b0dd4182811286eb044c0f18049055a059606780df02ca0f4a156c0492936044a149c2930a621494549429394ee146c53a411382260f8402484cf0a360a4a146cc6f0a4231aa089c2ad0dca078c067870710ee1f5473f80c91daa069c1f081130092041c1e8858f00ae0a3427484e506ea4a82272ccbb0a4a30da146c05702f6195c1b4828d02990f4637280cf0e0e21dc3f383d109a3037c26843d18e02195c59a851e855b078c0678ed5034e0f84089804907a20ab40bd80570a9d0ab632986db055a033c372870710ee1f9c268d2d322362c54b2544b587ba273a1f0c4fd0226078c067804909ca134425a8e8702f61b94383887d0eb621dc3f385290ade48dc1f081148a53273c704873b22e112d608984b509f9134636d86e5019e1c1c43b87e70ca644cc6de836909a1139627e804902f6163c08985d30dca078c067870710ee1f5408382bf1cfe032402b85b7096a16ec1ba852909ca15bc2b391371416271c50243758dca1c1c43a87dd057e225c44087f910fa1d6c43b87c11ff644b4965828f1c120244330865f06ea1d62294c6e50e0e21dc3ea8e7f019214a450090f125b916ee2dd856f2186283c8788fa516e916ee63b88d30ad243c466345b7819e3b540d3804902f6153e36d86531b7a365c97c93cb16c2397409893d489fb13f408985d303c6033c02481070a9e16dc06f8ac12c2e15e4a3481110dea16fc36d8de104064bc22dbcac106d2044c32b84fd019e3b540d3854da9ee585ca34854d240618e22a7c4fd0226174c37281e3019e1c1c02481070a9e037c56096171daa069c2bc946922121bd438b83dd0a5215ac2d5c56f140d15e6372870710ee1f5473f887d0eb621d42dc95a124561394294454f86d2044c32b84fd0e0253dc0e58bbd050e1536a34959b2c2d14a620989e289fb13f456041c98396194c0e493ca89fb)) (q (ReplayFast.packedGroup 6 0x2f7a075c0b50e02038c36e804901d60b3471e81a7148e4c4ca8c86050666038c02486dd01d60b3405a8a471c7a181498981c1032607340978359009206ac5e5433393421fac3458703110d03ae0c9873b01c60f4407540238afa4d4c5238023003a509a17ec6f50d02171c17e8606832702d40718049060a0ccc0c980e300921c04643962128d23b8c52381a7089a301c5ff899e8667038c37a86810b8e0bf4523860f00460f0c31c8e632b15064e0718049060a02d40248629190e585c53e96211fe251a42a4870b1dc621dc43a888103be069c3f387dd0ff2064c60383d485fb171c34086f51c321914a8b929c858f2cf430b8b3883670bf45e141a38c9a1ce4338940d0d564eac0118e20816b038c18f80b500921ce4af4411d8e7219c40d1872c816b0c7c071804903660ccc05a873b01d703ac08e8b6f0e762f2c696881b1aa62c8c162836d20e50476ab489a081d703ac39d87012ad225ac4908683023a03c4372836d210103ae0758abb0dca434c384887d11021d6c3fc82c7169215bc5a542c78c3a1cec1638b6713c615a4704912d08ca2dea163c73b0ace15bc4f082c716d511962be88f881d71cec0248571178e29fc2be8d2d2b724ac443b887d10ea1d6c3ee895d0dca18744f780eb1786256c5ee9545217a0dac23290b30e6503ae2b784c901d62f322b8c73b009218a42b890c1218a1c2469688750fba16f42b78b11197655344cc45bd96022624aa68c848ae31874385887710fa21d444087e70eb61f743fc85710b7a02cc4ec8af3061238243638b0c8b7b1b941b6819321024dea2b8c7e70c3a1cec2b3856f032645044eb82c78afa57420c9c6e523c60b1473a836d20720c048399081022b053c05881270f2a064a075c5b3291d02d6071831f009206cc19980b5022a2ba4a368805124a1874372828f21023d541b680eb0a6a0b1a05ac0e3063e01240d996172c420c7c53e86e50e1222043fc88750fba038c02486290666077c05a83d51cea0db41809081109d0f561ea856d09ff15bc5be40b58dca1c2444087f910ea1f7443b87e701c60c7c02486290b6642f4771803109fe366c73a9039058a523c180819300be064405a8897076e3bb227fc33307aa15b434f43d593c22db497a894483671b741ac83051a820ccc1828fe303662ae429985690ace07520d9c30506b20ccc16680e3179606cc91d86bf035506ce5e58359060a0ccc16680e30a5a06ae5e380b3218a1b94705861d10fa21d4440875b0ff216f427f85670ade25fc50288e10ae231ec64588df1cc206cc0d59081259613242d990bd0cca0dcc33186c107aa4daa27fce0b11021fe443a883110fa1d6c30e86e524ae42f477180310da215a4500897b18d6237446d90812596382473080ef099a0dcca7184ff10020ff4ad646d1942a31b42328e088b7b1cec37b858110de0e648c3865b239514b607280dd1e320bbc16686dd0dea1a042de8668825f15f40979426840b0814a064305860a14b452346058b9a1bd434085bd878e1812182c6d124761afc0d380e3059a4c4c96085bd1dc60c12368c6dd06b20b3407280dd1e32321c1a9cfab025a0d4c36b46c788ca42f235fc1fb234d1ad62b78a208d3f0f7c5be469d929a14d45be45cb99c215bc65442218b960882334d3830b8e19a2345c9a10c3a311a341cc4717e119e632894948cdb0d94a77466983d654d2333c0390eea48a402c4661974e084452245158a2a2dda2dbd531208115c66458ee31911063e0c782eba69a0bac2db45638c3a4312296cc8709b704b426d844d0ac514565e98b031422446c65641f7a4ba0074010802301c619342e6864309a2113428a900b038e0aac10f957d03ee083228ac0750a290ffe67283ff170d145609892d7275e0522270c3c3148d07e62e681f8879b17241e644cb84f20aea212c64104650d7e2128de906be37c42138dec884b442c2128def085237aa1afc42d084637da197c32f06be336a24dc66f241d0f5ea318ce6874f1b2c0fc435f87ae0f6c651432f87b20f6c63c43179c0214b217cc61113910bae03f81f683f319349c3864281c71cf40fc835f09960cbc071849b1fbe0e0c9ee8e112399038e330835f065e1cf4265954901c60ad49138b3327b9038e1af873d05f2071c07181cf0ae1038e39e835f09960cbc36e84e105d6199c07193112a5223d428a86cf2016394c1d38023062d0e9e39e95290a2a1bd41d382a1048e02142fa86870c7114562e680232b12145434384492a091456a9683a92b12398c28a466785f2071c0e0835f065e199c52386691f5624ea334c73d2a9219a418bc7271cc60c5c9ee4669840e0e9a333c2f9038e070439e835f065e54b41d48e63148e5524ac485158d0e0c5e224863885d70d7c197831705d50e6637b86871c290c5e37b83a9070654b418b88fd0d0e37d2175c2f9038e0cbc37b952d06be0ea40e08e63039a132c36e8a470042546420484d701fa0bac28a872b0731182634186088cc3015c265465f8a6a07521ccc3992361192e0748c9a8c73173432545ff936242f457445bb8ace2cb22c5c40b25fd15ee7108513087d14be29789c8899f103c2e39030888f349c67342f9865e132c1af86dd28460be484586cf0da60b3c2bd8447056a3e54106952f0cee55f2223c6dd065e0d7c17c908b0d9e0b3c265805518b21b5471e84470e7a) (ReplayFast.packedGroup 6 0x1467b480ce8047014416680230dba01bc40c80b5038e08849c1923a816b1b740118051059a01bc40c8a4706b202d491d921f0cd241c49c180df034a089c7b785812a3a1cec790904f069643b47e640b580a2291c1668359004646ac35f92c880df008c37a8051059a0d6436e806f20e2039405a812d06a6305c0e0822105ea037a05ac6dd00a2008c37a82cd00de41c436b80dd016a137c1e380e32946402a071c1cf00a2038c06f41cf80a20b3401186dd0c09038e36e8051059a008c1ac8ab11e42038c0e786050cb1038e028835900461b747908ab11c7a4bf4296865880df008c37a8051059a0d6436e93a5247607040e386bf03f6396c09491ab204e0f1c86c83cc80a3008c377802300de0b2c36e843700a101be07180510fc20972028c0230dde097402883210046014437e82cb00de12620b5c68128ae4c5c10f838a80a3038c011805120821cec37a8d3080df09741b38023063e1bd4071951d0e7601bc36982d105d23a8c0f2868d03ed01be071805100460c7c1b3873b02d6071c03782f72a3a1bd406e8ea325d641020b5c0e300460c7c0b5873b06ce1b7479086f505fa19640e792fd03b20b441748ea3260d07660718023063e05ac1b386dd1e420bf432c81cf25fa16fc37a82f703b2031416780b480df008c37a86510d02515c7b58f9d29be112c226806e83ef1bd498b95170c0d074e26a91ea839b0adc55941ab8cba564a011c29b00a2074c01182cd201638f40e085b70046074c02885712081008e99281d30046402c168831d00a2038c64d86cf0daa07fa011d32504ba008c1b381d30dba1cec79081ab059659ac190942b0cb207f4437858107aa1a84a4985ac83571b741b38f210e76008c0e9805101c60f440d581cf039a19640fb820b10de1604a3a867f0d423f32105d3a7034e09ec259904104164f5a13dc3ef0a4e0cbc6e283ff066a09ec4238ed90ade14520fbc36705e6221416881f7026106ae071805103a60d9c15482f08047008c02893251935008e0e9802303550cbe1978c5e86ab1be4a6090dc866b198469f42ef891e1cb2175c6490c861a2482f429b83a621c210aceff077a3d3a0d5c871035508268f98a7883a70a6c175820901ca0cd402881d3208215f4ada41d38dba0d9c79082eb042a074c2be8fe31f564d24a608658842b0bac10482ef22c608540e9857d1f5646148c4915920490bae19a80511936082418f80e303a62bfc105c57d0e7604cc1058ebc859f15f439d80e315fe04cc75e86cd1d910826028833519360d9c10481c705ee48ec18f833500a2038c154c1f720810826104829b866a09760288c9a841309741b3831f01c6082491d82f703ef15f49a986d50d9e07da13dc5dd209616cc6a2425d84ba082491d425d84120d9c17b82d11e2a4b5a111ce210d55082e366870e83ff41040fbc73b1d461c3a0e9c3350357014482041a38c8a191c2e6844e831f13642818edf0e61014602881ab01c60c740248651031e55ac27083f280df01bc0ff866c80df1a042e785c70dea1b7403782e90076305a037c68128ae30ec037827a831f0144071831d009219441b281c70dba06ac71e8a55180e3c840c7867103ee143a0c7c051063a0d940e381ab05e241ec0728c07059e063c028831d0dba038c024865106ca3c840e381ab05e21b4c52a81a320f6039460382cf05d601542fa86430d1202120d5c1d304160144071831d0092194407280dd1e320d940e3825d0cf201c4111821f03564e0a0e9c051063a1b7407180490ca20d9479081c705ee1b540e9829b0552321c042844b0c49074e028831d038e0d9417b86d301c60124328825d0cf201c4039821f187606ae04281a388921a1c321405183460d5402841a380a2073c07180eba2c6012205ac8732269014607580b500a2036e32693e2816b068c0e081d301b60b2c07586dd0df202d40d58c87148216046a343d589663e1a05ac0db0346074c16580b50dba0c840fec1fd0df24cfc73491b8874f1b8c37081850ace32da188c311069d0c567ac8644860b091c35641f99e32581c01241d381d6193406d82cb016a1b7493a86f9034607040e68a7b08c9068e05a831501b703ac05a80e3009219c439c864d01b61aac0d193a5060a483c9f341a381d6038c02483a703a6070436e811d034607e20e9c0e303a50e9e07580e3009202d471e95cf1f0907e632687390ce20e9c08e86b10d964eaca0541d38abe1624785940c81b70f5407580e30092193439c8671016a1b740e686ab03a60d649d2830501b6167c25884b909a240a43de41a38d9607e40d1940a83a707040e9900c874f047471083a687ab02d460341d38d9e1b4cae640eb81d6074c849805086f7139428d85311889074e1bd80eb016a074c1ac92b683a702d40e9801d148d074e264837b03a603ac16580b501c63e140d383d50e0203ac0e982cb016a3e140e085bd0df21b7452391b5078e46fc2c08c8687ab1c0407889a5134225ac8bf83d5188d0c4e37c838903da0c4a2b8c4db148d0dee07582cb016a1b741bd9519148d0dee38080eb03a613242b881a701d226841bd87ea8b7b1be4add899f0a72161c26a90508ae303ac16580b51f09132619080ea88cb3c6401290d90c861924344822c87ab08443e34333a4ae159ca3741d381d602d40748de0835742c42e88bfe832716cc2fe412f83a6))) (q (q (ReplayFast.packedGroup 6 0x16fc36d9163221207c497e871f249a0dc41d1860b286239749c0822f23e60fc49428bff007e4b5a062c0eb018a04a405a41b386ba4a12097c4971d5d04a619592fb275a4a2c04f84ca816b06cc9f680b502520fb407586f90366458c1f58cd3278204ba0dcc29f190d06ce05a8129036653c464389c50bd617142e1804f004906ce05a8c87053603ac06280b5025206e48b181b301be1c0437c83ed07d62714154899f19a6427c1958faf03d106ce385887710fa21643ad961705be51a422d81b32b420c8a0dcc0eb0df204a41f680b522c6365c9db86d3025f321c36d89c5044d04a68b180b502521c04075829b03721c2c643887d0eb6210c43b8859025d06e628f85391fba321a097c263037104a697c81290ca61ce43334129825202d4643412981d6458c37c80b505361c047be929117fe147c07c40b58252458c1938ab90e76445c075829b0db61c04097821303e602d2109d5d50e7605ec2d784970426196c10b83892c49084e199903b218904be39d911722c60c9c55c80eb018a008c14d86db0e1621dc43e88590eb60a5c0f9812f178e323419990c50dc2116cad089cd13c22804ad482c8825f031439d91170db603ac193916315720a6c14b81f30e1621dc42c956f04260dac0b190d5025e15bc5e882cb179d0a5e385887d0eb61cec0bd82130b5e125c6468297066619748624327825203ac37c94c10f690b2e5a489eb23b22f320cac73b0e5a3e642d641298e76445c0759163018a0a6c36d8701064e370c16581f32bb2149c385887d0eb621dc42c8c8d178e0ccc86281290cba56840ca42cb9b861cec0bd8213033e0cd438582cb10fa1d6c421887710b232345e38333218a1b8422d85b92b221974ad085fb084227d219acc43253e4b341bd828f2b360cca165c73b0e1621dc43e887510b2204c3ad8831218a32345e38333025256841654213842655bc9eb83891f310c9e07586f927ea28f49a5431385a658741a741298ace15bc50290c3066648fc8ec8b6a81ef3f442f440c786ba0b4c09480d901ee384c0634069811a01a20f9c6f905a60e1410b830d157a4e220cfc6f905a60e1410b95f904fe33a207cc32b1bc10316075802322c603e41b1819f0b7e4bf451191090dfa50fc18980df03e63a8419a83eb0db6334c062909e82f305e41d741f38e2e0fac37e85bf06c61b6c193939319a6596c06293070262427c3fb938903e60c6a189d2fd07d6288c2df83630db60604a4493930b02329a0cfc0f922c603ac19283410cae4fb48f893c10626074c0cf434181d60e04075832506c603e48b1922706ca0a841a04365864a3f7c06f8363136e013c2f48ff92792271405b8e9d11090d0639e834086233a747df42a987da0fac66982a885eb1bfc18840f9a2c603ac17a873d07021be48b68279056a03e4a074359826258bc14e435383020d8cb0f40f98dfa07c419292fd27b203e41b843418df257e219ac2d52a8d067e0cf943f27824e6ca7c41e983d24aca189c37f06f247120dcd61705be307ca34845b03710bd6075833505ea0c4a19ac32501d50c4e9e580390bdd0a760c0829d1d150bd61c089b685bb0c9436586d307020c4cafc41d583aa197c28d897c85a30e0437c83a881d703ac53e80eb066a02ca0e9c3ed07d64aea075c0eb22c601240e0c6db21f503ae0e0829b004603ac8b181d325fa012456882d083a70a6c01180eb22c6012456889c503a6427c16e82d18dca1c1c43b887d0faa21643ad8ac12422585c16f94692b3640fc168823903c50b7637a843926010b46acd903f08b60b42104c4d50b0e142c75d41d38536008c075916301be012456889c506c61b6c38084bb249a0b7439e87210bc2074c28f8dfd1bc20cdc9de8d792c2e2b0460f8a4f0942127463741c1990e03ae36d80eb0cae458c723804881d708240758701066a458c02482f52b622ae4789960f038230c405a41c1a91256c424384bf0136070219ad16300920cc60c08afe84131b6c2a5829b0dca1c1443b87d522c60124104926b15c10cbe5bd80d112950c7e96e8a048413008c104935c856f2a142b78a948413458c02481810e9203ac14d86e50e0a21f43ad887700464f5c6b08497056e032410483090d36196c81286cd0e1e048c29e887d0eb621dc3f38a8d2b2229744e9893c84131f9c3ea8e7f04110ade5b0818127ae4f1473985ea841327545468a5f058a08441a082b706d6048c10492ea81d756941b180ea863b087c12b42f79d9656c217ac6db1c390bce258852885e3547434086f52ad6409477742e9807210f41f842d18472281a167c18303c90b361be83570e7a193c2e092ab22560eaa134c26910d90b2e5098a1513ee286c21a84cd09f6125c74c42b79f6e0d141628a5085531b6c85885c327710a6e8b180ce84f7193424d425d94123f8411680831ddd08d619985b31795065650d89f7032a284a113cfd1182d063e37c8bc1031e0c6a110c6531e09082e3408a0884131224243873283ff39641ba41fd8caa1ca439583c883f74f8444241f7825621320f2c6890d0e02120f1c56d0e21076637b8bff0b0e0822070c36701c205e41988aa3075e3d8c0a641cf8a764e720e3c65503c507060c0829d21450696667849f18e903c6835823481cb1cf41c193e481c71b94162875e81bb102c26740b5a2fe1a0c3f580f109fa2692037c57d20a5) (ReplayFast.packedGroup 6 0x19343208222866f06641168247274e19d41cd41db834a00f40208ff5190d06960cc802303b5029e33887390c9a5394a0681a5014e120c77e940b0d96571c86843238c6256ea18ec0cf0e0d094e01e90671d9a094c2cf431781263c5c3e443098f06201c27c847d296e44c2128c25103f50c0e80d90610e590bbe0688aac83e707cc1e942dd803e03fa0c4c2dd064a062216ec3250652267c3258de0858b388c0fc428d8dfe0a3215ad3f506a90abe5488b771952284465682c10f5d0ab62dc885085534fd4168838120ee0ad4944875c854b194c93486db0b820a94329926922c6594c95a8ddb1ed10a5e70d863f084a4e3a0c1d07707021be40c18296854b0b4c2f385e9008a46d214bd1e72942141c1b8428d85ae4f4213ed16d070243a40f24239a71239a407f41bf85aa06fa0c1d16d0702060cb0d422f957e465c550421d865a326a104cac10362078a0f9c3171a6a0f8463441ed85a60e147dc41bf837e4f1a08ec6f92b0a04720c4c2d10e3a1d24792916d070233ec0c48fc703da02120f7d6510519060e0c190e883b30f6c1ec8bc2839f0de48b941b9803204ac06c8884834b1ce4aff41798c42511a065c023019504069a994268197026c065837b01961874b0b40fb99fa0bba065c1ef019604040ec873d054e05e404d80fb0e024ed44c540fb8e7a0a9c0bc809b0e0220144cf86e50e0e21dc0dc80fb039e1a7207dc73d054e05e404d88050dca1c1c43e875b10ee2164380899f28da174c1be8f65251a03ec32d82a5136217fc34d91fb07be06920dcc27d0371076608080cb288e026c1b1870125a624a41a081b88137026c0c3c2a7030d0406065873d02020a9c0bc82dd030f0604a44960515fe55d42ba41019582026e0c094892b622bfc2c18f0d2aea026c14e40cb8e7a07cc153817903de1c2c43b87d50fce21d43ee82390412061c10e870b10ea1f7443b87d5109229f437282bf112e585c14b822f0ad623745b3897b18ea3b9c3f285b52156321c0d681b50196523c4e281d9076e040463584c501de107c25084bb1b0908be1178c6e852f09f45b38297128905e61b1833702f10a5e2b380d116d618340d382a884fb1f5477381a70552321a0c3c2a706c606040c396052aea0dac13e8945158e0afc73e8ab916d108260f7870b10ee1f543f388750fba08e40f9856f052e082410ec37d043a321a152c1e524dd0826385887710921f543f388750fba15bc14b82a70e7a29f41528ee7034e321c2b682a9199e271485582130412015c65980ff14710aa61b18651063a0aa2152c56d16f90a5e15383630302061cb02957506d609f45648947057e39f455c8b7884fb1f9499d93fa83e71c2c43b82390bb607cc13e85db064509f6500818113ae09f44f093572556280c19b861f123909f64eb86e52b52583c48e41f383de08e438588770ade176c43a8a1f13b207cc2b68a1683e70afc372856f0bb607cc4f1837d26ae35842ef8263142a286c92c947e83e706043f387d506c61f9406492dd028e4f5c091849703e60d0a11cc70b10ea1f7411c8ac1054e06040c396052aea0dac13e8a4b14ae24b4aa28ab9150509f62b78a4d14b224bcaa28ab9152508e656081ef0e1608e45408a8f14961b9413e8a571ac248da13ec87d0eb621dc424923706122a2c2d995dd2b1d08e60c081ef0e161cf42b789cf153e293411c8f1314b108e6372887d0eb621dc3f38849058a0ab42be93d70612125c54d869b1eaa404432d823928961cca10ec12d1e5a500ca4f8a890daa087467e8fda83c7078c2d58a16845708ac95d4205a74603f416d940084070d641a941ef840619540f78ff7218e4fa20f7c2030caa09f471887010ba644e429c82a506d6081453e86e50e0a21dc43a88490fba2b0415f830305be41e485581a703de46a48ae42058caa0ad43a382972a9608148d4429787061d1c9ee94c90d9619ca101c2b504fa0a5c599820300aa4f72101c701056a38c43a38363244e4a344d4899f0206379c53e8d8905fe080c6dc42978ba61c0413e8297056a450c71891390a720a9475085d307de37cc6e58579042614ac1ed821118e90a9615a874706c6489c94682f30f7a25e48c7427d856a58141c181812aea0abcaf6827d03fa0a92157cee9053a0e0c04d8d3284fb38c432a82af0e8e0d8c0c09605222a1b14339827d235201c49df427d84fa0212115c22b25a10c56326831486831cf41cc8340879b1ce42a643c78e760f1a1e4c67110dd0f1e37c81e50e5a085c2c1938a875f1be4ac243678e8a1be4338836686570cacb0a4367a7ea0d9c39643ab94ca511c4f6416ba81205aa1bfc3dd13a10c56338920e84fb193413e831486f70a5c06742c781d20b1a1bac64d28a50b7626993b50a7653fa0f6c3810df20dc48b683250d1207b416e95f486e30c940f891e726ce03fa109c5d304250d9e32a83c886cb008ca1d4341866e23f20b0c27302c10cd60488e2c864f0ed44d342f38cfa260a165c2db2c010b2638f8636857315e485e42a98ca246a472486c32a79026e04d8ecb06a6006409842a583020d8c39e8ea509720bca14bc73d29ca5034338864d054a0ae475a86aa84c71a0498b422f96da56a44c04227921e15b4475421387b244e20f9c36b2c2107a63bc8400825302d4a7b80c581d602d437e85bf018a4bf40f88fc0818b031407580b50dfa)) (q (ReplayFast.packedGroup 6 0x28402a85a911b104ae0508daf1b6204562198db481c7144c6d640c59dee3682036c6b31b5901068938d70805b01b40ef8c87005a008c56080e314fa0454b0b828f029a05a4020835d025a031464d86d902563d041b5873705921c82095c14d00460592062c12b00462b040718a7d005a08dca238ed52c42069c0624169829a00b403681df022a585c14780231582038c53e81652b950536016806d03be0454b0b828f01c629f411b80df05be52a402041158256008c560806d03be038c53e82bf005a08dc0a6804901be0b7c08a8c9b0082084499987e90e7e1d84b1087d7050e194c90886ad034e196c6cb85b10bd905360a6817682cb00b411b81a70412458cb10414d8256008c56080e314fa00b4a238ed52c42069c8b1412b80462b040718a7d005a04acb1092130fa63b6408a814d014e585a0a6c0e314fa008c560802d00da077c095962124261f4c76c81150c3a44143088c9b06d654cca34411580da077c0168237022904ae03681df01c629f4016814d02560a3cb0b8e711936029c067414d80da077c643802d046e0dac1b6804101be0d7409684db22c64f84115412b80462b0403681df01c629f401682371e820e440d387f322c61f9c08ac0df05be446c02040e381c603a410e40e380462b0410e806d03be321c01682370e02511c08a962110ee220406287d50ff2069c1738ee70192309c020406d805a08dc036870100462b0407182f501d20454020944710ee58843ea95710189038e0118ac1005a08dc0368363019629f4b1086db018a069c76a80cf0c9e1cf4390406d83720d8c016823700da038c64d90090c9e037c02040e3858201b464d8339005a1b6c1b1873d0e42193c16f82110dda2b44b0b9097075251a41b581aa80db58841b1806d2012326a036c3630e2e1c6c0368c9b065229f415f80e32c2e40149fe804102560dac1798e7882570b7c01681b104223d1a071c61101c501c6120907d0f8501b664d8c8706c601b4038812d06fa0cda038c02d036201c43ec883d2022038e84c946880e30104843802c80db00b40d8823701be0b7c84a8040805b00b40f1900f19363eb40658378805b321c0719019008239c40f180e306e2045443b807105be21643f387d5190e326c01186f915823b9c0d381292c4200b48aa8bff0b0e048c22093fb2a562a72016ce7103c60dc4071811510ee01c43ea802315823b9c0d387e50256212416f8c9b0252588485581ad03be1f9c1608165230221f417d814d28d200b4109845f0fe247442288dfa805b038c7388c9b0046078c1b8811510ee1f545608ee7034e04a417d887d00e20b7c16087e50fce46040ef81652c4206b40a6946903e20da4064812b109242ac27685b5005a21d463788db18d61b8c9fb80af076e1d2c3a687630ef61ec403680d503ce041c0b48d591b2604d4954414d9092069c0949621215613b40169137015e0edc0a688db18d613143a683fd0f6244743f7414d86d2470c0f096168257045443b884905be326c09496212156216443e8c8706d20a7c4cf81ef0a3e117c0f0832b153a585c32e9468822b321c64d87070e161b843719469022a07bc58a8294822b3f748d6853880e3194464383690faa1f9c08a802315823b9c3f281a7019206fc038825b0296083c8ef40718ca20da40398071026a137495481e5058904563ea8651190e0da40118ac10fca03240a3814d299604ac03981bf03ca07e2071cc870a92077c7388c9b03c60dc40248a7d0c521b94383887710ea1f9c3ee838300820db40718e0720720c0408a9476870704b4a0343818702166c2cb87f4870345842cc8f0086e3326c1b88379848e58821b8c0cf0c26187431094692c2e307c3378d990556087c4bb4041808213fc5b64359834e0a6a1aac51921fd0d4e814917d289d0c66669831886a3012460a8b4506da2eb21a4cde30826360a13ec4f304f90b3e3ba8121054b00fc3ba843d1ce603641f78fd1288109f6211941d101a20a42a2427180663dfc833859e84030fec100820709de36746da82711bc907ce34984a6830746840f981892ca6060a0f9d16d059e09f20c1c64f1ff20ca41a1832503120a940c181f32cbe0d240c441f3816a14e40f943498dfe0bd426b864f0b821b6c8e3944122890ace1598f9706910d3e056855312e10d26643834387020c947ef42f586ae4cb20e7c37906ae0b4c17a81ce86831cf40c092c2866f0d441a7863b24490a5e0d38ed4848f072c0944223834e04a20ffd51d294a02120ebd11f1c4e169a0e2c1d7038a00920fdc6530e7207ec3f686710d56488435641fba4c21144251848f0f790526025806108ee1dca05cc14d029202e442941f7a91642920edc0df046100f60658048806f00f401b81a48373008c56040418ad6138a01ec6db0ca600f43a28dbd066d00f601e819906823da402084b7095e06e481481d283730104766803d03320d047b4909f008a0cdc95a87190e8e389c08081f7037202949df4041807a0d047b481990082074c12382970d5d01061a0803d0ca606647b4909f202a0d2402086db0e464012020c6ab0d5e1d1c7b181fb02920364a9c403d8332076c3a2833706ba42240d2801d008200f45578ff502fe088c8cf85a103fd088e3a2864d1a82088c7ac8fbc83b706641a081db045a01fc04184bd23b5076e1ae913303b50d0606f93a68447) (q (ReplayFast.packedGroup 6 0x41c000870d041a01546bd80291b2200146d48db1021635c421c8dab08e2012c00081071b6a1a640118d551a9604cc6c5815712ea36848ee851d027e008cb2d85e50bc65104390803700fa1c542d18f1d0d0501f60c5946d1c6a14ba02ac0051b520004083870d087236ac2388da31b6a1a6410680291b2236c401c80550046355424b807d1ae2009c04f85e50bc6070ca20964d017e025422e8dad0142062c71a95ab28da14ba050c7150442221434187192766075a04fc107000a36a4011807d013e427407f409f9aaa00146d480550002041c38684391b5635c4013820d09e23e846d683bd297d025604694bb00cd01f601c80b701cd01560838001083e1c32002c005002b10bc6da40059aaa119c015808d1b6a00141038d950bae00546db869300aa2084400883507d2189c29a8db0802b00a46c88db5020e00146aa82071b2a01f42eb802308ce00ac6a58efb012a1ea440083e528420fa41d88015076636b40dd81bd1b5608f406884571ae23e2c42940958ece3d12043c47508e636dc77d8db280fb00a46c88db50bae119c0158f450ece1ea4400813307ca0fa46b8801501a206f2002cdb51aaa119c0468da30d3200146c5808700fa129a043c47108de11cc6d58dad0d6636ca002c69908ce0234000807d0cf63c242538dad1b6e11b4239887b1b66369c67e827f000a368203ec81f0eca3d12014c0290181005e10390631b2a368401885d70322005a035c4670de501a66db94d51b5900a60148d71021e36c2014c107016e008c429400b80b608b4a7582371b6e01941398ec6800f008c0734001829a001c6d9809d1b2202846d7859508e604ac043805b00fa129440f881d10461d943d086fb00ce000401488e51b2a081c6d1828900d5001e0348da9000e002c04e8d9101c604ac0508daf010e027c04a8da31aaa119c7a287690eda1e844138f091b6e1cac6d3838f02e216746d840bb816235ea034cdb1018a02546aa8007001602746c880e3014236bc79f87a3104e01a405d83bb077a36ac6d6845d0f4901a60508daf018a02746c880070016038c79f879d0eca167404a8d55013e368c0438f9300ce01a422e83bd1b59038e0a981511b4e1d3c6bd40bb812a355400386cf0daa352c01480271b2a35c405d819c818b02746c8800b000e1b4c3678d4b020e04349c48d7a80d3001c03f8237047e08ec6ca8da10336011416c822c80a704cc6c8400b818a014c6d480a11b5e021c04a809d00d235546c88dab0a0e36c46bd859d00161da43d09520818b02746c880691b56141c060cdb1021a35ea034c0531b5202546aa802b014236bc23384f11eb620243b2816480a702846d7805308e236ac6da80691b4e0eec09580a11b5e027c04e84391b460e946c89395071e1a643f18bbe80d302846d7805308ea1cac6db40539b6201a400386cf0daa04ac0508daf013e02746d18d910b3a014c28883bb08724e542f8872b090236da029c0951aaa027c6d1803909e2001c36786d5025602846d7807f1a960c2c060850722be36ac02981191ae2009c7d08dad077a4e340ce81a11292095469989fa80d301a46d38163013e00e41d28db1013e368c1c7826502a602546aa805b09e2001c09580a11b5e16740628107021e04346b88d7b0a0e3aac6d58cd300960ec40f440c580b605cc4678053111501f605084691b5d002e0508f451b5d001e04a8d55014236bc0038da908ce36c404e8d910b3a027c6d1812b010e3d143b68827018a12aa003c0071b56027c6d1800b025602846d780811a960eec21c9395082e14046da86030d321abcaf14007812a355402d809d1b22027c6d18db1001602846d780871a96038c6d48039000e11746d683bd0aae4b1c88f94ed0a92362c0a7807d282a049c6b880a9016256f46bd8509023203fa03ec471009616743cc8eb30f1e209c03e879b29860a2c0b84007814236bc238809d1b2202546aa8db102561e94410881f10161d948938d7102ca001c20084f109ee35ec08c95b282cb02546aa808700cd038e04e8d91012a35540508daf010e119c01587a52056207a02ac47503e5002e0508daf1b66002c2c88db0801736cc0058dab012a3554034805b009602846d7812b00aa0cd404f8da3018b1a646da405580aa02846d784730256027c6d1826504c2369c6d080e31042207c40588170eca03146d683b908ba5064816844309f2362c2a48d7b06963a72062c0a11b5e021c03f8641018a44846ca8fb3046e01aa062c4671dee0ef46d440559b6e059402d804b014236bc09582670d2e0cd4034404189e636c2005cdb3001601046d683c3013e368c1338261018a36da020c0a11b5e11cc02a881f0eca01040b2c09f1b4501060508daf1a96099c1308db71b4202546aa845d224236540cc8f451b52011404e8165008236420b2c081077610e401284191c8a18049bf4055825602846d78087094a11746aa809900aa368a005c00b029b02546aa40e38256028402a8dae8017002c034c09d1b210156a698db48017016c0508daf1b6611cc095807f01c613c40a687fb11ca0004005809f1b4601546d6845d00d2111411b823f047618a46ca8fb31b41015602a8e38829b04ac0508daf010e2074252846708ba36a46d684391c71038e6d9815500b602846d784730256021c0a6876f105620742a484a508ba038a0a6c1630256) (ReplayFast.packedGroup 6 0x3c7bf824d20c6167c6ca8da11b6600c40c8941d10121d3400380ba801f08dc2c780051a96368c047816f0f3e202c3d4941d1b66094c2cf8d95049600c46d08db503223cca005c0031aaa0a946d7800b1b5611c40018d55027a3644016858f000a02446d8842700d9002e0018d55027a00ec0168001077610e42d785a900b21c5c9ca80d92cba0fd2001c0531b5200b40028db10116000c6d780291b2204cc7218d8b083e10e46da8dab08e2001c6bd84f702ae02c40078e41299a097c7d084ef00163f0a014c0031b5e00b40298da9011636c42c78005005236ac213847100db01b40a8952109ee00d43cd402988723dd2001c0531b5210f40018f751b55000e0298da9005235ec002802d0b1e022c21e8e431b2254843cf87870f3605440238001202636c402d84f701e649040018d8b1f2604ec11b8fc507de0ef4ad28dad097e11dc04184890ede0aec050cdb704ce368a045c08d011236bc6c8817b0ee9014e031802d0b1e00140008053011a022c0448daf1b4636440bd85a11c8636c41038db3095a10ec6da8d951dfa36ac2eb823d04fa57bc07480eb124d014e6d8805300db001c6bd4053805600b42c7800500a613dc27a8dab1b6602840998d912a421e743b2806708c201b2050cd8b0162055c015846b00ce1d8c3c781270a92144c2a88dac80a700b4809802b000a014c406876901423d140338dab1b5e11846d685130a9202dc6c581571df102de8f98485005a00046a5813b1a8210ec25f4053805a163c00287890f424904a9080531b1502861d984230056163c0028d4b283650742028401283236bc6d985f100f611fc6d685a11b6e36447c9823718ca368c11d94d11b41027e20a822e812f097c0424035900e1e0c200801301e5001e05b80350232001a043c5911b6612442c6407d8b3a364202ac05528e226fa02ac61305f100de34886291b5600040428f5904be36dc277847f291900a608c8774802f06240814005802e36c40838001006e35c40858d7b000a016400c8ab901fd00166d880051b5e041c3ba8da9006e35c42758017005236442d08db30b1e000420f843b096636d46d583b309e65074404880d0ffe20a443095790a7e033c771861d0c12337a01bc0051b5e00a46c880170b4236cc6d881070eea36a49f381330876008c6c58dab02b65074404885323ba1e44054942d1c42021c09340179b6200146d781070eea36a400b8d550052364401b8d7127ce107c21d80231b6a36ac1d981331b16214c05480bd016e35ec0ab84f700aa15249a98127014a3e7c3c98797071a0a8440587551b46101487784ef04fe368202ac0051b5e01542438e3a80ab36c428688710a4500de08380c9005236446d8810b1af600048799557002e052c16893a2802f00dc0148d91026a362c02e813d1ae202b40a080051b5e041c00090e100661dd478a841f087636a46d88db51b5613ac02583b3002e4aa46d18521098201f424486951b6d00de0148d91027a050409a80051b5e352c2d28e2b04a200cc127820c8017123c6d64005800a00a46c8813d1ae2002c01b8d7b021636c2005c005006600a46c8800b1a96010c12783a0808736d46c88dab08e2012c6d181351b1601740a0813d0d32010c1cf8da702b2099418b4043841a352c1284037800a041c87080291b22555c38a858f0046107c09e8d71026a362c0058dab08e2125c6d8803709e248d46da843f00aa203440588291042534c6d182070086034429a8ab7012e49dc27785ca812f3beca6a8db3010f154c6d640438b1e010c29f40559b5650642038dad18ba13ba021cdb501d20a6c84e80fc806f041c0148d912aae040c07f8021000a041c0148d9121c204f46d88715004635c40058dab092e36d421f80e9003e168c6d984f305de32f200fc0970a39002e00284970052364408390e1087236c409e8d71021635ec09a8d8b015a002caab801f020603fc01090532c2a3dda00fc58f1b1613c42838409200e36cc23989710aa615ec6d6400b800a00a46c88001020e438409e8d711b62042c6bd81351b16017421c8da909d636d40c08e35133e103428380851e1a36cc12f8da308e6056c2c8869911e20c5a002c00b1af600dc0028da91aaa125c0148d91020e36c40858d711c8636d420f8439003e01546d3401f9b5613dc0438047011a016c0ae801f1b663bec6db84ef29c6202c778401f9b56023402d8591003e53546d6845d1c5d007e6db84ef0d260582005c0370016041c0148d9101fe007c0818f5d022e081c6d8832d02960da4aa8823d22fd002e0028da9020e000402180fd0032002c21c8058801735540148d91020e010c7558d71004e00dc07e8087003213c404680011b56012c0058dad1f42107c02c400b805236440838eab1ae2009c9d18d8b01fa02a400f8001013e369c0ac8eb11b4209d4102800a813f09dc8ca8f8d0dee1cec07d404389e200dc0028da91aaa00a46c881070dfe0a340218d71004e36d407480a1232a3e3437880c11b56027c21493011f42172c6d6848f09dd0306378857f1b6a125c249840d1b6236dc8eb84330d2631a2050cd55000a36a40218d71004e0a34278810710d20b5404f83bb00720c6204fcdb51b5610a47d08dad00724e32021c0051b520a3401b8497005236440838043077e0f0492393bc8087010c18c805584ee34cc7c640379b46))))) (q (q (q (ReplayFast.packedGroup 6 0x14797877f029e3aa40268dae806318a41b48d8b0002352cadb8cfd043e36847b087251b4d007601380e31aa9003600e8daf1b6200346d9848d0ab63bbc6d480031ae200140188d7b01563cbc3bd8807283602ea018c0271aaa00cc0068db30ab63a7405f848d00023c5422981e527f1003600e8daf004e35546d88441000635c40028591026a36440aa8045012205bc3cf8787102a507c6bd80bf001a36a4062803100020194042400d81221644002815502de1e7c40a877f0f3611040018d71000210b4a8f8009001a00c404b88e4803b000475a80370002009c6aa801d1b66120c6d8813526a636440aa804500cb1144314825f00663c540128237043e06342e78da104321edc05840458b26000c6b8800507620ef41e18da91b5613ac21184f300f100de00080271aaa00746d984831b62000c6b880051dde144c22781351b5236ac1d88d9109d6108c9a0401d8ab653b47618021003a1734098807503ca3eea013cdb1000635c40318027006e36440448045002636cc24180651b16156c7138da909d601ac6bd81090b1e4cbc37b956280d7156c3424065806e3644009804d0efe02f2026c79f016d00de0008d4b009a00dc009404d809a36a40458012809b36ac6d8806500d235ec211804d1b6901a66d880031ae20014000811b00b200e4a5a8da880cb36ac6d880031ae2001420f8013011636a46da84eb009a35ec08d80651b6613cca0e8809101a1df441491250a86362c07493a280cb046c0528e35133603a406780cb1ed2264a026cdab0766000c6b884eb0096009c02d8005000202ac27b804d1b660194871915b00f613bc9d080d71e7a45f43c2878b058636843ff8839032255e476b854280cb13ac0138809101a1ffc4149480809b507c71f941c808b36c400280011a9602240aa8593002605bc045879f1b52202ca0e8dab006f10ec1e1848b1c72144c25f84bd22064ecc7f540318b2236b40018d71000a122c6d584f328f5006e018801b1b6900c66ca823f1b46018c11e80130006000401880370d4e00e49e583ee806f09d411b93c5057500c621e80128037000c6b88027002e36546db80311b46004c0318037087a08f425d8275046e352c00d4037800635c401380171b2a36dc0188da30026352c21e804505560a8c01b826d00363682022c013087a12ea01bc013087a36540018d71004e352c15582a30036368489c85d322c621b482b909a8037076c8b186a900365542018c23f04ce1a5414c40178026000c6b88027008a10f41038da3002e36dc13386950532578c11b823b1aba368489981a4802f004c24482070eea10f400084bd002612246d18001010a163c13f82851b42369c11d87cf02f63642009c013000635c401880ab1af602b46c580a9002e36bc6da8005040e368c34c80372bc610cc6d8403780ae3d7407e906d01d22722009c0031ae200c40558d7b015a362c0548037002e36bc03180011b2a004c11b823d047e368c13a82bb071a013402b8f5d01fa073c1598230809b36d40018d71000a4f6408d8db11b2210cc2ce95e302ea1a4c22e8068802736d46ca80031ae200c40568d8b015635ec0088013006e005c6d7808d004e0014032876710161ea440a81b70376033402693d91b6210ccaf1861d023601f42a3404d883e10e402b8dab1eba13c4acf4031806e00c401c804d00cf10e4800404d9b5e11a46d78dab08e200dc6d88031018a02340018d71004e00140008067012a1d9c3b6880b0efe209c06a84a50b22145c6d9840719fa36d434c84ef04f2368a018cdb11b5e02340018d71004e00146d6845d00ce1d9c3bf80d5022a00dc0018d71004e36bc6d88dad08ba00e404680670eda209c23784a50a2e3e846d583bb006100de6d78da9002a36bc6d48005000635c46d88f450ece1dfc04684eb1e5e004c03540179b5e02340018d71004e00146d880171b5210b42758f4500d61d9c0099502802f53746d886911b5e02340018d71004e36ac2138471012a11746d683bd01a2364401b801729da447c2518d8b077a01340fd851c802f36bc6d584711b62109c34880051b661644254881d061235ec8eb8016806f36bc3488db11b5611c40018d71004e109c04a845d1b5a023401b40d188e2000c6b88027084e025422e8dad011a00142ce94c310461e840b7955302aa034201bcdaf1b6236ac213847109e20ef43488005000236d401b8db30b2212a4410880b102a101c2a284ef1eb2033a01bc48d006e128a071c001007e0ef41fb8f8f01d6038c32b9353038a03da075c0011f1e00fc1de83f72342128a071d1a108a9036662e825c81a3362ca768db2818b0ef420f94d6802f046c00b95568183000c6b893eb0f0a1d942319126817b000c6b880ad000a36c4797808b1b5102de0008eb50906000c6b887931e3602dc6d18efd04ee0cfa05bc0031ae202b40a78793024e15240008eb5016236dc05b80bb8a2636aa05bc14f00ba012c23f94f28163001413c82851b4601b46d3408b877a0ba2036c08f1e0d014ea0e93091e5d00ee6c580ad0aa6049a018c43907e100a66d8800f886236d2005cdb1000f10ac6da4003805a000c6aa8007027a1cec2d740078006355401d802d0002352c0038485087601d488a84be800f36ac0058da9076636c402580031aaa04f46c881391b16053c02e8143007600b40008d4b00ea) (ReplayFast.packedGroup 6 0x36440068dad001e1e143c387910292049c12f85531b663e8c24a8db704ce09b46d182491b41003e0ab80031ae236ac00295952741002600780131aaa00546d4803f0022002479c800f1b5e36ac00b84271b61005e0068dad0772202c0078daf0036567a004c00f001236bc2ca809102aa00143cf816e802b003c0048daf0b2a00346d6847902aa001422c80150122129479b8822802300240078daf0b2a02440068dad08f2000c6b8841f002236a401783b508b212944108801282236c2008c011087236aa008c41f001e00246d78155001a36b400283b91b6213ccacf880d0f423cfa007cdb1002236a40068dad076a000c6b884eb001200946c5801d005200c400b85491d3a003c0048db10b2600340028001296225bc9a08c2f1d2a36ac3789013187201242a79138803b00346d680111b5200240018d7109d60ed4002841f08764d046d54017802236a40048db1000635c42758593000a009c419801d083e005c2a0401d9b62009c41980031ae200346d68009002236a40128d8b08f213ac2c983b5000a00046a58029006215dc2a088410846205c6d58443090a118400e40318ae600346a584f109e640746d584851e86106c1e2901f0aba4662013c00d1b5a00446d4800908f20ed40008d4b100e1fec41f941d088615dc6d58461002e121400ecf3b097e00746aa4025815a154ca8f91232829006e0208008802f10ec0208daa8023006c6bd80031ae2002400b93eb0f0e1e7c002802500ee54842c78011083e00346d680010182355473984bb097a0aac24480a0804b002400d8d7b002e000c6b880ab001a36b423c815502c6018400287d101120b3c6aa401789e213e400b401b801a36b40048479000635c46d88593003600941a78d8a804b00e4008841f017e009c6d583bb249a0092013cdb1000e004200dc4f109e6005e8348daa802336c4004815502c6000c0028593007210f43ba8121002205bc044808f1aaa368caa78e730556005c25d80bf1f9100460048155001a36b40018d710f3a1e4401d879d0eca0044001843d1ce600e4aa781630eea048405f8017801a36d41068ee12bde3dfc831848509a2426c93b84ef18c100466aa8017000635c412c8d95003644bc7708da28013058c6d9800d1b5a002423b8dab08de36bc0138db1000635c421d80111b5213ac01485071ea23d0c71980211b6a30e407481048053000c6b88db109d6058c0068dad000a35ec09080ab21c200cc6aa40279b62000c20f8011001e36a2008c0310ee900266d98163001200446d78013006e3552008cdb10012107c6d98163000600440338da8802336c40078009802236dc0138da71b6600040328009008a45f413540099b6236cc0b1800d1b5a000c6b88009009636ac0238daf002635540148da909d611640294047809636ac0238d7b1b62000c6b89417087636a427588d680cb36cc24a8d4b012202240478daf1aaa368c352827120c901160088db7004e369c6d88153001a36b403087710eca1dbc3cd80651aaa1dcc40080051d5a01b479f858f1b4636bc261843d1b6a01146d4406582a6000c6b8800500260964036816d046e368c1c68c648023009c6d381531b66058c0068dad00c2000c002865b04e600446d480651aaa0224009806b0eea0484a0b8dab00960ee4760847b04021e6c0368da280d7107c0328d550026000c0088da91b6236cc0b18067800200e402c8121282e001c6d54065802236a40138da704e636c46d98163000600046a580291b56012c0328daf090e39cc21e83692a1a167c25e406582a600346d68061000a024479a402988723d2c29b40119b6200346d680031ae213ac0088009009636ac014805308b236bc21d88d680a700346d683b5000635c4017800507c6200c3c080d4806711847a640119b62003c6d880271b4e000c6b884eb079e00440488089011e36bc6aa8da300663dfc6da80450ffa201c83f8dab0876081c6ca85ef296501160068dad076a000c6b895790bae3d8c6ca4011801a36b4030815304e60ed40018d7109d600bc00287730ee211ec3bf88011da21e6c1f184611aaa00cc78a823700da3cbc6d1801120c64e646d040279b6600040138f531b6d009e0228db30002009c24390291ebe368c6d0826d001a36b4315865b000635c46d88da909d636d4218869500a636ac21d95e3210a30d2029d07f0be63a22022cdb30002009c24390291b4236c40b1800d1b5a000c3ba8121282e36ac1dc8db508563d4c7af8db7213636942778da308061a547444017802e36d2013cdb11b5e00046d980131aaa3d4c6db8163006e02442ce80271b5600346d683b9008a36d2026c45928250116349840310162084a61402780023d4c6db800d1b5a124401380852052097c13b8da11b46290c34b8825064e20dc6d4866b077610e47ab40379b62000c20f842d084e43846d48dab00633d2c0904027801a00048a690292135007688a8f14801b009c6aa8033006200340338da8801b00c41e1848b001a362c00e8db302b6000c6b880ad1b6200147978f270ef500c600e8db31b6236ac0018d71001a362c05680271aaa001402980e31b5100760138d551e2a00746d48557091a000c6b8800d1b1602b46d880051a963cbc3bd878f006e36440188453138a0f2c2a4812702ae05646bd8da7061e3a7a01bc0031ae236c40068d8b015a)) (q (ReplayFast.packedGroup 6 0x241a03ec0590ad204a4473407b80b2032c43b87c100b6017c45880ed00f304a402c4077915a159c4574075a21a01b2037ca8d2302232a036c8d10ade2352035c05b00be49ea034ceb724210166738805880cf241c2b388f680cb15a44774059920215bc476405580c2016c6b38d5680a709bc0ae82ff06ee53a201ec6f922a500ce0168001005a033c01e8055030a14cc02980590e0e05ec43b887d0faa21643ad80650a660c849118bcb025243149ae86db034e3b9c17082e7057a13a46368b7b08b60d740638333155e072437e803309bd019606780490e9203845e5812901660a5c9ae4055807a411c2b48567005a033c5e5812900aa075436d8b9f034e1b8c5408ed50e0e2bcc43b87d510b23b9c1708b670d7a0d747368f20807b00f4823805999de146c662403d805a033c01e84e70ace061482a403d8b6a00f42e9802d019e015437185250e0e21d489c80230df24d74a23805900ae14ca02cc73b0ad2133450086c127ee58941b482bd230e2d9a02ad2511961014e299934f2445013e000802c809b051c0a296288097013430e804b1681013602682c701de33fa026c6130c2e0b1c025c0ef1949011e1eb946528d5011602a89c3137218742e5404386d256da020c023067500fe074870680771b943eb887924220d64383403980fe0e241e3830c806f07dc88440358c3a1a6a019c5c90b1500ae36a818e804f1b6c0b3402186d2071a00fc28f0701004e0648c2a8023007c8b1400d8c2e1c1c43b887d0f821d6c005ce032a0e4b2a004c6810dea002c00940078e7a4a34b0d4005abfa42349d44003aa2e47fa000ca7315fe15f439d800102fe04cc38785610d9a003407d8010800357542be93790662000c31e80490afa008c2e58005001221bc81280070d9a15748c5841d07160a040bd833b0bf20002004c003013a3f1a003c023066218f4024857d10de409436686c30aba1c3c8c5841d203a405c1ce817b067604d488a83491aca28aa002c0030afa1cec56e87328007000c198857d0e7600148f091530e663dbc366865b0aba1c3c220841d091e407400481e5277601242e5806f0042009c9ef8e4f00aa001c2fb8d751afa042c6ec4027892e01242e5945500920e545a39033237500868f08023023e0cea004c57d0e762c72002c57d0e76499c2be873b167e0cc42be873b204a1b3438790170042020c140817b026a169c81286cd0e1e04dc361873b0e4215f490a802306620cec437855d083a1b2c00180270f66001432c8629009e1dd40808009031a1fac6eb8dbf1b9a358c015876a800b0cec00095a7009200142e54021a04a1b3439d8020804f1cec01391950066575c81240338afa1cec59f4027814615f439d91530e661b3413c92090ab9000e2be832302f6000a010c5d50109000e2be8003242a0cc439d8733204a1b343879017141201242e5886f083a008c19d8021013a021414080088043020c0968f88800715f439d848f10d61cec88b848f00fe4d7c006857d233a1a2420e8283050a0fe48ac865b08821cec22892930b4e1b343878123066201242e586cb00460fe40b1857d0e761ecc0109179055e05ec19d85eb0092069c01380030b7218b45d7885b10be1f5c3fc803314e23b9c5ab4033a25a1ad2010c0212cd900c630b861b2bc500be1fc802c80530bd4065402780922a341a88edb175900969fa8fa8803f19341828a08803b1c84364834c8037194c36d90b88033438405c401381ca004a00bc64f05e23da200ad0210059004e2df864f0416417c2f44011801a3f0a007cebd07121cc2006c57d204a0a148a9400b8e7a45ba004c001000b17e41b740039a123752000c00b29ba36c40008daf001600346d680031ae200146d4802f076a10b422c84eb07c6437c3fe88030a921fec41494db0c5236d406785470a86163c27880868003002c21d94b9001610ec0048d910002003c0bd8f3a801f000c6b88db11b5213ac005843b001a36b400290e11aaa11844bd400b801236440068dad000635c40028dab08ee002c007801102361dd46d48db109d6438c4c688091b6a41b43be899b1e5e03a40548e9e802300346d6800f1b560054a0c880b1042203441488090ffe00246c880110b1e000c6b880131aaa04d40a08daf001611dc00280011d8a36c402685451b5236d4a6980cf01d2368c3048e9f040e02d47874015801236440058dab083e01a2008c0091b22004c6aa8141026a36bc00580011d8a555c03a82a70085003e27880091b22002c6d580010236040c07f8019004201640c495571b6213cc6d985a3014a10fc009801f1aa9002e6d58d7b2b2a001c6bd800d1b5a36ac007800b2831003e0018d71015600346d683b908ee00246c880050002352c404880d102e1e2422280f522624904a3e862905f636cc6c58da71ea6426c092901706960e7c39480f0800f35ec0068dad1b56001c6d484611aaa000c6b880ab001a36b423b80091b22001409a8d8b1b62055c21184f71e5e00d43bd40079af6003c6d78dab00123644000843d002236cc0af8006802316844bc40079b6213dc0018d71001a36b400293a10f1620440039418801f000c6b880ab001a36b46d583b9009600246c88061000a000422e84591aaa36a47c781351b16055c00780931b4609241268db11b42365427b8e4103223cf2007c157000635c40558dab0012) (ReplayFast.packedGroup 6 0x347c886800700ae26aa003cb2517523302002d10d01962cb415f8a3503621cf490990f50fb21f4c2e588451db21bd40178d25000a2e5c1be92950e5e12547868006805f1bd439e8681234e0fcc39780dd06fa3862015c023056d00a6016816b0091005e687856d1911004e3998ee10b59004628291b6801301640098877001200fc37088e9212600aa004c01310ee00ac02c8011005e00a43728e0b0e0e185c31188e9001200f4a0483f3112a104400b92d2807b002401780590052004c43b86e50e0e185c474861d002200aca0488a0801300bc02c80090052004c43b86e50e0e185c47486230c3a1fcc015828f07220dac01e95d304c647d44869527120500f602c800900261fcc014802f051e0e441b588770046016c02f82430f861b94383861711d2188c705802b0e0200ec454826323ea027a017c0290056029c02c801310ee00bc47491f90056008c4898e87234204a445281a700d100be02c801300221f7c015802f0046502434091a71d0e22940ee81eb00d64b6c489836b0c9e04a40e88fe1238e4aea017c0db0055004602c8009005e22d400988770dca1c1c3f9802b007a0e441b58055119a1ce433887e3002223a48fc88c880ab0164004802f116a004c43b86e50e0e00ac1c6861d0c2e232447494f705f900f6015800900b20a1ca0688cd051e187444991a1119100be00988770fbe00ac02c800900be00bc37283010ec21c1c0ee8287007a008ca0691a71166185c474403d80be0164004802f00ba3a040d38e070fd200ec00988770dca1c1c3b082870fbe0c040ee802b071a1c04a0691a706ca1a8a017c02d000202ca009c03d11ba00f400985670fce00ac4708023115646041c188c28027015403c802f0fce159c0d380230faa074445588e12302022400982e6805f01543e0800900b6017c44d8243005e23fa02ac8e70f82016c02f889922ee008c455403d8ade00b40008064805700ac475856f11f500ae016802b1f62216c43c8054805700ac474806710ee21643f3802300c2017c01e806d00dd00f601e86db005623a4033887710b21f0402c800900b6017c03a8243207e228c8ba835b1e42089a03ac02f00c2017c48a806d8b7218ca01ec02b11d2019c43b88590fce008c02c8009071a0124030805f122201f481f85b9070a244c88886348057019c43b87e700b200241c68049004601b4015891100fa0e1403a402b80b200241c6804900f6022c1698eb9011a00f40d982d30df24a1ca7390e50e320c6c01582dc807b0164004838d00920b4c75c84c710760174030803d0ae615642aa8075121100f602c8009071a0124011803d025a037c0438076811701640678009071a0124030805f01163ae4945812903a2070ca028dc923da3632046c5bf03ea0e8a045ca2500b200241c6804905ae033c030805f01160c1c094965f22ca0f0c6e4408b80b2033c02f8dc080db019c43b806d00f70164004838d00920e14011804f00f5021e3f3805900120e34024918100ea23ec465856721ce04b4484407590b20ac432d9317005901b602c8009071a01248d9805900da00cc03388770fce008c0678009071a012402e805f057a0b4c03e8129034e46f41a288a680db019c43b805900120e34024802d00460004aed807a80cf00b402ac059019e1c2c00dcab90065002602a805900da01d406588bf0dca002400d837b0e0d0026004805900da0154489910d0195015602c82230046002402a88b300b201b4033805d00be3a044668357265a3b544604067804622cc02c80e9053623040d381cb00d2229202ac04f00da01646108e55048e01e403380cf01d201441ba8e271c4a39cc474819700a9019e0368c2100b2091c03c8e5500c2016c02f8ecd1abe53146b4400980b201b400d8087007e032c027800900cd01a602d805f00d1002602c801b010e1c1c30b88e929ee0022043c0590dc223a400d806d010e03a4385808b288a00ca045c06d1e4a00b2043c0590dca00a602788bd0ad222da00ec64f0639002600d806d00b21c1c0678617001223a200dc06d10ee007400d80230fce021c014808b118a4604456408b8fce15bc4559181118500a60148058810f23dc2b788e680fb464c458407b8fce01dc03e918100f501f63f388c5230201da00dc02300fa21dc42c87d50116006c02c88b3010e2302045c18325e622cc48a8079034e018402f91e905c101f603e802f1199022644987c100b6017c076407d804621dc3f39181005e3a1a03dc567118d007643b87e700da016403a80cb00f601f40e0873d004608dc8ba8361122222c48c088c906fa089400e40878446484203ec85900c2017c31992c505621aec35e88e90cb620ec3f3805d00c2017c39e86f5216a1cbc2b9836b06fa15541a3804f118d01ee02c80cb10ee21643f3805d00be01ec96282b111d2196c03e88bf11420f9c39e86f522de232203ec0590252069c01188590562196c02f92c511d21f9c03e888f0e7a1bd48c0872f06fa224a03ec7c100b6017c122407b80b2032c03d88a122ea224409488770faa069c03e889d010e1d242b2889e810f3f94908888e80fb22642b68001113d01ee03e802300f501f602c80cb10ee1f0402d805f048a069c03e80870f82017c02d8245034e1f9c8c0805901961f540948363117e23244738e7f025a15b4064814703022432043c0590252))) (q (q (ReplayFast.packedGroup 6 0x4e009802c805700a4094802b0e7a0df494a872f0076037c1c382cd02fa38da015c02b005204a401686db009e0d8c790803b155e4324765824f1d4a1ca4b02402b830200b2014d10d0196026cb1040278e621254397401383021cf4b0280270b06004a013cf0d29e9005601680012471000e0138bb300062f8400a8bdd0c322b4c374870710ee21245e1936317b6008c094829714c9005600a8be300062b4c3728be1004e2ecc311870710ea1f74024802314ca00a41b592db03ba469a014c2630059009e0138e7117c5009e0148ad300062f84024864f0252069c01182471ff207440e18a6517863b542b4861717ae2f7417e82db004d00a67388be317b6000c5f0861d15a61b943838875005a008c0008ab914ca0bb415f95af0d8227b42d9802917b9000e016802b1ca22ecc01a8be307f22f6c0018bdd03b242f201ac6d9222a00ae1fc8bdb13da008c532802b17c6000c5ee85b3215e2b4c811921317aa1f4ca53800117ad00ae0118bdb00062f7430983aa8007008c7918be3005a0fe45ed8a65000609ec02480cf005621dc2ed8e5113d9000e7918be3005a0fe45ed8bb30c422994af689ed0bb621dc3f18677216e1bd49b28ab1000600ce074870b006a00cc8498035007e00dc00083a6806f00fc074870b006a1b8437180372c6e33da01bc03d01d21c2c01a8ba501d21c2c01a8033007e1b7c380864f006e147a01ec03d007e1b8c01a80e90e1600cc01186e121262aa201ec0e90e1600d4019909301d21c2c01a803f0dc21b8c35c86b7007a0b8c3ec883d0bb2139c65b403d89d232da01acab9005900ae01680e90e1600fc370800100564d94199402b806619c432681cd078d0076908801d0ace2b2200fc02d002f0004820400986d219440008f21235e0144362872d2b4e160c1a94005800a00247389040801300240158ad1003e00d40658016803f0fe489c84b306c63a945b8801e806b0c94154401f9cee4642004c02b0012007c0658d1d025200d401dc35706fa0d0201ac01f0196347409481a71656008c55a8d151ba6331a00fc2f5001300241a180cb1a3a04a400f8ab919e1007e5ca8023156a069c77387db1102061400f870880574314015802d09660c5402493f51a6500ae89c8c1d07f2570200fc51b198d004655a8a33288e3472004d28f1a2900160028011048e002200ed211022500267388005002200740159139005a007c30e80090222061439d8691006a2ae4299803b00730d6c39d86f9070a07b48fb8313042e160caa14009803e015c0d38185003e00d430e870711021fe439d8691157214cc01e86f900a20f1c0ff8009010612b42c195f90b5a0dac0b18393178d0026011836900a207fc1e386f905f614cc30e873b030a1a44042800f071254fc1a9865b072e0a0c12a8257205e01cc38d82390072334c16b83b123ba46340b1800905ca3a446b78d731aee06b4029400980121c1c43e884310ea0cbc4a181b5178e0ccc11a8e9303264fdc05789a280a301fc04090cc807b1cec01dc04900823534021403586d21874383887d0eb61cec6bf9625092e3d5401a82870cb654fc024821f1111007e644856f198100760c38247002e3eb406540119ce21d02002ce71000a4102006c35d1e410016002803d00560c7cad78011003e196c0068bf5007603a400e403bab5e2fd40248b250c521a0402886171a31003609481a7007601247b48681042a083c006403b8df20b4c1c293cf03661b6c733827f0dae3ecc0619500803f00ec37c82d3070a085c38b8719250e007c0948ff9017e4f3a00fc73b01d256bc5fa801f1a1d00eead780490c5200ec5fa8b25051e014430b8d1923ea0fcc8d3840f03ba01641b5805480b33db496d4055a89a4c5c2c6405180121b9414795af120a0cf476a875922261c1c81e8f55035209cc1b980c910ee220423a87c10ff244b40b180910eee1efc10d824300c620ba01dc04902523f8450481a70a26083c1f9800d80762b5c5938051001900ee01d8ed50f86185c7018bf6802300ac3489139176e1b6c147805501d2033c018829b15ca193c2e08c4b034e070c0e88f410dea1a04ab583f306d61cd48e380111c7101565db828f2272007432d80590e0e1d641c0836b1892015439d804907ba193c1ae91ae80b31b943708ae52516312a00ec28f003a40f202ac6f90e5e1cec1c08c48807b39c401580550079015e30e8584807b00f451a8d1f172e2ff40d882c1051e572c03890f5165a349484985ca80ab39c4015803d063e56bc5e5403d807a04a4820403d834e00f451a8b9717fa0a3c038802f1a4900f60d38055007a279202ac055005e2d3c14780cf00921be41c0899d005a18bc3834055834e00f677387db1102070c01e870700a30614016401d87022672002c02b1ce20014627805116ba0b0489c86db0e7a0d8c60e8129034e0b843ed856d11021c844ce801c80a344e436d8e71189e1cf41be83570e42193c094886325850016002805120820df41ab873d0252070c96181d31ed2218a028c00506c6410409481a7038600bc01e8ed500aa015c028910d13b5015e8868aca80ab4cb459440518252069c0e1803d1daa00bc11983630db61cf410887210bca371c7738dc10fb20c943e2920b15ed00be0e1864f0b8200bc7b4403d819e014432785c1005f036417540079dce3b545654005800a) (ReplayFast.packedGroup 5 0x840008223001500fe01286e30dca159c582403d804a00ac0068567005f009401580210e76004c00b8023000600f4371802f1616286466c8a99051e0a443808021008e469c13181dd06d60162017c0210002158c383802f10ed00f65098cbb152656bc65a400d8db6193c0064025802e00941ae873b05a6461c1c280271f861cbc32d803310fa1d6c074803522e21a6a01ac02100024312012c035004a00cc43b87d501d2008439d80010026005c0948bc7218a069c1ee8ee7045100d601980e900421cec0008013002e008c74380350ace00ee1bf8a68806b005c01184b500290096074803310ee008c000802f26ba491401b85848043005c01a803310ee00949fa801729820004011836900420d9c9a58fc3010a43340fe8aaf29960b2c15a80e6806b530439d8001002600ac1e4867121a2193439681a3202e0d4c0bf92ef15660d747b34025806a4fd40748849002e53041fc800100464d2c7e18085004a00ec9ae923f248a00dc83c403b875e0f3408e80990e3a432201ac0e907f20004017c02326ba2f2c2ed937c8053005c00183dd1429003e396800f0d1d005e011802d0002005c9ae401f8ae604ba00ece751b3609a41804017803e005c016800100520074016873b0d86010c017801f002e00b400086f9006a00de9218bca805f007c01680010df200bc09481a7006b47bc059402f803e00b400b8001005314c401a401f8dda007a00ec6ed0dee1bd437c802d002e00040158af1003a00bc2e580290dbe00dc89c905907b6185475382bf0b7500de0168001002e107c01ac567000900be015800100464d82015c0130091007601683f900021bb4223802d00021bb400b802326c200b400086ed002e1be42dd802d00021bb437b8017003a159c679401d805a1bb437a85cb0002005c00e865d2085007615f86ed0dea172c01680010dee2bc436f801d000a349430c83fd055900762b38017805a1bb400b802d00561be436180130092193c006802b02521be40098049006a00b4000802e80171c1c43b887d0f821f543ad800b1dce0072005c9cf00163a1a01ac02d0e76445c015c02d00021bb4820802d0002495437c80130dbe00d43848877009200b439d80010dea1b0c011802b008644e431080370bb64d7201bc2b9143500d637c8013009200b439d86f70d86008c01a804300564b3489c8179052500ae016873b0df2004c02486c30086008c00086df083e00ac002870710ee1f542b4935d264e02ca01ac02d00022f2a015c02d0dea1bb418a8046805316cc2dc8d3e802700a4123802d009e00ac00980810405004e0158029005a04a4027801313be0d8c14e8aaf05ed)) (q (ReplayFast.packedGroup 4 0x1a24b1240098e76010c3628fbb0011001e39d802b0086004c0b591170e021a8c55c800700820114081804b1a91001e32880010e26020c344821f0345001639d8003222e008400080130e02001420f8007019e03a40b586a2800f00040028003000e002c00d800d81f2000c20f873b222e008400883ef00190046aed8038801b000c000805103fe2ae420f873b0006008c1b48013002e0c0c95c835f014a0062005c1ed000201441e340078002001420f873b000600ac0218ab924463542001c0210002004c00b80250006061400580110e0e21dc3ea800d003a007c00380372421007e39d8001004600ea00ec0130002000c01080250016061400887070e7600a2006c73b00022b5c1ee89da800f000400285310056003400981850e0e21dc3ea8007034e53c41e785d311021fe443a87dd0fce18a45d4911301a6007c4f2801d13e1007e0068875106221f44098001000a1cec1ee895f15720bf45f28bf706aa007c21a401180420094001800b0026008c0008005030a00ac3148e87165600446638bfb14663b5490d85d3001a14c40d7887710ea22045ca87e70fba1fe400e400b8002001420f802b0026188c01886211a3a348400682fc80072ae401a803d004a00ac0008013007e159c01780030c2e0bf41994003804a004c00180230056) (q (ReplayFast.packedGroup 3 0x21f43ad800b003603a4002873b0002005c007817b0e2635fc0cf90c92a7e0e24141849700e6196c188869b009a159c8608e8710ae2e12007c0030e7600840038009001a002c00d80e9000a004c00b800f0106009c2c1836b032a058c2b390d50029003e0018001000e008400880510012003455c800b003603a417d873b0026005c007808506a654fc1c482830622372c6f38db9075a363a006c73b000255b4a8e8f3100224332004c003000e002c00d80e90e76445c0069138800f000c0158ab900121a1c00980170042000c003873b0056010c0b591170e02006489c83031a9e01041f793df06bd00660158ab90012) (ReplayFast.packedGroup 0 0x5a00047389041005a0084001802306d2001c004800d0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31566 : (runProg 6 (evenMask 217) (s31566,get4 s31566 0) p31566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h68 h69 h78 h79 h84 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R (R Z5258 u102 102) u106 106),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z1787,Z5633,Z1787,Z1787⟩,Z2651⟩,⟨⟨(R u71 Z322 71),Z3864,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5363 u102 102) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z5720 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z2862 127)⟩,⟨⟨(R Z543 u67 67),(R Z4583 u106 106),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1363 u28 28),(R Z5461 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2226,Z5803,Z2226,Z2226⟩,Z3071⟩,⟨⟨(R u78 Z800 78),(R Z4852 u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u127 Z1586 127),(R Z5546 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2433 127),(R (R Z7255 u28 28) u116 116),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z5275 u106 106),Z1054,Z1054⟩,⟨Z1819,(R Z5657 u102 102),Z1819,Z1819⟩,Z2680⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4231,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u84 Z1213 84),(R Z5380 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2047,(R Z5740 u102 102),Z2047,Z2047⟩,Z2907⟩,⟨⟨(R Z595 u108 108),Z4775,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1423,Z5479,Z1423,Z1423⟩,⟨Z2248,Z5829,Z2248,Z2248⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u65 Z854 65),Z4870,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1646,Z5572,Z1646,Z1646⟩,⟨Z2489,(R Z7568 u28 28),Z2489,Z2489⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5299,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,Z5675,Z1871,Z1871⟩,Z2761⟩,⟨⟨(R u65 Z427 65),Z4359,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5403,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u102 102),(R Z5762 u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u78 Z692 78),Z4810,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5500,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2264,Z5860,Z2264,Z2264⟩,(R u126 Z3302 126)⟩,⟨⟨(R u84 Z892 84),Z4894,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5340,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,Z5698,Z1931,Z1931⟩,Z2829⟩,⟨⟨(R u78 Z478 78),(R Z4523 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5443 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2140,(R Z5781 u106 106),Z2140,Z2140⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z725 7),Z4831,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),Z5527,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6988 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3341⟩,⟨⟨Z935,(R Z5224 u102 102),Z935,Z935⟩,⟨Z1732,(R Z5614 u106 106),Z1732,Z1732⟩,⟨Z2592,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2592,Z2592⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R Z5262 u102 102),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨Z1793,Z5638,Z1793,Z1793⟩,(R Z2662 u116 116)⟩,⟨⟨(R u7 Z336 7),Z3881,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,(R Z5367 u102 102),Z1184,Z1184⟩,⟨(R u71 Z2013 71),(R Z5726 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z2866 127)⟩,⟨⟨Z547,Z4635,Z547,Z547⟩,⟨Z1373,(R Z5466 u106 106),Z1373,Z1373⟩,⟨Z2234,Z5809,Z2234,Z2234⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z804,(R Z4856 u102 102),Z804,Z804⟩,⟨(R u127 Z1597 127),Z5551,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2441 127),(R (R Z7288 u108 108) u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,Z5282,Z1064,Z1064⟩,⟨Z1824,(R Z5661 u102 102),Z1824,Z1824⟩,Z2719⟩,⟨⟨Z387,Z4267,Z387,Z387⟩,⟨(R u84 Z1220 84),Z5385,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2055,(R Z5745 u102 102),Z2055,Z2055⟩,Z2924⟩,⟨⟨(R u78 Z631 78),Z4782,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1427,Z5484,Z1427,Z1427⟩,⟨Z2252,Z5838,Z2252,Z2252⟩,(R u127 Z3256 127)⟩,⟨⟨Z869,Z4874,Z869,Z869⟩,⟨Z1655,Z5578,Z1655,Z1655⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7589 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5315,Z1105,Z1105⟩,⟨Z1909,Z5680,Z1909,Z1909⟩,(R Z2770 u125 125)⟩,⟨⟨Z440,Z4399,Z440,Z440⟩,⟨(R u57 Z1251 57),(R Z5421 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2086 57),(R Z5766 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4817,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1475,(R Z5510 u102 102),Z1475,Z1475⟩,⟨Z2295,(R Z6194 u28 28),Z2295,Z2295⟩,(R u126 Z3306 126)⟩,⟨⟨(R u84 Z902 84),Z4901,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),(R Z5601 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z7676 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3545⟩⟩,⟨⟨⟨Z270,Z3830,Z270,Z270⟩,⟨(R u7 Z1141 7),Z5344,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1939 46),Z5705,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z2838⟩,⟨⟨Z493,(R Z4535 u102 102),Z493,Z493⟩,⟨Z1317,Z5448,Z1317,Z1317⟩,⟨(R u46 Z2149 46),Z5789,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3033 57)⟩,⟨⟨Z777,Z4835,Z777,Z777⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5533 u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7025 u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3376⟩,⟨⟨(R u84 Z945 84),Z5231,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1738,Z5619,Z1738,Z1738⟩,⟨(R Z2608 u116 116),Z7798,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z5266 u102 102),Z1032,Z1032⟩,⟨Z1799,Z5644,Z1799,Z1799⟩,Z2667⟩,⟨⟨(R u7 Z343 7),Z4195,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R Z5371 u102 102),Z1198,Z1198⟩,⟨(R u71 Z2021 71),(R Z5730 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2878⟩,⟨⟨(R Z569 u28 28),Z4679,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1388,(R Z5470 u106 106),Z1388,Z1388⟩,⟨(R Z2239 u108 108),Z5818,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u1 Z817 1),(R Z4861 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5559,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z7413 u28 28),Z2459,Z2459⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1073 u69 69),Z5288,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1832,(R Z5666 u106 106),Z1832,Z1832⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u1 Z398 1),Z4291,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5392,Z1224,Z1224⟩,⟨Z2064,(R Z5753 u106 106),Z2064,Z2064⟩,Z2928⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4790,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1432,Z5489,Z1432,Z1432⟩,⟨Z2256,Z5847,Z2256,Z2256⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z882,Z4884,Z882,Z882⟩,⟨Z1659,(R Z5587 u102 102),Z1659,Z1659⟩,⟨Z2507,(R (R Z7593 u28 28) u108 108),Z2507,Z2507⟩,Z3500⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3786,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1119,Z5324,Z1119,Z1119⟩,⟨(R (R Z1920 u69 69) u102 102),Z5688,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R u126 Z2807 126)⟩,⟨⟨Z456,(R Z4427 u102 102),Z456,Z456⟩,⟨(R u121 Z1271 121),(R Z5432 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),(R Z5771 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z710 7),Z4821,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1497 u125 125),Z5514,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u46 Z2304 46),(R (R Z6694 u108 108) u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3323⟩,⟨⟨(R u84 Z906 84),Z5200,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1714,(R Z5605 u102 102),Z1714,Z1714⟩,⟨Z2556,(R (R Z7728 u108 108) u116 116),Z2556,Z2556⟩,Z3550⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3837,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1148 7),Z5350,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),(R (R Z5711 u102 102) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z2853 127)⟩,⟨⟨Z509,(R Z4561 u106 106),Z509,Z509⟩,⟨Z1336,Z5452,Z1336,Z1336⟩,⟨Z2189,Z5793,Z2189,Z2189⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z782 u14 14),Z4840,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1558,(R Z5537 u102 102),Z1558,Z1558⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z7097 u28 28),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3384⟩,⟨⟨(R u84 Z952 84),Z5239,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5623,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2613,(R Z7810 u116 116),Z2613,Z2613⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5271 u106 106),Z1046,Z1046⟩,⟨(R Z1814 u67 67),(R (R Z5653 u102 102) u106 106),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2672⟩,⟨⟨(R u71 Z363 71),(R Z4211 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R Z5376 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2036,(R Z5735 u102 102),Z2036,Z2036⟩,Z2897⟩,⟨⟨(R u68 Z574 68),Z4771,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1392,Z5475,Z1392,Z1392⟩,⟨Z2244,Z5823,Z2244,Z2244⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z843 65),(R Z4865 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1635,Z5566,Z1635,Z1635⟩,⟨(R u46 Z2467 46),(R Z7508 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3449⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1077,Z5294,Z1077,Z1077⟩,⟨(R u68 Z1848 68),(R Z5670 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2751⟩,⟨⟨(R u65 Z418 65),(R Z4329 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,Z5397,Z1228,Z1228⟩,⟨Z2076,(R Z5757 u106 106),Z2076,Z2076⟩,(R u57 Z2941 57)⟩,⟨⟨(R u78 Z683 78),(R Z4803 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1438 84),Z5494,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2260,Z5854,Z2260,Z2260⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R Z886 u20 20),Z4889,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u1 Z1672 1),Z5591,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R (R Z7628 u108 108) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3803,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1125,(R Z5330 u106 106),Z1125,Z1125⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,(R Z2821 u102 102)⟩,⟨⟨(R u78 Z467 78),Z4485,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1279 121),Z5437,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z5776 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z719 7),(R Z4827 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1533 126),(R Z5521 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2334,(R Z6967 u108 108),Z2334,Z2334⟩,Z3333⟩,⟨⟨Z910,(R Z5212 u106 106),Z910,Z910⟩,⟨Z1724,(R Z5610 u106 106),Z1724,Z1724⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7750 u28 28) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3860,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5355,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R (R Z5715 u102 102) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2857⟩,⟨⟨Z529,(R Z4571 u106 106),Z529,Z529⟩,⟨Z1340,(R Z5457 u102 102),Z1340,Z1340⟩,⟨Z2207,Z5798,Z2207,Z2207⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u78 Z796 78),Z4847,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1580,(R Z5542 u106 106),Z1580,Z1580⟩,⟨Z2428,(R (R Z7168 u108 108) u116 116),Z2428,Z2428⟩,Z3390⟩,⟨⟨(R u84 Z997 84),Z5249,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5628,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2632,(R (R Z7828 u108 108) u116 116),Z2632,Z2632⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R Z5259 u102 102),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨Z1788,Z5634,Z1788,Z1788⟩,Z2656⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5364 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),(R Z5721 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2863⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4599,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1364 u28 28),(R Z5462 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2228,Z5804,Z2228,Z2228⟩,Z3079⟩,⟨⟨Z801,(R Z4853 u102 102),Z801,Z801⟩,⟨(R u127 Z1588 127),(R Z5547 u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2435 127),(R Z7256 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,Z5277,Z1056,Z1056⟩,⟨Z1820,(R Z5658 u102 102),Z1820,Z1820⟩,Z2683⟩,⟨⟨(R u71 Z368 71),Z4239,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1215 84),Z5382,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2049,(R Z5741 u102 102),Z2049,Z2049⟩,Z2908⟩,⟨⟨Z599,Z4776,Z599,Z599⟩,⟨Z1424,Z5481,Z1424,Z1424⟩,⟨Z2249,Z5832,Z2249,Z2249⟩,(R u127 Z3246 127)⟩,⟨⟨(R u65 Z856 65),Z4871,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1652,Z5573,Z1652,Z1652⟩,⟨Z2490,(R Z7578 u28 28),Z2490,Z2490⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5300,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1893,Z5676,Z1893,Z1893⟩,(R Z2766 u125 125)⟩,⟨⟨(R u65 Z428 65),(R Z4379 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z5408,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2081,(R Z5763 u106 106),Z2081,Z2081⟩,(R u121 Z2949 121)⟩,⟨⟨(R u78 Z695 78),Z4811,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5503,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2266,Z5863,Z2266,Z2266⟩,(R u126 Z3303 126)⟩,⟨⟨(R u84 Z894 84),Z4895,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),(R (R Z5598 u102 102) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z7651 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3530⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5341 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z1933 46),Z5699,(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z2831⟩,⟨⟨Z480,(R Z4525 u102 102),Z480,Z480⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5444 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2141 46),(R Z5783 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u57 Z3021 57)⟩,⟨⟨Z758,Z4832,Z758,Z758⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5529,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6997 u28 28) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R Z938 u20 20),(R Z5225 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1734,(R Z5615 u106 106),Z1734,Z1734⟩,⟨Z2596,(R Z7767 u28 28),Z2596,Z2596⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R Z5263 u102 102),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨Z1794,Z5639,Z1794,Z1794⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 Z337 7),Z3997,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,(R Z5368 u102 102),Z1191,Z1191⟩,⟨(R u71 Z2016 71),(R Z5727 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z2868 127)⟩,⟨⟨Z550,Z4649,Z550,Z550⟩,⟨Z1379,(R Z5467 u106 106),Z1379,Z1379⟩,⟨(R Z2236 u108 108),Z5811,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z809 u79 79),(R Z4857 u102 102),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1600 u79 79),Z5552,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u127 Z2444 127),(R Z7322 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1067,Z5283,Z1067,Z1067⟩,⟨Z1826,(R Z5663 u106 106),Z1826,Z1826⟩,Z2735⟩,⟨⟨(R u1 Z389 1),(R Z4271 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),Z5387,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2056,(R Z5747 u102 102),Z2056,Z2056⟩,(R Z2925 u116 116)⟩,⟨⟨(R u78 Z632 78),Z4786,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1428 84),Z5485,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2253,Z5839,Z2253,Z2253⟩,(R u127 Z3257 127)⟩,⟨⟨Z871,Z4877,Z871,Z871⟩,⟨Z1656,Z5581,Z1656,Z1656⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7590 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3493⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R Z5316 u102 102),Z1112,Z1112⟩,⟨Z1911,Z5682,Z1911,Z1911⟩,(R Z2771 u125 125)⟩,⟨⟨Z443,Z4407,Z443,Z443⟩,⟨(R u121 Z1265 121),Z5423,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z5768 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4818,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1487,(R Z5511 u106 106),Z1487,Z1487⟩,⟨(R u46 Z2297 46),(R Z6410 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3317⟩,⟨⟨(R u84 Z903 84),Z5196,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),(R Z5602 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R (R Z7683 u108 108) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3546⟩⟩,⟨⟨⟨(R Z271 u14 14),Z3832,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1143 7),Z5345,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z1942 46),(R (R Z5708 u102 102) u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2848⟩,⟨⟨Z497,(R Z4539 u102 102),Z497,Z497⟩,⟨Z1322,Z5449,Z1322,Z1322⟩,⟨Z2151,Z5790,Z2151,Z2151⟩,(R u57 Z3034 57)⟩,⟨⟨Z778,Z4836,Z778,Z778⟩,⟨Z1553,(R Z5534 u102 102),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7029 u116 116),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3378⟩,⟨⟨(R u84 Z947 84),(R Z5236 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1741,Z5620,Z1741,Z1741⟩,⟨(R Z2610 u116 116),(R Z7799 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,(R Z5268 u106 106),Z1038,Z1038⟩,⟨Z1805,Z5647,Z1805,Z1805⟩,Z2668⟩,⟨⟨(R u7 Z344 7),Z4199,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,(R Z5373 u106 106),Z1202,Z1202⟩,⟨(R u71 Z2022 71),(R Z5732 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2884⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4683,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1389,(R Z5471 u106 106),Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z5819,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u1 Z823 1),(R Z4862 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5560,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z7419 u108 108),Z2461,Z2461⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1074 u69 69),Z5289,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1835,(R Z5667 u106 106),Z1835,Z1835⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u1 Z402 1),Z4303,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),Z5393,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2073,(R Z5754 u106 106),Z2073,Z2073⟩,(R Z2929 u116 116)⟩,⟨⟨(R u78 Z679 78),Z4792,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1434 84),Z5490,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2257,Z5848,Z2257,Z2257⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z883,Z4885,Z883,Z883⟩,⟨(R u1 Z1663 1),(R Z5588 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z7594 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3789,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1121,Z5327,Z1121,Z1121⟩,⟨(R (R Z1921 u69 69) u102 102),Z5689,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R u126 Z2809 126)⟩,⟨⟨Z460,(R Z4429 u106 106),Z460,Z460⟩,⟨(R u121 Z1274 121),(R Z5433 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2105,(R Z5772 u106 106),Z2105,Z2105⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z713 7),Z4822,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1498 u125 125),Z5515,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2310,(R Z6955 u108 108),Z2310,Z2310⟩,Z3325⟩,⟨⟨Z907,Z5203,Z907,Z907⟩,⟨Z1715,(R Z5606 u102 102),Z1715,Z1715⟩,⟨Z2560,(R Z7734 u28 28),Z2560,Z2560⟩,Z3563⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3854,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1149 7),(R Z5352 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),(R (R Z5712 u102 102) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2854⟩,⟨⟨Z515,(R Z4563 u106 106),Z515,Z515⟩,⟨Z1337,(R (R Z5454 u102 102) u106 106),Z1337,Z1337⟩,⟨Z2194,Z5794,Z2194,Z2194⟩,(R u121 Z3048 121)⟩,⟨⟨Z783,Z4842,Z783,Z783⟩,⟨Z1559,(R Z5538 u102 102),Z1559,Z1559⟩,⟨Z2401,(R Z7103 u108 108),Z2401,Z2401⟩,Z3385⟩,⟨⟨Z958,Z5240,Z958,Z958⟩,⟨(R Z1761 u102 102),Z5625,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2619,(R (R Z7813 u108 108) u116 116),Z2619,Z2619⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,(R Z5272 u106 106),Z1049,Z1049⟩,⟨(R Z1816 u67 67),(R Z5654 u102 102),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2674⟩,⟨⟨(R u71 Z364 71),(R Z4215 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1209 84),(R Z5377 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2041,(R Z5736 u102 102),Z2041,Z2041⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u68 Z577 68),Z4772,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1393,Z5476,Z1393,Z1393⟩,⟨Z2245,Z5824,Z2245,Z2245⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z845 65),(R Z4866 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,Z5567,Z1638,Z1638⟩,⟨(R u46 Z2469 46),(R Z7518 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5295,Z1079,Z1079⟩,⟨(R u68 Z1851 68),Z5672,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2755⟩,⟨⟨(R u65 Z421 65),(R Z4331 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,Z5398,Z1232,Z1232⟩,⟨(R Z2077 u102 102),(R Z5758 u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u78 Z684 78),Z4804,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1443,Z5495,Z1443,Z1443⟩,⟨Z2261,Z5855,Z2261,Z2261⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z887 u20 20),Z4890,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),Z5592,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2524 57),(R Z7633 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,Z5333,Z1127,Z1127⟩,⟨(R u46 Z1926 46),Z5694,(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z2825⟩,⟨⟨Z469,(R (R Z4513 u102 102) u106 106),Z469,Z469⟩,⟨(R u121 Z1280 121),Z5438,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z5777 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z720 7),(R Z4828 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),(R Z5522 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z6972 u28 28),Z2336,Z2336⟩,Z3335⟩,⟨⟨Z915,Z5214,Z915,Z915⟩,⟨Z1726,(R Z5611 u106 106),Z1726,Z1726⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7752 u28 28) u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z5357,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R Z5717 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2858⟩,⟨⟨Z535,(R Z4575 u106 106),Z535,Z535⟩,⟨Z1341,(R Z5458 u102 102),Z1341,Z1341⟩,⟨Z2210,Z5799,Z2210,Z2210⟩,(R u121 Z3058 121)⟩,⟨⟨(R u78 Z797 78),(R (R Z4849 u102 102) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1581,(R Z5543 u106 106),Z1581,Z1581⟩,⟨Z2429,(R Z7217 u28 28),Z2429,Z2429⟩,Z3412⟩,⟨⟨(R u84 Z998 84),Z5251,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,Z5629,Z1765,Z1765⟩,⟨Z2634,(R (R Z7838 u108 108) u116 116),Z2634,Z2634⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),(R Z5260 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1789,Z5635,Z1789,Z1789⟩,(R Z2660 u116 116)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3868,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u71 Z1175 71),(R Z5365 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),(R Z5722 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2864⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4625,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1365 u28 28),(R Z5464 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2232,Z5807,Z2232,Z2232⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z802,(R Z4854 u102 102),Z802,Z802⟩,⟨(R u127 Z1592 127),(R Z5548 u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2438,(R Z7283 u108 108),Z2438,Z2438⟩,Z3424⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3694,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1058,Z5278,Z1058,Z1058⟩,⟨Z1821,(R Z5659 u102 102),Z1821,Z1821⟩,(R Z2689 u20 20)⟩,⟨⟨(R u71 Z369 71),Z4243,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1217,Z5383,Z1217,Z1217⟩,⟨Z2052,(R Z5743 u102 102),Z2052,Z2052⟩,Z2914⟩,⟨⟨(R Z620 u14 14),Z4777,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1425 84),Z5482,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2250,Z5833,Z2250,Z2250⟩,(R u127 Z3247 127)⟩,⟨⟨Z859,Z4872,Z859,Z859⟩,⟨Z1653,Z5574,Z1653,Z1653⟩,⟨Z2500,Z7587,Z2500,Z2500⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5301,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1894,Z5677,Z1894,Z1894⟩,(R Z2767 u125 125)⟩,⟨⟨(R u65 Z431 65),(R Z4383 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u102 102),(R Z5764 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4815 u102 102),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5504,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2267,Z5864,Z2267,Z2267⟩,(R u126 Z3304 126)⟩,⟨⟨Z897,Z4896,Z897,Z897⟩,⟨(R u65 Z1700 65),(R Z5599 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z7663 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3531⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3827,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R Z5342 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z1935 46),Z5700,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z2832⟩,⟨⟨(R u78 Z483 78),(R Z4527 u102 102),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5446,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2143 46),(R Z5784 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u57 Z3022 57)⟩,⟨⟨Z764,Z4833,Z764,Z764⟩,⟨(R u126 Z1544 126),Z5530,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7000 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3373⟩,⟨⟨(R Z940 u20 20),Z5227,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1735,Z5617,Z1735,Z1735⟩,⟨Z2605,(R (R Z7768 u28 28) u116 116),Z2605,Z2605⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5264 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1796,Z5640,Z1796,Z1796⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 Z338 7),(R Z4005 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,(R Z5369 u102 102),Z1196,Z1196⟩,⟨(R u71 Z2018 71),(R Z5728 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z2869 127)⟩,⟨⟨Z553,Z4651,Z553,Z553⟩,⟨Z1384,(R Z5468 u106 106),Z1384,Z1384⟩,⟨(R Z2237 u108 108),Z5814,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z811,(R Z4859 u106 106),Z811,Z811⟩,⟨Z1606,Z5555,Z1606,Z1606⟩,⟨(R Z2449 u79 79),(R Z7341 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u69 69),Z5285,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1829,(R Z5664 u106 106),Z1829,Z1829⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u1 Z392 1),(R Z4275 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z5388,Z1222,Z1222⟩,⟨Z2061,(R Z5748 u102 102),Z2061,Z2061⟩,(R Z2926 u116 116)⟩,⟨⟨(R u78 Z635 78),(R Z4788 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1429 84),Z5486,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2254,Z5840,Z2254,Z2254⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z873,Z4879,Z873,Z873⟩,⟨Z1657,Z5582,Z1657,Z1657⟩,⟨(R Z2504 u110 110),(R Z7591 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3495⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3783,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1114,(R Z5317 u106 106),Z1114,Z1114⟩,⟨Z1914,Z5684,Z1914,Z1914⟩,(R u126 Z2800 126)⟩,⟨⟨Z450,Z4411,Z450,Z450⟩,⟨(R u121 Z1268 121),Z5424,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z5769 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4819,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1495 u125 125),Z5512,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u46 Z2300 46),(R (R Z6554 u28 28) u108 108),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3319⟩,⟨⟨(R u84 Z904 84),(R Z5197 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,(R Z5603 u102 102),Z1706,Z1706⟩,⟨(R u121 Z2550 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3547⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3833,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1145 7),Z5346,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R (R Z5709 u102 102) u106 106),Z1977,Z1977⟩,(R Z2850 u63 63)⟩,⟨⟨Z500,(R Z4547 u102 102),Z500,Z500⟩,⟨Z1325,Z5450,Z1325,Z1325⟩,⟨(R u46 Z2154 46),Z5791,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z779 u14 14),(R Z4838 u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1554,(R Z5535 u102 102),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z7032 u108 108) u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3380⟩,⟨⟨(R u84 Z948 84),(R Z5237 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1754,Z5621,Z1754,Z1754⟩,⟨Z2611,(R Z7801 u116 116),Z2611,Z2611⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,(R Z5269 u106 106),Z1041,Z1041⟩,⟨Z1808,Z5648,Z1808,Z1808⟩,Z2669⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4207,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1203 u20 20),(R Z5374 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5733 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2885⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4711,(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1390,Z5473,Z1390,Z1390⟩,⟨Z2241,Z5820,Z2241,Z2241⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u1 Z828 1),(R Z4863 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5563,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2463,(R Z7491 u28 28),Z2463,Z2463⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1075 u69 69),Z5290,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1839,(R Z5668 u106 106),Z1839,Z1839⟩,(R Z2745 u61 61)⟩,⟨⟨(R u1 Z405 1),Z4315,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1226 84),Z5394,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2074,(R Z5755 u106 106),Z2074,Z2074⟩,(R Z2930 u116 116)⟩,⟨⟨(R u78 Z680 78),Z4796,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1435 84),Z5491,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2258,Z5850,Z2258,Z2258⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z884,Z4886,Z884,Z884⟩,⟨(R u1 Z1666 1),Z5589,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3793,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1123,Z5328,Z1123,Z1123⟩,⟨(R (R Z1922 u69 69) u102 102),Z5690,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R u126 Z2813 126)⟩,⟨⟨(R Z462 u14 14),(R Z4431 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1276 121),Z5434,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),(R Z5774 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z714 7),Z4823,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),Z5517,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2321 u61 61),(R Z6961 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3326⟩,⟨⟨Z908,Z5205,Z908,Z908⟩,⟨Z1720,(R Z5608 u106 106),Z1720,Z1720⟩,⟨Z2564,(R (R Z7739 u28 28) u116 116),Z2564,Z2564⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z3858,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u71 Z1158 71),(R Z5353 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),(R (R Z5713 u102 102) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2855⟩,⟨⟨Z517,(R Z4565 u106 106),Z517,Z517⟩,⟨Z1338,(R Z5455 u102 102),Z1338,Z1338⟩,⟨Z2196,Z5796,Z2196,Z2196⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z784 u14 14),Z4844,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1565,(R Z5539 u102 102),Z1565,Z1565⟩,⟨Z2412,(R Z7130 u28 28),Z2412,Z2412⟩,Z3386⟩,⟨⟨Z961,(R Z5247 u102 102),Z961,Z961⟩,⟨(R Z1762 u106 106),Z5626,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2620,(R Z7823 u108 108),Z2620,Z2620⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,(R Z5273 u106 106),Z1051,Z1051⟩,⟨(R Z1817 u67 67),(R Z5655 u102 102),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2677⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4223,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1210,(R Z5378 u106 106),Z1210,Z1210⟩,⟨Z2042,(R Z5738 u102 102),Z2042,Z2042⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u68 Z583 68),(R Z4773 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1421,Z5477,Z1421,Z1421⟩,⟨Z2246,Z5825,Z2246,Z2246⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z847 65),Z4868,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1640,Z5568,Z1640,Z1640⟩,⟨Z2472,(R (R Z7529 u28 28) u116 116),Z2472,Z2472⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3746,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨(R u68 Z1857 68),Z5673,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2757⟩,⟨⟨(R u65 Z422 65),Z4339,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5400,Z1235,Z1235⟩,⟨(R Z2078 u102 102),(R Z5759 u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u78 Z689 78),Z4806,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1447,Z5496,Z1447,Z1447⟩,⟨Z2262,Z5857,Z2262,Z2262⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R Z888 u20 20),Z4891,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1692 65),Z5593,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2525 57),(R Z7639 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,Z5335,Z1128,Z1128⟩,⟨Z1928,Z5695,Z1928,Z1928⟩,Z2826⟩,⟨⟨(R u78 Z472 78),(R (R Z4515 u102 102) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1282,Z5439,Z1282,Z1282⟩,⟨(R u121 Z2128 121),(R Z5779 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z722 7),Z4829,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5524,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6978 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3337⟩,⟨⟨Z917,Z5215,Z917,Z917⟩,⟨Z1728,(R Z5612 u106 106),Z1728,Z1728⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7753 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3862,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5358,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z5718 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z2859 127)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4577 u106 106),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1355,(R Z5459 u102 102),Z1355,Z1355⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z798 78),(R Z4850 u102 102),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u127 Z1583 127),(R Z5544 u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2430 127),(R Z7250 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3413⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z5253,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z1773,Z5630,Z1773,Z1773⟩,⟨Z2635,(R (R Z7844 u108 108) u116 116),Z2635,Z2635⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R Z5261 u102 102),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z1790,Z5636,Z1790,Z1790⟩,(R Z2661 u116 116)⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1182,(R Z5366 u102 102),Z1182,Z1182⟩,⟨(R u71 Z2012 71),(R Z5725 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z2865 127)⟩,⟨⟨Z546,Z4627,Z546,Z546⟩,⟨Z1369,(R Z5465 u106 106),Z1369,Z1369⟩,⟨Z2233,Z5808,Z2233,Z2233⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z803,(R Z4855 u102 102),Z803,Z803⟩,⟨(R u127 Z1594 127),(R Z5549 u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2439 127),(R Z7285 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1060,Z5281,Z1060,Z1060⟩,⟨Z1823,(R Z5660 u102 102),Z1823,Z1823⟩,(R Z2692 u20 20)⟩,⟨⟨(R u71 Z370 71),Z4259,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),Z5384,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2053,(R Z5744 u102 102),Z2053,Z2053⟩,Z2920⟩,⟨⟨(R Z621 u14 14),Z4778,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1426,Z5483,Z1426,Z1426⟩,⟨Z2251,Z5835,Z2251,Z2251⟩,(R u127 Z3255 127)⟩,⟨⟨Z864,Z4873,Z864,Z864⟩,⟨Z1654,Z5575,Z1654,Z1654⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7588 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5304,Z1103,Z1103⟩,⟨Z1908,Z5678,Z1908,Z1908⟩,(R Z2769 u125 125)⟩,⟨⟨Z436,Z4391,Z436,Z436⟩,⟨(R u57 Z1250 57),(R Z5420 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2083,(R Z5765 u106 106),Z2083,Z2083⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4816 u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1473 u61 61),Z5506,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2268,Z5866,Z2268,Z2268⟩,(R u126 Z3305 126)⟩,⟨⟨(R u84 Z901 84),Z4898,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),(R Z5600 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),(R Z7665 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3534⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3829,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1139 7),Z5343,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,Z5702,Z1937,Z1937⟩,Z2837⟩,⟨⟨(R Z490 u106 106),(R Z4531 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5447,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2147 46),(R Z5786 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3032 57)⟩,⟨⟨Z775,Z4834,Z775,Z775⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5532 u102 102) u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7016,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3375⟩,⟨⟨(R Z941 u20 20),Z5228,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1736,Z5618,Z1736,Z1736⟩,⟨(R Z2607 u116 116),(R (R Z7792 u108 108) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5265 u102 102),Z1023,Z1023⟩,⟨Z1797,Z5643,Z1797,Z1797⟩,Z2665⟩,⟨⟨(R u7 Z342 7),Z4191,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z5370 u102 102),Z1197,Z1197⟩,⟨(R u71 Z2019 71),(R Z5729 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2874⟩,⟨⟨Z559,Z4659,Z559,Z559⟩,⟨Z1386,(R Z5469 u106 106),Z1386,Z1386⟩,⟨(R Z2238 u108 108),Z5817,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u1 Z814 1),(R Z4860 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z5556,Z1614,Z1614⟩,⟨Z2454,(R (R Z7393 u108 108) u116 116),Z2454,Z2454⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u69 69),Z5286,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1830,(R Z5665 u106 106),Z1830,Z1830⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u1 Z396 1),Z4283,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1223,Z5390,Z1223,Z1223⟩,⟨Z2062,(R Z5750 u102 102),Z2062,Z2062⟩,(R Z2927 u116 116)⟩,⟨⟨Z644,(R Z4789 u106 106),Z644,Z644⟩,⟨(R u84 Z1431 84),Z5488,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2255,Z5844,Z2255,Z2255⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z881,Z4883,Z881,Z881⟩,⟨Z1658,Z5584,Z1658,Z1658⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7592 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3784,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1118,Z5319,Z1118,Z1118⟩,⟨(R (R Z1919 u69 69) u102 102),Z5685,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u126 Z2803 126)⟩,⟨⟨Z454,Z4421,Z454,Z454⟩,⟨(R u121 Z1270 121),Z5431,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),(R Z5770 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z707 7),Z4820,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1496 u125 125),Z5513,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u46 Z2302 46),(R (R Z6562 u28 28) u116 116),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3321⟩,⟨⟨(R u84 Z905 84),(R Z5198 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,(R Z5604 u102 102),Z1712,Z1712⟩,⟨(R u121 Z2551 121),(R Z7696 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3548⟩⟩,⟨⟨⟨Z285,Z3835,Z285,Z285⟩,⟨(R u7 Z1146 7),Z5347,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),(R (R Z5710 u102 102) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2852⟩,⟨⟨Z503,(R Z4559 u106 106),Z503,Z503⟩,⟨Z1328,Z5451,Z1328,Z1328⟩,⟨(R Z2160 u58 58),Z5792,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z780 u14 14),(R Z4839 u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1555,(R Z5536 u102 102),Z1555,Z1555⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7049 u108 108),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3382⟩,⟨⟨(R u84 Z950 84),Z5238,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5622,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2612 u116 116),(R Z7808 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5270 u106 106),Z1044,Z1044⟩,⟨(R Z1813 u67 67),Z5650,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2671⟩,⟨⟨(R u71 Z362 71),(R Z4209 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1204 u20 20),(R Z5375 u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2030,(R Z5734 u102 102),Z2030,Z2030⟩,Z2888⟩,⟨⟨Z573,Z4770,Z573,Z573⟩,⟨Z1391,Z5474,Z1391,Z1391⟩,⟨Z2243,Z5821,Z2243,Z2243⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z840 65),(R Z4864 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5564,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2465 46),(R Z7502 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3447⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,Z5292,Z1076,Z1076⟩,⟨Z1845,(R Z5669 u106 106),Z1845,Z1845⟩,Z2749⟩,⟨⟨(R u65 Z415 65),(R Z4327 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),Z5395,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2075,(R Z5756 u106 106),Z2075,Z2075⟩,(R u57 Z2939 57)⟩,⟨⟨(R u78 Z681 78),(R Z4802 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u84 Z1437 84),Z5492,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2259,Z5853,Z2259,Z2259⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z885 u20 20),Z4887,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1668 1),Z5590,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2515 57),(R Z7596 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3795,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1124,(R Z5329 u102 102),Z1124,Z1124⟩,⟨(R Z1923 u69 69),Z5691,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 Z2816 126)⟩,⟨⟨Z464,(R Z4473 u106 106),Z464,Z464⟩,⟨(R u121 Z1277 121),Z5435,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R Z5775 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z716 7),Z4826,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1530 126),Z5519,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,Z6965,Z2332,Z2332⟩,Z3327⟩,⟨⟨Z909,(R Z5211 u102 102),Z909,Z909⟩,⟨Z1723,(R Z5609 u106 106),Z1723,Z1723⟩,⟨Z2576,(R (R Z7744 u28 28) u108 108),Z2576,Z2576⟩,Z3566⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3859,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5354,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R (R Z5714 u102 102) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z2856 127)⟩,⟨⟨Z522,(R Z4567 u106 106),Z522,Z522⟩,⟨Z1339,(R Z5456 u102 102),Z1339,Z1339⟩,⟨Z2198,Z5797,Z2198,Z2198⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u78 Z795 78),Z4846,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1579 u63 63),(R Z5540 u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2423,(R Z7141 u108 108),Z2423,Z2423⟩,Z3388⟩,⟨⟨(R Z969 u67 67),(R Z5248 u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5627,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2623,(R Z7825 u116 116),Z2623,Z2623⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z5274 u106 106),Z1053,Z1053⟩,⟨Z1818,(R Z5656 u102 102),Z1818,Z1818⟩,Z2678⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4227,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1212,(R Z5379 u106 106),Z1212,Z1212⟩,⟨Z2044,(R Z5739 u102 102),Z2044,Z2044⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u68 Z589 68),(R Z4774 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u84 Z1422 84),Z5478,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2247,Z5826,Z2247,Z2247⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z849 65),Z4869,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1642,Z5569,Z1642,Z1642⟩,⟨Z2488,(R (R Z7562 u108 108) u116 116),Z2488,Z2488⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5298,Z1088,Z1088⟩,⟨(R (R Z1865 u108 108) u116 116),Z5674,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2758⟩,⟨⟨(R u65 Z424 65),Z4347,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5401,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u102 102),(R Z5761 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z690 78),Z4809,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1461,Z5499,Z1461,Z1461⟩,⟨Z2263,Z5858,Z2263,Z2263⟩,(R u126 Z3301 126)⟩,⟨⟨(R u84 Z891 84),Z4892,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),Z5595,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3809,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5337,Z1129,Z1129⟩,⟨(R u46 Z1929 46),Z5696,(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z2828⟩,⟨⟨(R u78 Z477 78),(R Z4521 u102 102),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1288,Z5440,Z1288,Z1288⟩,⟨(R Z2131 u106 106),(R Z5780 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3018⟩,⟨⟨(R u7 Z723 7),Z4830,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),Z5525,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6980 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3339⟩,⟨⟨Z932,Z5218,Z932,Z932⟩,⟨Z1729,(R Z5613 u106 106),Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7759 u28 28) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3574⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3863,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5360,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),(R Z5719 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z2860 127)⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4579 u106 106),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1358,(R Z5460 u102 102),Z1358,Z1358⟩,⟨Z2213,Z5802,Z2213,Z2213⟩,(R u121 Z3060 121)⟩,⟨⟨(R u78 Z799 78),(R Z4851 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1584,(R Z5545 u106 106),Z1584,Z1584⟩,⟨Z2432,(R (R Z7253 u28 28) u108 108),Z2432,Z2432⟩,Z3415⟩,⟨⟨(R u84 Z1001 84),Z5255,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1782,Z5632,Z1782,Z1782⟩,⟨Z2637,(R (R Z7851 u108 108) u116 116),Z2637,Z2637⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31566 ok31566)
