import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s22886 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154631229498) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1035933474257109050) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 130853293113386) (lf 120410416455883) (lf 120410416455883)) (lf 1080995317645164718)) (node (node (lf 1155211) (lf 9150359763266782461976) (lf 1155211) (lf 1155211)) (node (lf 94569476931722) (lf 8265123241897275113548) (lf 94569476931722) (lf 94569476931722)) (lf 1744981) (lf 3195149)) (node (node (lf 1220629) (lf 819749697295401004) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 16443293766) (lf 16174686353) (lf 16174686353)) (lf 999919527894007962) (lf 3342673)) (node (node (lf 14698111123) (lf 8265060178308352278580) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 96766955749396) (lf 5033746499) (lf 5033746499)) (lf 9003074083391570215076) (lf 1026904286984699928))) (node (node (node (lf 1597575) (lf 105560230330375) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 1026940568519524410) (lf 12148121765) (lf 12148121765)) (node (lf 1495239061920055308) (lf 118760409858116) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974899)) (node (node (lf 81605370723245044590002182) (lf 8855256894083166552088) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 9150621008329054142554) (lf 130304007577765) (lf 130304007577765)) (lf 14967054547) (lf 3227927)) (node (node (lf 14295670933) (lf 8486367059599694495788) (lf 14295670933) (lf 14295670933)) (node (lf 134152566751396) (lf 1103512766159634536) (lf 134152566751396) (lf 134152566751396)) (lf 15101321423) (lf 3440993)) (node (node (lf 2214846487) (lf 8412724202890844700724) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 90170288537626) (lf 125907840311491) (lf 125907840311491)) (lf 127008828350631) (lf 981879282806915083))) (node (node (node (lf 4630683653) (lf 1035944471856726100) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 136347495776314) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 130857453863016) (lf 6376005711) (lf 6376005711)) (lf 8121147447)) (node (node (lf 1187857) (lf 8855301930079440338968) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 16442785800) (lf 4228243495) (lf 4228243495)) (lf 53332287332377) (lf 3326247)) (node (node (lf 12282159251) (lf 819754092120686644) (lf 12282159251) (lf 12282159251)) (node (lf 100617260679318) (lf 118756383326216) (lf 100617260679318) (lf 100617260679318)) (lf 1585320401054597152) (lf 3285391)) (node (node (lf 14966579351) (lf 954863182198292534) (lf 14966579351) (lf 14966579351)) (node (lf 15503777987) (lf 93469494558756) (lf 15503777987) (lf 15503777987)) (lf 8121032805) (lf 98959939239947))) (node (node (node (lf 319495) (lf 1117015860944044043) (lf 319495) (lf 319495)) (node (lf 15637815433) (lf 9150566950839874437184) (lf 15637815433) (lf 15637815433)) (lf 7583965261) (lf 1818814)) (node (node (lf 11879587985) (lf 9150593950447406153752) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 1103500666028621846) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1117015867454554264) (lf 3547567)) (node (node (lf 119307280507029) (lf 1026919677798334516) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292335) (lf 8560027917512914272268) (lf 12819292335) (lf 12819292335)) (lf 15504007363) (lf 3187075)) (node (node (lf 12953329817) (lf 8855355989767643299894) (lf 12953329817) (lf 12953329817)) (node (lf 7047159877) (lf 104464745218086) (lf 7047159877) (lf 7047159877)) (lf 16175177957) (lf 1080962874132037643)))) (node (node (node (node (lf 286731) (lf 126453166161978) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 954875276826345530) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 108863462883376) (lf 927853687049044106) (lf 927853687049044106)) (lf 62129454063665)) (node (node (lf 1155085) (lf 7527082313574408159256) (lf 1155085) (lf 1155085)) (node (lf 3288703019) (lf 8855464088253328293964) (lf 3288703019) (lf 3288703019)) (lf 1531272257522401300) (lf 3326221)) (node (node (lf 10268876947) (lf 954857684640153644) (lf 10268876947) (lf 10268876947)) (node (lf 3959857203) (lf 16443490398) (lf 3959857203) (lf 3959857203)) (lf 1810651) (lf 3473749)) (node (node (lf 10805797005) (lf 9150503893848021368884) (lf 10805797005) (lf 10805797005)) (node (lf 15235326147) (lf 118757188632596) (lf 15235326147) (lf 15235326147)) (lf 61029942616103) (lf 1080947482513244184))) (node (node (node (lf 1335443) (lf 981896878281670732) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 1035951066443415610) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 118760544075846) (lf 130305886871693) (lf 130305886871693)) (lf 2007267)) (node (node (lf 1433745) (lf 981868287690752024) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 9150621011627589025888) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14967054487) (lf 3178785)) (node (node (lf 30238247673875) (lf 8265060173910305767468) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 84671522357256) (lf 1499191) (lf 1499191)) (lf 15101321375) (lf 3375461)) (node (node (lf 4228112411) (lf 9150593965840568942644) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 107762474844186) (lf 125907840311429) (lf 125907840311429)) (lf 1044962122311188646) (lf 1026915279751708683))) (node (node (node (lf 11074084997) (lf 1035947767908483083) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 8412634137495366893632) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 8560181070686570725444) (lf 7449731147) (lf 7449731147)) (lf 206716307161176)) (node (node (lf 5435957261) (lf 8412634115505134338072) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1103500665089097736) (lf 11879702695) (lf 11879702695)) (lf 8120967257) (lf 3178801)) (node (node (lf 18143619768341) (lf 8043600170231632674868) (lf 18143619768341) (lf 18143619768341)) (node (lf 532539) (lf 7305793433487435923464) (lf 532539) (lf 532539)) (lf 123709958095064) (lf 3482023)) (node (node (lf 53330676293663) (lf 1035927976698921014) (lf 53330676293663) (lf 53330676293663)) (node (lf 5973270597) (lf 107763145932836) (lf 5973270597) (lf 5973270597)) (lf 16175145191) (lf 918833289358835764))) (node (node (node (lf 1368199) (lf 1117018061242564708) (lf 1368199) (lf 1368199)) (node (lf 127554490237064) (lf 9150593972437638709312) (lf 127554490237064) (lf 127554490237064)) (lf 7583965201) (lf 3252619)) (node (node (lf 1812127763) (lf 7084360466799689891884) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 16443015204) (lf 132503030849709) (lf 132503030849709)) (lf 1558297154224209946) (lf 3375433)) (node (node (lf 119307817394325) (lf 1116991671687921716) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356162593) (lf 8560081960708442816524) (lf 35738356162593) (lf 35738356162593)) (lf 1603338648727339076) (lf 83571943604235)) (node (node (lf 15101075617) (lf 8855446061760190873654) (lf 15101075617) (lf 15101075617)) (node (lf 5973352457) (lf 11140726822) (lf 5973352457) (lf 5973352457)) (lf 15906676909) (lf 100059450884107)))) (node (node (node (node (lf 1106053) (lf 136347495383051) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 112157300195386) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 127555160834096) (lf 1679437) (lf 1679437)) (lf 132507192107241)) (node (node (lf 9887797121270128132100) (lf 8412526029114077249560) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288703013) (lf 8412724220483030745172) (lf 3288703013) (lf 3288703013)) (lf 121510599237829) (lf 3260687)) (node (node (lf 14295408787) (lf 94565114003500) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 134703328395332) (lf 12148170899) (lf 12148170899)) (lf 14832804045) (lf 3391835)) (node (node (lf 14832377997) (lf 954862084163272756) (lf 14832377997) (lf 14832377997)) (node (lf 15235375299) (lf 108861718052886) (lf 15235375299) (lf 15235375299)) (lf 108202919607636519910162470) (lf 819749699509993516))) (node (node (node (lf 1089541) (lf 1035940071326973963) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 1035953265466703930) (lf 125906229436549) (lf 125906229436549)) (node (lf 990904631520952460) (lf 13556645962) (lf 990904631520952460) (lf 990904631520952460)) (lf 1859763)) (node (node (lf 1695883) (lf 83569997725720) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 1080989262411546724) (lf 1433647) (lf 1433647)) (lf 122060287918278) (lf 3178789)) (node (node (lf 10256632912558071889926) (lf 8855419034664868462636) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437512784544503578646) (lf 6494019600652427411464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14967070927) (lf 3506533)) (node (node (lf 10805829787) (lf 1035926877456089140) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878448541828) (lf 91270202834976) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129454243941) (lf 94565113888775))) (node (node (node (lf 13221601413) (lf 1026943869403299936) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 9150503900445091135552) (lf 11208532105) (lf 11208532105)) (node (lf 14966972619) (lf 8560262135479863541828) (lf 14966972619) (lf 14966972619)) (lf 136905574121688)) (node (node (lf 3288604689) (lf 8412670144302153367576) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1103500665357533196) (lf 12819226795) (lf 12819226795)) (lf 15101272277) (lf 3309873)) (node (node (lf 48930482233367) (lf 819754095341912116) (lf 48930482233367) (lf 48930482233367)) (node (lf 532525) (lf 891787498379329544) (lf 532525) (lf 532525)) (lf 123709823844512) (lf 3252619)) (node (node (lf 10625756950164884619280) (lf 7822284278442500816950) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047094343) (lf 118758262374436) (lf 7047094343) (lf 7047094343)) (lf 16712016101) (lf 1008905279020367883))) (node (node (node (lf 10268778629) (lf 136348770959466) (lf 10268778629) (lf 10268778629)) (node (lf 58826892337187) (lf 1035933474525855808) (lf 58826892337187) (lf 58826892337187)) (lf 1745107) (lf 3482023)) (node (node (lf 12013707411) (lf 8412526040109193527340) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 16443031590) (lf 12953460909) (lf 12953460909)) (lf 122610379350171) (lf 3162443)) (node (node (lf 972865490711134356) (lf 8265006135112823734324) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953567408) (lf 9395896332) (lf 12953567408) (lf 12953567408)) (lf 128108474425541) (lf 123154362793995)) (node (node (lf 1335331) (lf 9150611981338590085174) (lf 1335331) (lf 1335331)) (node (lf 12101460473105837752328) (lf 130853024677926) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 62129856929895) (lf 1026920777309929483)))) (node (node (node (node (lf 1597573) (lf 1026926274868150279) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 1008922871206674490) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 127556100358206) (lf 44535388872717) (lf 44535388872717)) (lf 132507124957360)) (node (node (lf 13758472325) (lf 9150395792063801491480) (lf 13758472325) (lf 13758472325)) (node (lf 130304007577771) (lf 9150621005030519259220) (lf 130304007577771) (lf 130304007577771)) (lf 9003002018649834406084) (lf 3227925)) (node (node (lf 99516071190661) (lf 7822284272944942678060) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 1103509465343000646) (lf 1482805) (lf 1482805)) (lf 12913153249393756454942) (lf 3162463)) (node (node (lf 120957017735308) (lf 8412697181293080428596) (lf 120957017735308) (lf 120957017735308)) (node (lf 6778626117) (lf 882787995705966614) (lf 6778626117) (lf 6778626117)) (lf 128108608643239) (lf 918828887084204043))) (node (node (node (lf 1409392645) (lf 1008922873824018516) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 126450951569466) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062970472097415308) (lf 14898937936) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007269)) (node (node (lf 1433759) (lf 7822284261949826400280) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1117024657037197418) (lf 7449485359) (lf 7449485359)) (lf 122059885166742) (lf 3211559)) (node (node (lf 10268893331) (lf 9150611975841031946284) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 107761266884616) (lf 100617327796375) (lf 100617327796375)) (lf 53332689952801) (lf 3391851)) (node (node (lf 10671579287) (lf 1116991671688314932) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 118757993938976) (lf 1630279) (lf 1630279)) (lf 7584161895) (lf 1080958477897957420))) (node (node (node (lf 7231862348606289805445) (lf 1080987063388209159) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 9150539929242110165056) (lf 15637733513) (lf 15637733513)) (node (lf 16040845519) (lf 1044953867785797712) (lf 16040845519) (lf 16040845519)) (lf 16376496348)) (node (node (lf 10805715085) (lf 9150566928849641881624) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1103509461987557396) (lf 16040583343) (lf 16040583343)) (lf 15101272217) (lf 3359031)) (node (node (lf 48929945329673) (lf 918833285130829876) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372703) (lf 1044909887320621064) (lf 106115691372703) (lf 106115691372703)) (lf 7181492323) (lf 3449251)) (node (node (lf 12953329823) (lf 864791191127326774) (lf 12953329823) (lf 12953329823)) (node (lf 7047012361) (lf 1044925280483409956) (lf 7047012361) (lf 7047012361)) (lf 1630363545429098570) (lf 1035926877187244043))) (node (node (node (lf 106507) (lf 774702702684110872) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 9150666030031676768320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1794259) (lf 3211529)) (node (node (lf 14161207443) (lf 9150395803058917769260) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 1103500667773452336) (lf 132504104607917) (lf 132504104607917)) (lf 999920078253867210) (lf 3391821)) (node (node (lf 10404224882845061103626) (lf 8855301945472603127860) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 82473304375316) (lf 1597507) (lf 1597507)) (lf 130307497435301) (lf 918817895927611416)) (node (node (lf 11208532131) (lf 954868679756480570) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 108863060230186) (lf 58829979623499) (lf 58829979623499)) (lf 16175194319) (lf 116553870163979))))) (node (node (node (node (node (lf 286727) (lf 125351036928011) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 105560230330426) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 7969885246033140170794) (lf 120410282221763) (lf 120410282221763)) (lf 1974385)) (node (node (lf 1269899) (lf 6715425574329711493144) (lf 1269899) (lf 1269899)) (node (lf 95668988559498) (lf 8412724216084984234060) (lf 95668988559498) (lf 95668988559498)) (lf 48933972369477) (lf 3244301)) (node (node (lf 46732801155093) (lf 9150404810258172526636) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607889) (lf 16443326538) (lf 132504104607889) (lf 132504104607889)) (lf 15101305051) (lf 3375445)) (node (node (lf 120407194820755) (lf 8412634130898297126964) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 107762072190996) (lf 13356277955) (lf 13356277955)) (lf 9003074085041038983332) (lf 1026904287253135384))) (node (node (node (lf 1204363) (lf 105560230330379) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 1080983764853276730) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849541) (lf 122058944790596) (lf 121509793849541) (lf 121509793849541)) (lf 811091)) (node (node (lf 1187979) (lf 864774695634288664) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 8486529217773582450784) (lf 130304007577741) (lf 130304007577741)) (lf 14564352199) (lf 3277079)) (node (node (lf 117110136283269) (lf 864785693569187884) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751380) (lf 76974940848136) (lf 134152566751380) (lf 134152566751380)) (lf 1843423) (lf 3473761)) (node (node (lf 4228128799) (lf 8486511179185817124916) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 91269800181786) (lf 125908377182403) (lf 125908377182403)) (lf 131407143297191) (lf 981879286095626284))) (node (node (node (lf 4630814725) (lf 1080980467862077524) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 1117024657037197370) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 7969885257028256448574) (lf 7449747535) (lf 7449747535)) (lf 2039929)) (node (node (lf 1140957193) (lf 9150449835259330035736) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1103489669972656136) (lf 7449468967) (lf 7449468967)) (lf 8120901717) (lf 3162411)) (node (node (lf 12282224791) (lf 7084369478396991160372) (lf 12282224791) (lf 12282224791)) (node (lf 104465886920854) (lf 122054918258696) (lf 104465886920854) (lf 104465886920854)) (lf 123710025212121) (lf 3408241)) (node (node (lf 14966841503) (lf 981884780365168694) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 8560054952304818077732) (lf 15503843527) (lf 15503843527)) (lf 8121098345) (lf 98965375107124))) (node (node (node (lf 581639) (lf 1035953265466703883) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 8412724209487914467392) (lf 96768164659336) (lf 96768164659336)) (lf 62128917192781) (lf 3162371)) (node (node (lf 1204243) (lf 1116976278525526040) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 1103509462121775126) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1794139) (lf 3211591)) (node (node (lf 88520954929289) (lf 1035926877187293236) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292319) (lf 91268860657676) (lf 12819292319) (lf 12819292319)) (lf 15504007331) (lf 3219847)) (node (node (lf 15100813465) (lf 954863183674900534) (lf 15100813465) (lf 15100813465)) (node (lf 5973254153) (lf 107763280150566) (lf 5973254153) (lf 5973254153)) (lf 16175177933) (lf 1116991671687872523)))) (node (node (node (node (lf 286739) (lf 7114014731) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 981896874993221690) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 111062486171696) (lf 981897982156300426) (lf 981897982156300426)) (lf 1657386792662138960)) (node (node (lf 9887652990688889487364) (lf 7822230218754297856024) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 9150611993433217990732) (lf 26941055131661) (lf 26941055131661)) (lf 119311307530437) (lf 3162383)) (node (node (lf 99516071190675) (lf 1008900880973905964) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 16443572328) (lf 3959873587) (lf 3959873587)) (lf 15101305045) (lf 3490133)) (node (node (lf 10403094669) (lf 8043735278220454035508) (lf 10403094669) (lf 10403094669)) (node (lf 13624729795) (lf 87970996813846) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 1116976279532273688))) (node (node (node (lf 1597587) (lf 1008918476045942860) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 123152416636986) (lf 15369281669) (lf 15369281669)) (node (lf 121509793800333) (lf 122059079008326) (lf 121509793800333) (lf 121509793800333)) (lf 2007251)) (node (node (lf 1695889) (lf 1008889885857628184) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 9150666047623862812768) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14564253847) (lf 3211553)) (node (node (lf 30238650343447) (lf 8265096202707324796972) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 87970057289736) (lf 34638307581975) (lf 34638307581975)) (lf 14967070927) (lf 3391845)) (node (node (lf 4228112407) (lf 1026919678201331764) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 108861986488346) (lf 125908377182341) (lf 125908377182341)) (lf 1071984270166769830) (lf 1026915282369413164))) (node (node (node (lf 13221568645) (lf 1080983766665396314) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 8486421113790339317824) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 909834882237677636) (lf 7449731143) (lf 7449731143)) (lf 206716307046488)) (node (node (lf 2214731785) (lf 8855355973274968883224) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1103512759717183496) (lf 12819243183) (lf 12819243183)) (lf 6510288921) (lf 3211569)) (node (node (lf 13745439023113) (lf 8264961099116549947444) (lf 13745439023113) (lf 13745439023113)) (node (lf 483381) (lf 882780299124572168) (lf 483381) (lf 483381)) (lf 1013431976714764448) (lf 3506545)) (node (node (lf 53328528744465) (lf 100062672142390) (lf 53328528744465) (lf 53328528744465)) (node (lf 7047012421) (lf 108862657576996) (lf 7047012421) (lf 7047012421)) (lf 16712016103) (lf 954862082686615559))) (node (node (node (lf 1630343) (lf 126450951569419) (lf 1630343) (lf 1630343)) (node (lf 127555161342088) (lf 8486529200181396406336) (lf 127555161342088) (lf 127555161342088)) (lf 101553901350691461298487312) (lf 3260675)) (node (node (lf 5570224147) (lf 7527082324569524437036) (lf 5570224147) (lf 5570224147)) (node (lf 12953460911) (lf 134701180911652) (lf 12953460911) (lf 12953460911)) (lf 1558295504352788506) (lf 3408201)) (node (node (lf 119307280490633) (lf 7527136372163099492404) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362477601) (lf 107761535320076) (lf 4362477601) (lf 4362477601)) (lf 1603338648727339044) (lf 98965106622475)) (node (node (lf 106113677861009) (lf 8486529194683838267446) (lf 106113677861009) (lf 106113677861009)) (node (lf 7047094281) (lf 118758396592166) (lf 7047094281) (lf 7047094281)) (lf 15906480301) (lf 100064886734902)))) (node (node (node (node (lf 1138821) (lf 136348770959418) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1080976068271767610) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 130853695766576) (lf 44535388921925) (lf 44535388921925)) (lf 132507124990184)) (node (node (lf 11611021453) (lf 8486313005409049673752) (lf 11611021453) (lf 11611021453)) (node (lf 26941055082509) (lf 9150593983432754987092) (lf 26941055082509) (lf 26941055082509)) (lf 121510599237781) (lf 3293455)) (node (node (lf 117110136283283) (lf 1080958476085575724) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 1103500669115629636) (lf 12282388643) (lf 12282388643)) (lf 1810645) (lf 3440987)) (node (node (lf 14832279693) (lf 8855392017465150701620) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 10066984982) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 108203214755541699262988326) (lf 94561892663307))) (node (node (node (lf 872488965) (lf 1080976068271767563) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 125351439925306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062962225558880396) (lf 118760812511306) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1728691)) (node (node (lf 1302663) (lf 1080947480969297944) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 1117018059967381604) (lf 3288719403) (lf 3288719403)) (lf 122060287918230) (lf 3195173)) (node (node (lf 10256632915856673923078) (lf 9150593961442522431532) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512780695877238806) (lf 93467615510536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1827023) (lf 3359079)) (node (node (lf 10805829783) (lf 8855473082258443518004) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 107762877497376) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 66527500755045) (lf 94565113888779))) (node (node (node (lf 11074183301) (lf 1026943869671735392) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 8265096213702441074752) (lf 15637733541) (lf 15637733541)) (node (lf 16040714443) (lf 972886377069412422) (lf 16040714443) (lf 16040714443)) (lf 2007277)) (node (node (lf 5436088337) (lf 954846691000483864) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 16442884116) (lf 16040452267) (lf 16040452267)) (lf 16711885013) (lf 3391797)) (node (node (lf 48929945346057) (lf 8855256909476329340980) (lf 48929945346057) (lf 48929945346057)) (node (lf 434221) (lf 7969885227341442498568) (lf 434221) (lf 434221)) (lf 1859683) (lf 3375481)) (node (node (lf 10625756967207516225552) (lf 8265006136212335362102) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436399625) (lf 127554355527716) (lf 5436399625) (lf 5436399625)) (lf 16712081641) (lf 1008905281906409524))) (node (node (node (lf 10268844169) (lf 1117024658043895920) (lf 10268844169) (lf 10268844169)) (node (lf 58827831877675) (lf 8855473088855513284672) (lf 58827831877675) (lf 58827831877675)) (lf 14698586323) (lf 3514795)) (node (node (lf 14161191059) (lf 8486313016404165951532) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 16443064362) (lf 11879686289) (lf 11879686289)) (lf 121510733373595) (lf 3195211)) (node (node (lf 972865490711134344) (lf 8412580087702768582708) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12953567392) (lf 118756651761676) (lf 12953567392) (lf 12953567392)) (lf 130307497681061) (lf 126452897726475)) (node (node (lf 2617548835) (lf 1035927976967716918) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535097922191368) (lf 7969885243834116915238) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 62129856929871) (lf 105557411708939)))) (node (node (node (node (lf 1138823) (lf 1026926274868150283) (lf 1138823) (lf 1138823)) (node (lf 12148056227) (lf 1026937269984591930) (lf 12148056227) (lf 12148056227)) (node (lf 1495239061920104516) (lf 108864805060676) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132506990739632)) (node (node (lf 13758734477) (lf 7084369463003828371480) (lf 13758734477) (lf 13758734477)) (node (lf 95119232770189) (lf 1117009263874359380) (lf 95119232770189) (lf 95119232770189)) (lf 9003002018649834406036) (lf 3293461)) (node (node (lf 117108257235077) (lf 8043645201829859950636) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557072917) (lf 134704670638160) (lf 3557072917) (lf 3557072917)) (lf 1576312652513787934) (lf 3318163)) (node (node (lf 120956615032972) (lf 981883681927544884) (lf 120956615032972) (lf 120956615032972)) (node (lf 6778691653) (lf 891795194960723990) (lf 6778691653) (lf 6778691653)) (lf 131407277777095) (lf 918828891312324652))) (node (node (node (lf 2483134469) (lf 1008922874092453972) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1080990361923141690) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 15570108496) (lf 1695823) (lf 1695823)) (lf 2007253)) (node (node (lf 1695903) (lf 8265006119719660945432) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1103458883646619656) (lf 3154468903) (lf 3154468903)) (lf 1777753) (lf 3227943)) (node (node (lf 10671562903) (lf 1035922479409578028) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 108860778528776) (lf 105015642742935) (lf 105015642742935)) (lf 53332287299617) (lf 3441003)) (node (node (lf 12819095707) (lf 9150666023434607001652) (lf 12819095707) (lf 12819095707)) (node (lf 6912860231) (lf 122056528871456) (lf 6912860231) (lf 6912860231)) (lf 8121032807) (lf 1116987273641295883))) (node (node (node (lf 1105927) (lf 1080987064931844192) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 8265123235300205346880) (lf 11879620745) (lf 11879620745)) (lf 6510223439) (lf 16040845503)) (node (node (lf 11879456909) (lf 8412724187497681911832) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 16442900502) (lf 1450033) (lf 1450033)) (lf 16711884953) (lf 3522871)) (node (node (lf 48930482233353) (lf 954862082686664756) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575607) (lf 8560262102494514708488) (lf 12953575607) (lf 12953575607)) (lf 15504023779) (lf 3473785)) (node (node (lf 15100813471) (lf 8855301946572114755638) (lf 15100813471) (lf 15100813471)) (node (lf 5973352517) (lf 8560262117887677497380) (lf 5973352517) (lf 5973352517)) (lf 1630363545429098538) (lf 98965107064884))) (node (node (node (lf 221195) (lf 7084324427007554584600) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 8265096220299510841420) (lf 783720904639398026) (lf 783720904639398026)) (lf 1728707) (lf 3227913)) (node (node (lf 12013756563) (lf 819749694074175532) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1103509463866605616) (lf 132503030833297) (lf 132503030833297)) (lf 999920078253867162) (lf 3457357)) (node (node (lf 10404368998033136959498) (lf 9150449850652492824628) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 87970862596116) (lf 4765294659) (lf 4765294659)) (lf 9003074085041039229124) (lf 1008889888475185176)) (node (node (lf 11476967587) (lf 981890277923356730) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 11409162282) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194287) (lf 116557561364538))))) (node (node (node (node (node (lf 548871) (lf 125353654517818) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 1080969471201902650) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 8560262121186212380714) (lf 120410416439491) (lf 120410416439491)) (lf 62129856913457)) (node (node (lf 1400971) (lf 810731499703140376) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 9150593979034708475980) (lf 1417261) (lf 1417261)) (lf 1531272257522516036) (lf 3260685)) (node (node (lf 10182836929063844724740) (lf 864785690750566444) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8855301943827497320592) (lf 2007120) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832853205) (lf 3391829)) (node (node (lf 981871590588432522) (lf 918833287144243252) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 108861583835156) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 1035911486239457304))) (node (node (node (lf 1335435) (lf 105562445267008) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 1117012562409111610) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871749) (lf 127556503011396) (lf 130305886871749) (lf 130305886871749)) (lf 811059)) (node (node (lf 1187975) (lf 918817891968040984) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 8855464099248444571744) (lf 130303739076749) (lf 130303739076749)) (lf 14564352151) (lf 3326231)) (node (node (lf 7822230218758660702340) (lf 8855301941074556616748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 81372987424776) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101321375) (lf 3490145)) (node (node (lf 6375612447) (lf 1008905279691817012) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 96767358402586) (lf 125908377247941) (lf 125908377247941)) (lf 1071984270166999238) (lf 1008900880973791243))) (node (node (node (lf 9463472261) (lf 1008926169741606923) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 7822338327135587500096) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 891820483728162884) (lf 5302214727) (lf 5302214727)) (lf 1693419988264484952)) (node (node (lf 2214731789) (lf 7822338305145354944536) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1103490769484300296) (lf 7449600047) (lf 7449600047)) (lf 5973385241) (lf 3195179)) (node (node (lf 6715326495144419672198) (lf 7527091336166825705524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855784546461073558) (lf 127552476479496) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025179297) (lf 3441009)) (node (node (lf 1318945) (lf 1008906378532044854) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 96768029491236) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132506789404901) (lf 864790088797028363))) (node (node (node (lf 1122439) (lf 1080989262411497483) (lf 1122439) (lf 1122439)) (node (lf 127555161342116) (lf 8486511185782886891584) (lf 127555161342116) (lf 127555161342116)) (lf 7584096337) (lf 3195139)) (node (node (lf 1543675923) (lf 6715425585324827770924) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 16442982432) (lf 11879702701) (lf 11879702701)) (lf 52232909840411) (lf 3260743)) (node (node (lf 119307280507017) (lf 98963160514612) (lf 119307280507017) (lf 119307280507017)) (node (lf 864796144030826654) (lf 93467883945996) (lf 864796144030826654) (lf 864796144030826654)) (lf 1035953273856082082) (lf 3416479)) (node (node (lf 12953329809) (lf 8486511180285328752694) (lf 12953329809) (lf 12953329809)) (node (lf 7046995977) (lf 108862791794726) (lf 7046995977) (lf 7046995977)) (lf 16175177901) (lf 1116991672963498036)))) (node (node (node (node (lf 548899) (lf 9329000506) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1008918473160097850) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 11811815472) (lf 981896882577490058) (lf 981896882577490058)) (lf 1657386792662138928)) (node (node (lf 9887797105876965343236) (lf 8043591147639215128600) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3020251173) (lf 9150666036628746534988) (lf 3020251173) (lf 3020251173)) (lf 119311307530389) (lf 3211535)) (node (node (lf 117108257235091) (lf 1026915279751823404) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 16443621486) (lf 12282405043) (lf 12282405043)) (lf 15101305037) (lf 3539285)) (node (node (lf 10805747853) (lf 8265096207105371308084) (lf 10805747853) (lf 10805747853)) (node (lf 14161600707) (lf 91269531746326) (lf 14161600707) (lf 14161600707)) (lf 61029808136231) (lf 810742494416699403))) (node (node (node (lf 1597603) (lf 1026932871938015243) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 1080987063388209210) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 127556637229126) (lf 130305886822541) (lf 130305886822541)) (lf 2007219)) (node (node (lf 1302667) (lf 1026904284635545624) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 8855473108646722584676) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14161600663) (lf 3244321)) (node (node (lf 84022336846697872777953286) (lf 9150539918246993887276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 90169080578056) (lf 65424633159703) (lf 65424633159703)) (lf 1827035) (lf 3424613)) (node (node (lf 6375596055) (lf 8855464075059188760628) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839618) (lf 10335420442) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1071983720075411622) (lf 1035922479140667403))) (node (node (node (lf 10000375941) (lf 1117012563684425818) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 918839884214009920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 972885277557784644) (lf 7449862223) (lf 7449862223)) (lf 16712106216)) (node (node (lf 3288473609) (lf 9150503878454858579992) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 16442818572) (lf 16040468655) (lf 16040468655)) (lf 66526963769369) (lf 3244337)) (node (node (lf 48929945346069) (lf 8412535051706494795828) (lf 48929945346069) (lf 48929945346069)) (node (lf 483373) (lf 7969876220142187741192) (lf 483373) (lf 483373)) (lf 123709958095008) (lf 3359091)) (node (node (lf 53330676293657) (lf 1080963973643714614) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294601) (lf 111061680865316) (lf 4765294601) (lf 4765294601)) (lf 136905372803301) (lf 954862082686615563))) (node (node (node (lf 1122313) (lf 1080990361923141643) (lf 1122313) (lf 1122313)) (node (lf 127555161325704) (lf 1026926275271098432) (lf 127555161325704) (lf 127555161325704)) (lf 1728595) (lf 3318163)) (node (node (lf 10134659219) (lf 7822230229749414133804) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 1103500666968145956) (lf 16174686383) (lf 16174686383)) (lf 12765570287405265141786) (lf 3424585)) (node (node (lf 119307817394313) (lf 7822284277342989189172) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187619047604256) (lf 108861046964236) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1603336999258325028) (lf 100064618266635)) (node (node (lf 123708011454609) (lf 1026920777712959542) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047159817) (lf 122056931524646) (lf 7047159817) (lf 7047159817)) (lf 1080994217999302828) (lf 864791193341919286)))) (node (node (node (node (lf 1204357) (lf 954868683447631936) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 1117004865827602490) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921869) (lf 107764890763326) (lf 44535388921869) (lf 44535388921869)) (lf 1085498367919587504)) (node (node (lf 13758505101) (lf 810731502924365848) (lf 13758505101) (lf 13758505101)) (node (lf 97318390292645) (lf 8855464092651374805076) (lf 97318390292645) (lf 97318390292645)) (lf 119311307415701) (lf 3326223)) (node (node (lf 12147957909) (lf 1116987273641410604) (lf 12147957909) (lf 12147957909)) (node (lf 12282388627) (lf 1103509465208782916) (lf 12282388627) (lf 12282388627)) (lf 1810637) (lf 3473755)) (node (node (lf 87971266199692) (lf 9150539922645040398388) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 118757322850326) (lf 1613893) (lf 1613893)) (lf 131407277777123) (lf 94567328596012))) (node (node (node (lf 1409359877) (lf 1080976070084001868) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1080989262411497530) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 127556905664586) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 134155586912434)) (node (node (lf 1433735) (lf 1116976278525132824) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 9150666049822886068324) (lf 3288719399) (lf 3288719399)) (lf 118761350283414) (lf 3309861)) (node (node (lf 10256632915856606773254) (lf 8486529189186280128556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 96766150443016) (lf 105015642841255) (lf 105015642841255)) (lf 1826975) (lf 3457383)) (node (node (lf 12819112095) (lf 9150620987438333214772) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 108862389141536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274597) (lf 94567328989228))) (node (node (node (lf 13221666949) (lf 1035951068658057312) (lf 13221666949) (lf 13221666949)) (node (lf 11879637129) (lf 8412670166292385923136) (lf 11879637129) (lf 11879637129)) (node (lf 14966972615) (lf 1044943972181082182) (lf 14966972615) (lf 14966972615)) (lf 2007261)) (node (node (lf 5436219409) (lf 9150539907251877609496) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 134700107169812) (lf 12819226791) (lf 12819226791)) (lf 14564368537) (lf 3473717)) (node (node (lf 18143619751945) (lf 9150404814656219037748) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 8560181037701221892104) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 3408249)) (node (node (lf 87046201075363972919787536) (lf 8412580088802280210486) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7047159879) (lf 130852890460196) (lf 7047159879) (lf 7047159879)) (lf 1117024664621465828) (lf 1026919677798285323))) (node (node (node (lf 684626317392527492) (lf 1117024658312331376) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831861283) (lf 1080969471202246720) (lf 58827831861283) (lf 58827831861283)) (lf 14295916739) (lf 3547567)) (node (node (lf 10403111059) (lf 810742498040643628) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 16443113520) (lf 16174686381) (lf 16174686381)) (lf 122610245066907) (lf 3244363)) (node (node (lf 1269787) (lf 8486367063997741006900) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 127552744914956) (lf 106115624206496) (lf 106115624206496)) (lf 130307766132933) (lf 83566776221707)) (node (node (lf 2885984291) (lf 1080963973644107830) (lf 2885984291) (lf 2885984291)) (node (lf 12101532535098593280008) (lf 96768432144426) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 62129856929839) (lf 112155286781963)))) (node (node (node (node (lf 1204359) (lf 1026926277485690944) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 116555346772026) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104460) (lf 111063828348996) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974947)) (node (node (lf 7527046280383705464964) (lf 7822239225953552613400) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 9150666041026793046100) (lf 130303739125901) (lf 130303739125901)) (lf 9002984002601856041108) (lf 3162391)) (node (node (lf 12147925125) (lf 8265006130714777223212) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 134705744511056) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101321435) (lf 3342687)) (node (node (lf 120957017686156) (lf 8855419039062914973748) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042086981) (lf 7969885235038023893014) (lf 55531042086981) (lf 55531042086981)) (lf 128108608413863) (lf 954857684640038923))) (node (node (node (lf 4630618117) (lf 1026937272601968724) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 1117019159478976570) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 127557845188696) (lf 5436465227) (lf 5436465227)) (lf 2007221)) (node (node (lf 1695919) (lf 8412580072309605793816) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1103472077786349576) (lf 4228243499) (lf 4228243499)) (lf 6510288981) (lf 3260711)) (node (node (lf 12282175639) (lf 8855473077860397006892) (lf 12282175639) (lf 12282175639)) (node (lf 104465887019174) (lf 111059801817096) (lf 104465887019174) (lf 104465887019174)) (lf 1585320401457315920) (lf 3457387)) (node (node (lf 14966579355) (lf 864791188308705334) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 882793493264105504) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528037642341) (lf 1116987274916986924))) (node (node (node (lf 73735) (lf 1117015860944044039) (lf 73735) (lf 73735)) (node (lf 15637815461) (lf 8412697187890150195264) (lf 15637815461) (lf 15637815461)) (lf 7583965263) (lf 1949918)) (node (node (lf 10805715081) (lf 1008889886529028120) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 1103489670912180246) (lf 62126769446957) (lf 62126769446957)) (lf 136904298930389) (lf 3350935)) (node (node (lf 88520954929301) (lf 981883680853540916) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575599) (lf 81373255860236) (lf 12953575599) (lf 12953575599)) (lf 15369789635) (lf 3506553)) (node (node (lf 123708011454623) (lf 8486421108292781178934) (lf 123708011454623) (lf 123708011454623)) (node (lf 7047094341) (lf 93469628776486) (lf 7047094341) (lf 7047094341)) (lf 1630363545428901930) (lf 98963160465419))) (node (node (node (lf 352267) (lf 7822194189957278826520) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 8855392030659290234956) (lf 783720904639398026) (lf 783720904639398026)) (lf 1728659) (lf 3260681)) (node (node (lf 14161240211) (lf 7084369473998944649260) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 16443228222) (lf 12953460881) (lf 12953460881)) (lf 999920078253801626) (lf 3490125)) (node (node (lf 10671579283) (lf 7822338320538517733428) (lf 10671579283) (lf 10671579283)) (node (lf 5033730115) (lf 90169885884436) (lf 5033730115) (lf 5033730115)) (lf 9003074085041039229092) (lf 1008889885857349643)) (node (node (lf 12013838499) (lf 1008911876090232890) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 118758665027626) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040911055) (lf 119852807700491))))) (node (node (node (node (node (lf 155659) (lf 126450682773515) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1116998268757737530) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 107763951239216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856716849)) (node (node (lf 1663115) (lf 7084360455804573614104) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 8486529206778466173004) (lf 26941055131685) (lf 26941055131685)) (lf 1531272257522515988) (lf 3293453)) (node (node (lf 10182981044251920580612) (lf 918828887084318764) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3691421747) (lf 16443441240) (lf 3691421747) (lf 3691421747)) (lf 14832853197) (lf 3424597)) (node (node (lf 10805797013) (lf 8855355988668131672116) (lf 10805797013) (lf 10805797013)) (node (lf 14161584323) (lf 9932767252) (lf 14161584323) (lf 14161584323)) (lf 61029942616135) (lf 1035911486507892760))) (node (node (node (lf 1597579) (lf 1116998270033264704) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 1026943867054456890) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 13288210502) (lf 112713566560397) (lf 112713566560397)) (lf 1666396739890462770)) (node (node (lf 1302673) (lf 954846689523875864) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 9150612004428334268512) (lf 792728653582860428) (lf 792728653582860428)) (lf 14967054535) (lf 3195163)) (node (node (lf 1237015) (lf 9150449846254446313516) (lf 1237015) (lf 1237015)) (node (lf 134152566636692) (lf 82472499068936) (lf 134152566636692) (lf 134152566636692)) (lf 15101321423) (lf 3514795)) (node (node (lf 2080595991) (lf 8855446060660679245876) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 104463939911706) (lf 117111747289221) (lf 117111747289221)) (lf 1071984270166999206) (lf 1008900883859898412))) (node (node (node (lf 10000343173) (lf 1008926172627337306) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 8043699256020504772672) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 7969885260326791331908) (lf 6375989323) (lf 6375989323)) (lf 206716307161192)) (node (node (lf 3288473613) (lf 8265060162915189489688) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 134699301863432) (lf 11879702699) (lf 11879702699)) (lf 66526426865689) (lf 3244331)) (node (node (lf 1253401) (lf 7822239241346715402292) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 130851011411976) (lf 34638576050203) (lf 34638576050203)) (lf 123709890961569) (lf 3457393)) (node (node (lf 53328528793625) (lf 1026920777309962294) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436399685) (lf 8560081973902582349860) (lf 5436399685) (lf 5436399685)) (lf 15638257893) (lf 918833285130780683))) (node (node (node (lf 1237127) (lf 1080989264223535204) (lf 1237127) (lf 1237127)) (node (lf 1044931881714614408) (lf 1008911876761583680) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 6510223377) (lf 3227907)) (node (node (lf 1812111379) (lf 810742494819418156) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1103509462792863776) (lf 106114751783085) (lf 106114751783085)) (lf 1558297154224275530) (lf 3293511)) (node (node (lf 88520954912905) (lf 1080962874132086836) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 8560054939110678544396) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3383707)) (node (node (lf 15100813457) (lf 1008906379203444790) (lf 15100813457) (lf 15100813457)) (node (lf 7047159889) (lf 111061815083046) (lf 7047159889) (lf 7047159889)) (lf 15906676941) (lf 100059450884103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950724382778) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1026932871938015290) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 118759067680816) (lf 981897982089117834) (lf 981897982089117834)) (lf 1657386792259289136)) (node (node (lf 81000834017446539126980612) (lf 8264952076524132401176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8412697198885266473044) (lf 24741897609229) (lf 24741897609229)) (lf 117112149942421) (lf 3244303)) (node (node (lf 12147925139) (lf 1035922479140782124) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 1103490773510832196) (lf 12148170915) (lf 12148170915)) (lf 1843421) (lf 3359067)) (node (node (lf 14832378005) (lf 8412670159695316156468) (lf 14832378005) (lf 14832378005)) (node (lf 15235342531) (lf 107762206408726) (lf 15235342531) (lf 15235342531)) (lf 108203214782563847118798886) (lf 810742500255236140))) (node (node (node (lf 7158066364012550996100) (lf 1026932874555457612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1117015860944044090) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464516) (lf 130855172161606) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1859795)) (node (node (lf 1433739) (lf 1035911484024504344) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 9150621013826612281444) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14966907031) (lf 3277089)) (node (node (lf 10256524826167014998022) (lf 8265123224305089069100) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11437512784544503578662) (lf 91268592222216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14967070879) (lf 3457381)) (node (node (lf 6375858207) (lf 9150611980239078457396) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 127553684439066) (lf 954875284410613892) (lf 954875284410613892)) (lf 1908841) (lf 1035922481624170540))) (node (node (node (lf 11074117765) (lf 1026943867054456839) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 8855355995265201438784) (lf 11879637157) (lf 11879637157)) (node (lf 13893198023) (lf 1044942872669454404) (lf 13893198023) (lf 13893198023)) (lf 16712106200)) (node (node (lf 5435957257) (lf 8265096191712208519192) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 134699570298892) (lf 11745452199) (lf 11745452199)) (lf 8120901657) (lf 3260721)) (node (node (lf 18143619768329) (lf 8486322028001467220020) (lf 18143619768329) (lf 18143619768329)) (node (lf 532533) (lf 8560172030501967134728) (lf 532533) (lf 532533)) (lf 123709958062240) (lf 3391859)) (node (node (lf 10625612834976808763408) (lf 7527136373262611120182) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5973352519) (lf 11006509092) (lf 5973352519) (lf 5973352519)) (lf 16175145189) (lf 981883680853491723))) (node (node (node (lf 9739988966106397196292) (lf 131948912394251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8855464081656258527296) (lf 1400875) (lf 1400875)) (lf 6107603027) (lf 3350935)) (node (node (lf 10403094675) (lf 8264952087519248678956) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 1103509463061299236) (lf 132504104607919) (lf 132504104607919)) (lf 122610379350219) (lf 3457353)) (node (node (lf 720660063086346376) (lf 8043645206227906461748) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691323553) (lf 111060070252556) (lf 106115691323553) (lf 106115691323553)) (lf 1603338648727093284) (lf 112159246352395)) (node (node (lf 8265006124671624741008) (lf 8855464076158700388406) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12101532535098593296452) (lf 127554489745446) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 1957999) (lf 1008906381149601846)))) (node (node (node (node (lf 1335429) (lf 1008911878707740736) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 981901273039798330) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336231399437) (lf 108864402407486) (lf 42336231399437) (lf 42336231399437)) (lf 132507124990128)) (node (node (lf 11610988677) (lf 8855247886883911794712) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292621) (lf 9150611997831264501844) (lf 97318390292621) (lf 97318390292621)) (lf 121510330671253) (lf 3195157)) (node (node (lf 14295441557) (lf 7527136367765052981292) (lf 14295441557) (lf 14295441557)) (node (lf 819754100241744018) (lf 134703462613062) (lf 819754100241744018) (lf 819754100241744018)) (lf 1826911) (lf 3490139)) (node (node (lf 120957017735316) (lf 8265123228703135580212) (lf 120957017735316) (lf 120957017735316)) (node (lf 5704884293) (lf 122055857782806) (lf 5704884293) (lf 5704884293)) (lf 128108608643271) (lf 864785690750451723))) (node (node (node (lf 2483101701) (lf 1117004867103031372) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 1117018059967332410) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 14496235600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2040053)) (node (node (lf 1695879) (lf 7527136356769936703512) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 9150666050922397696102) (lf 4228259887) (lf 4228259887)) (lf 122060287819926) (lf 3162407)) (node (node (lf 100615582834835) (lf 8855464070661142249516) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841239) (lf 104462731952136) (lf 105015642841239) (lf 105015642841239)) (lf 1843297) (lf 3359083)) (node (node (lf 14966595743) (lf 1080962874132480052) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964839556) (lf 10738073632) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 66528037642343) (lf 1080958476085461003))) (node (node (node (lf 13221798021) (lf 1035951066443415563) (lf 13221798021) (lf 13221798021)) (node (lf 15637815463) (lf 954868681233039424) (lf 15637815463) (lf 15637815463)) (node (lf 16040714439) (lf 8560262136579375169606) (lf 16040714439) (lf 16040714439)) (lf 1941725)) (node (node (lf 9731940489) (lf 8265123213309972791320) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 1103500665894404116) (lf 16040452263) (lf 16040452263)) (lf 16711950553) (lf 3522869)) (node (node (lf 48930482233365) (lf 864790088797077556) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691372719) (lf 972852292208951304) (lf 106115691372719) (lf 106115691372719)) (lf 7181475939) (lf 3424633)) (node (node (lf 10805829785) (lf 8486367065097252634678) (lf 10805829785) (lf 10805829785)) (node (lf 5973270537) (lf 7969885242734605287460) (lf 5973270537) (lf 5973270537)) (lf 61030076604459) (lf 1026919680415924276))) (node (node (node (lf 1138699) (lf 6641602569237720039448) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1116998268758081600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295916691) (lf 3178761)) (node (node (lf 12013723795) (lf 8855247897879028072492) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 134701986218032) (lf 106114751766673) (lf 106114751766673)) (lf 122610245001371) (lf 3375437)) (node (node (lf 50031738740763) (lf 864790091615698996) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953452704) (lf 130851279847436) (lf 12953452704) (lf 12953452704)) (lf 128108474179749) (lf 83572212318232)) (node (node (lf 2886000675) (lf 918839882200645690) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8560081977201117233194) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 112159514787898)))) (node (node (node (node (lf 1335431) (lf 1035933476740448320) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 1117009263874179130) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495237412451287052) (lf 13153992772) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974931)) (node (node (lf 385055) (lf 8264961083723387158552) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 8855446081551400173658) (lf 97318390243469) (lf 97318390243469)) (lf 9003002017000365523092) (lf 3211543)) (node (node (lf 14295408773) (lf 8412580083304722071596) (lf 14295408773) (lf 14295408773)) (node (lf 99517816152213) (lf 134706147213392) (lf 99517816152213) (lf 99517816152213)) (lf 15101321435) (lf 3408225)) (node (node (lf 2214846491) (lf 9150566944242804670516) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 87971265249306) (lf 117111747289283) (lf 117111747289283)) (lf 131407143526599) (lf 954857688331354156))) (node (node (node (lf 2483200005) (lf 1035944469373550603) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 131948912394298) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 130856380121176) (lf 5436465223) (lf 5436465223)) (lf 8121147495)) (node (node (lf 7600842271574581133446) (lf 8486367048604578218008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1103478674856214536) (lf 7449468971) (lf 7449468971)) (lf 66526963769429) (lf 3309863)) (node (node (lf 10671546515) (lf 9150666019036560490540) (lf 10671546515) (lf 10671546515)) (node (lf 104465887019158) (lf 9127460872) (lf 104465887019158) (lf 104465887019158)) (lf 1585320401457315872) (lf 3506539)) (node (node (lf 12819095703) (lf 918834384642457654) (lf 12819095703) (lf 12819095703)) (node (lf 13893165251) (lf 91270471270436) (lf 13893165251) (lf 13893165251)) (lf 7584161893) (lf 819754091852234763))) (node (node (node (lf 188423) (lf 1117015861950873696) (lf 188423) (lf 188423)) (node (lf 15637717129) (lf 981890278997311552) (lf 15637717129) (lf 15637717129)) (lf 6510223437) (lf 1949886)) (node (node (lf 11879456905) (lf 8855446045267516456984) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 134700241387542) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 123709622493337) (lf 3440961)) (node (node (lf 84122774184073) (lf 1008905279020417076) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 84671790792716) (lf 12953575583) (lf 12953575583)) (lf 15369789603) (lf 3539321)) (node (node (lf 10805780625) (lf 918834386655871030) (lf 10805780625) (lf 10805780625)) (node (lf 5436383241) (lf 96768163708966) (lf 5436383241) (lf 5436383241)) (lf 1630361895557480490) (lf 98965375500340))) (node (node (node (lf 614411) (lf 8264916047727113371672) (lf 614411) (lf 614411)) (node (lf 95669055742090) (lf 9150539935839179931724) (lf 95669055742090) (lf 95669055742090)) (lf 14698569875) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 8412535047308448284716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 16443277380) (lf 16174817457) (lf 16174817457)) (lf 990912328639266970) (lf 3178833)) (node (node (lf 14698143899) (lf 8043699249423435006004) (lf 14698143899) (lf 14698143899)) (node (lf 5570601027) (lf 91269397528596) (lf 5570601027) (lf 5570601027)) (lf 9003056068993060733092) (lf 1008889888743620632)) (node (node (lf 15235063971) (lf 1026926274868150330) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 127554758180906) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16040911023) (lf 119856096297018))))))
set_option maxRecDepth 524288 in
private def p22886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa94216809c99870d9416c8c978a46197264ac12516a7144c0cc4767856a1d8e063803b05261d8a35ec0c7056a00ec0f9829304721ae4340808a826b1af435181348ecb0a14208809c81430354050476380f2338a3b0c0791a311d6603c8d148d270184349459780d6165a3a8c04700e91d3615a8c968e8f06843a34749856e34023a0c5af16a51cf60d08d068e6f01e4661473587d23252037c05d00dd05e603d81788473018411c408f80f2023a048c079012109de03e827682f701ec0bd408b80f2022a1fec07f07f90ef603183bc847b018411e423f80c208fa09ac05f026904be02f812e8263017c098413380be04ca096c05f02590fee03f83fa87ff01fc1ff408d80f20232396c463083509e603e82788ddb1d6437647278eb21cb237cc7650df1199e3a886668d331d4434c46f18ec23412331c7610cc51b863b086f08daf1b8436b47258e4e1c9238bc7270e2d1c2e393870a8dfb1c9c37e47338e921cf2397c7490e691bee3a486fa8ddf1d24377471d8e921cba313c7670c4d1c6e3b387368e031d9c39946dd8dba1c7235ac6dd0e011ace38d86b48d5f1d0435746658ec61992335c7630d65189e3a68626801f19ac00746678cce003a332c665001d198e331800e999f032c02e8cce993f021464f427b810a09ea203c087080d0276040809c8afb18e42be43258c7a0c92204c08708111036043840c849b01a41264283810a0a0a13ec08504f909fe042827e85030214140449b8c76126a1e2c06b0789051603381448af718e42bd45838c72160a2bfc6390afd160631c8580893b18ec24e44998c76126224fc63b093d0c8e31e8322864f18f4193464d8c6e1932691c04b190531760348c5c99f7179c32c4ccf99f601ba0aec1b300ce05746674d218a2a065a65fc1470d1701140328cbe8143028422085390d161d8435486ff03aa0b742354d1f80f2031c149803b0115347601580150765346e09b80fe98d702146354d198526031c660423b80c208ea03ac06500e9028606a84410141345e03284d900e934260078d090d053456674808e9a270bac05f42ed85da02fa64bc05d192d1bce3b186f28817021c20542fb85f602fa207c087081d344603482c9017d343e108834f05bd342e685840e9a1b026c21c4cc38066023a64bc2e3192e330a685c021017d1a5634a80a09a131d443334d0780ba053c0974d058d160282349c69304751d3e3b2874f0c4d340e02e803700dd34061b482e299af003c0508cd70cc9336e0428cda99fb07ec67e4ce999d20282346c68d014133661a380a119b205e267fc2cd0c250b3e04282ce99fb021414a828099f71a840e74cf98cf61a0a67bc34f19eb0d244b24cf386960d3c50146df8eae1b7a337c66f0e010b3e10082cf050519ce23784c70ce533c6390853e8e231d9438847578eb21d5a382c7650e0933be22b84b899db093c19e4cdf83d20dd2634c5b318d11b0e3b086c28d771d4435d46a18d5a19ee3a8867a8cd3017c334468f94760d2c4d9466981421a3c33486a102691b163628cdf05c11a063b186809993189c664872899d707a41bb4ce98d161d8433f4ce7818e0a4c1704ce5808a011c0cd466f814219bc34a46e78d1e028235fc6bf0e361b9a649c0471925338e04582df19c31a0466fc7630d951b4636880a08d231a440504ccb8ea21a82368c6a10ea21a3a348c6910d4604b2336c66d0da11a763b0869c8e8f017c01b80cb029e01bc05087470ced1ade66586b699bb1d8435b46a78ec61a9a66dc1fb050533663538cd78ec61a3266ac6a903a1334e06881cf01421d1c3544cd181421a3c33486a1025d333e0768144999b1a74665c7610ced1a5e3b1869699931d9c3a64cc781a23302662c0851989323e0438c8e8e731d9439c46938d7e02843368692998b0b4413f418581060612661c1f70471061607a818499830b7c05086c90e8f1d8434546718ce21d1a65fc0d700e932f61148320993b020c0c246db85fe186a33ac4c908ca170c64e464f8cea1b6a102c63b09a6193a101c203040a18d2650c515194119ce243870b0c9219cc3ae4cbb827a0d0265cc63f0b76191265bc7550da71d943694cb58c7a0c341914cb3923e0d244864cb18c6e174c3264caf992200ba656c707090d1b663b386d8995718ec23884d50a26045c24d47078eb21c1a654c7030e1f1d9c3874ca783d21542181cca30c690bbe18182ef017d32963088658994700a401585649943079404a819884f70b4413d4c9f859e09f264ec6450a7a1c863ab87590e41326e00a802b075d31e61c58c789933021c227838b081d0c8631e832096a732645ab83d116a5326664a8b5907aa2d4264bc6b70ec21b2264ac3e7079e2d52649c06501ba059c03a46a38e821a8a2cbc3c50b2e18d205bc0b1016e00ba648c1fd03fe18d2647c451081d3236309861b059a322e22c80be9913143421a4c878c5e12ca642c43d08d5320e06e806502da01d2640c16909c11c663b0871898ff17ac32c46518c6e194263ec6370c9d31ee070830498f3021c227840698ef18f4114858298eb01ac1c183c498e711ec23e86330c560c84638c231043e00ba637c641099a1922636c5150cb131ae169827e98d3191c2b58c678eaa1cae3b2872a98cb09241a04c6387f213aa630c6410c91317e23a8477005d317610082cf0499316e23084651509) (q (ReplayFast.packedGroup 6 0x394e0438081004e004c72883b30861394604380810bce10d2727c45f072e307a726c4d718f9121e1a684869c971c2c2424e498bc219623c8c5150869121e3c88e4d090e1e7a71dc5031c75121e3208e390f4e121c2378e4b0a121e8a243c4bf010e020404186490eaa1d7438287251c92121c24281c5020215040cd85150f3610642098b6e9c9b144c0408083033604841a5878e9c97021c041846d08de13fc3d14e498102020c0cc81950a12040471887a29c8f08941534e278102021417c8e269c8b195c1554e398102020c71c4e4386a61f0a720c50b09a236b271fc087010210d271ec5570ad538ee04380830a3e13f271cc50f03d2066271bc631064938d61fc84e69c671304718c46f090d38b604380830a0a38b2717c34d0f79325604080230026020c64a81949c5b11cc27f4e2b8cae0662714c5950c69389e2f282aa9c47195c327c0850102388a198c3310c9e191a712c087010611e429685009c470bc41554e2184420ab23afc64106621924327c64f0ebd387e12d83769c3b1c2c2434e1b83c20dca70cc0810106143c0f18198904f0d244134e1789b631f270ac0510139081e10382090c69198e03081f30cc5384e204840f0a0e373a708c0db052e0272707c0e1036a02fa706c0e11c1706dc05f4e09836a0b2c1b783649c0f0d445374e0598ce191a361c0670d85380e28784d11c0311c46c54dff8aae15b26fecd950bb537ee3068df98ce21d6a4a8c951069e27626fbc34f11051b162e583c48d8701ac25b444988ae19721c7c4a7071e19742cf83c487ff175c362427980661054046417789ca0fea006c0530249001622485d7057e032420a808d0cfe1b0c37083fd07fe00140068d8102ee09e233dc67b0d0537d667c808a9be70c6418b4df1810a0b4405f4def85960d926f6c0fb1939334602f8cd09bd7015c0174de98ac218d2171c60705c5372e2278dca8da3068436881329bcf06ec16883649bcb13441d74de38546378606d809c9bbf0dcc0c786589bbb145404d819c9bb7071429f4dd98aaa15aa6ebc2f106ed375611083209ba704541914dd18a1612626e7c47909f5373623984989b970e2c1e24dc988c231326e3c5691b8b1c9c39d43b78bc2186a1d6c3ad00320eda6e1c051084e0e141d74dc18c6216026dfc50508e6126a6dec7050e5615a431184849b7718e432c4db9845a0c926dbc3a5093d36d637c871e9b6704f425c449d88e212726d8c229064d36be317857d0af6015c1c383ae9b5b11c424d4dab861a0c926d4c63d0cb1369e0f483729b4b1c6c37b4da38e3e14f26d0c13d09aa12ca6cfc55f005d32b603d807f1b0611bc65687129b3b0bfc1bb4cfb8c7233ea435c1cd0a81215e08f849e9063157c2ae802e8fb312fc242839508711eb623984f88ee71dcc3d68c9710ad1dce3b987150e6617bc435807f00fa177217dc2e905f51dce41887ad10ae148c3ec877300ee364632e85fb0bf2076c2a641e78bf602fa0edc1e703b602fa436c1210649212608b849a907f0b64300483190da1eb442b87d900fe01e403e8d911092147c41f88310cba17bc43585dd1b371cfc37e8d9a907f1eb442b851f0cba1eb442b851f107e13e42008d978c02361616c8660907f1eb442b851f0cc2197416c883f0802180241fc7ad10ae147c32e85ef08da361441f807f00fa21ac2ee873b0a921c1c25d8485072a365c2174d9b88c210726c2c7ad10ae147c23984f90cc2197416c8d849b231eb442b87d900f601fc6c184e9107e145c403c4d10a911f6603d807f0a06142c4248d83107d1eb66c887ad0cb218f43ec834b100d364603d807f00f2144c2848515107e21244188d830e2a1bec22f841c90c70be430b47ad90c621b42f287ac90c736444314d9980fe01e46c748639b32218c2f487ac9b3321ac6c6c07f00fa36326c8c07f00f21cfc37e8d911b2f17ac3d6c7ad069a201a6cac7570e75364e17883709b2320c46c7c463083936362ab85de9b17048424d4d898646014c1904d8786ba361622986009b0711bc2754d8180fe11243784ca18102036405f46ab8a2a328405f80810331073e0e786ab011535fe34e867e9afb143c0ce452b8a5635ee23c84f8886f17ac21b4d7981161aac0e844a5894a13e2096c1ab065604b26bbc4790a06147427c46c5850e07d43624d7583660dbc0f74d738b3e18d26b8c5650c6935be31d865899b3144c32c438d871e0e3431a42bd80fa0af466c4d6d99c60eba6b5c1910cb135a629185489acf17e432e4d65863604126b1c30d0641358622086f09abf019c0df80be9abb148c3304d5b83820512108c6b10421335634e8cd49ab3030c019806e9aaf070c1b24d558bc619620bcc347035205e26a9c1c31915354606f80749a9f015c1d746ab8d021aaa6a6cce30765352e19b863499170b6464546a18d4207426a4c4190119351e20883ae801f04bc351800e9a8b0e0c1d74d43805a0ec26a0c6370cb134fe3788cd49a7b043c10d802e9a77144432c4d39992208ca69bc45718e934d634e812e854b0a9432c4049809201d2699c36505b21972698c1bf1a5f03b40a24d2d834e03a409746c585661b1413b4d2b9a420272694c6a3025d349e0d3812e9a4b15dc1d94d198e1e139a33dc67b00dd34561c183b09a0f15dc682c38307653406665812e999b33340374ce387120e1c31a42a5809e) (ReplayFast.packedGroup 6 0x85666b8067042a051c2658e8d079a1e2c2708495171f2e3c0a78bb28f172e540a78bb8842b116c66b806700ca08540b9878b099230da10ac45b19ae01ac10a8bd789c2125473f4bab97560f941e68c2c9757306c1ec8c24842b116c034806700420074008801f09aa2e2c1e683d9160a30e45f48b93176e307c61d84a1019606841d98b9d0ace15c45e782150c692e7601080111a492e2e0358c2688b7335c035806900ce0194010801d0022007c233884316022cec5f28b9118560fa41f58ea1185230b422d8b85092a138464083b3028e12845da85670ae215dc0d086351796085601b8d0303e619dc33c869d0cd604cc10a83291be5116e035884300ca2cec0338b9108be119c080814b01ca2e2c33b86790d3a1a045ce8b6d08b605bc0c48d271755116e421806500d62cec0338b910296040422d4b9d80ca01ac59d803501192e2e032806b167600d40338b91029601ba3c2c2c31b0119ee33d808c8f0310b432c47798aea196239ec0e50a7f333439e445b87be0fac1f4884308b6117c233846519ae01ac3c587790c961d543ae872b0e4a14fc3c28781173a2f5c2708b8b188d2f5e23885111b6d2e7662b8c49074a13823c4c5c51d0d1e163c48ea30f0a17dc03580690b5a154c2b446d186560b043684b8b80ce01ac5ce81a100d22fcc00f85670aee2f5c01b8d0303e619dc33c869d0cd61cf40998213000e0cac142874718860aec13d8c0290e717ac686484388ca335c1e783d107a60f1c6b788730c961d543ae87050e4a2e2c42184890a7e04040e2806700ca2d040b784e097173a141e983cf00ca2e2c5a04e8587a20f4c0328b449adf0f4c1e880651ade2d12741c0210022178c2f083b09bb733c43254d6f878e0f4c0328d6f16710fee1c083fa9adf00840088d6f0b9e0eca6b7ce971bb612446b74b8b878e0f4c31d8065167212445c586591bb7008400885e30aea0ec25c5c3d3078e019459c849500ce2c9c59284bb0b5e119466b88730c961d743928b8b1d32052429f4b8b80ce01946ed816e816702cc052814703de2e2a3b7c06500f201fc3b78b23084e2cf23b4ccd109aa1da266bce8318fa1934269806b00ca00840088cd716763a147504cd780ca008400883d3078e335a753cea116753a96035806516760f445a24ea38aaa15a266bce8516712e2e0338065171504a6095812919ad3a861e983df18353a7e0348065165d3a762f486589d37040c2444e998ef611943c442379a0619dc11b86f09d2f01ac033847109693a0e7418c7c97172dec5c58b2500ce019474ac149164d2e2e0338b7b00ca2caa5bdcb7b029e05545bc4b7b96f6052c5c54135826a08fa741c4d31d053a4e0328b3e9d23052c5c94bbb829e2eea69dc5e31a753a3e28486589d1b01ac033806517222cec0a78bb49d1717a41168dc19b820c82741c64d004200442e883b31d053a265c98b3f029e2eda743c06b00d2156c2d44e858ba20eca741c065167e3a060358e7f984e39f61e68c1e9b47394c6d1420b8c5e18cc1054e7b81f603c40cb4e798a12067273bc1f31ceb0b0c11d4e73824a39c628984989cdf02dc1e246c788ae0f12203c385080d09de01d82bf03ea0a3c33386c704ed13d627a8c9c872311ec1c886349cdb01541d84e6b8a0e10042954e69833235f4733c0ef1939201e29188069ccb076c72c4e638e661c52730c7550e5615a2386c5f70cb91b5e31f86448c4b11c431a456d87361224384870d0e3a1b5c2b686250639397e1cd8e5d8aae15a272cc50f0a9939561ad8660996f11e427c8dcb09711b561cc85c10ad118862de86210e3a15ac30e86250c8e32dc18e46218daa1d6c18e86210c8d37c60da8df09ca712f42df8e4f873636f2721c6571b8f06640cb804d01392fee2ab8dc70bb12d9618881130649212e2f885590bb1211e2f5809b055520ee080832690572cbc5f183cd17c920a65ee8be70bae2fc2404c7270e891fae381801a8f4f020404285e9045a0ab2381c081010a0bc411082a6890f088419341678102020c0f081948037121c381881302ce203c3f586410f2a006c32386490b7a20141a987c31c7236c44008121097e1fea00dce3910021d74392875b0ce2203c264801b0a2e19742f785c308ca182a00dce39100202c405780ad0036020c29f853d038a118c35587f682cf059c01280af0f4e1e6c12647a785fe059c243879504ca1e9c1148e428f4f059c243870310261e543d3879b10111e9e40282ff010202142d987a397fe2dd41458c1082cf121c38188130f2a02bc01285af0b9e0bfc2e48805049a202471c88010992059c65c8c671bb1059e0518013041a083c13187c300ea0c9c0b383768e07121c726864d0ba61e54407880108ca02040428b7117f60a2c1478c0d04ba2f3a243c7031c9a121c7174703890e1c0c717479f85262d923cdc2ff0bee1862381c081004e004c3d1820518fa389425d8e55075e1e6c41d8847105611bc1cb848516d61c0c38784e7082a307a3cdc205004e004c72a83af069a1e7c727879a8f4738940428e530a2a32c472c87a70f46211c425882904e6118c5fd47a7810e0d343d387b90f36118c1fc8c309cb30d343da4e538c9a145c31b80810106066c32c8e591ca5396e230860a9cb3184432e4e538c6e1964043808118fa17442f68e53092a10c272bc0870106142427e4e558a2a))) (q (ReplayFast.packedGroup 6 0xd042c686310b5a2152196ccd710be01945a18067164e01a4597806b06560cb459b86450eaa196c3958b470b1a215469285ac825b07dc22d806505362cfc1e38b391d4a0f4426f84bb003a019c59380e500d22cbc035812d166e150c5a185451086335c42f865b168e163442a85ad0c6234941a0871d0fde1d6c196864483ef116c0328b3f003a019c59380e5165606840698c811a0207da14ac03f04ba2cb20fbc06500ce2c9c0d086ad03a1023e03c806900ca2cbc05a805b003e1a0433281f703e62ccc596827d050a0a5404780c71669116e14d83d307b230ec22d80cd05360f4c60684df00d60a6c1e98e7f08b6030c5b88691003a019c5c980e500d22fa4582803504ba2f3c0f98781014a008400883b1013a3a142b382850d361acc1094691804200442158d0c88b7007401a806f05360f641e98c3b0cf2116c348801d05360f4c0338b9301ca1a5c3408035004200447418411084e02345b84691803a0a6c1e98067172603940348be90cf21a5c33b8035186201fc1c08663179e2e6c5ce4547834204be072812e8a8706b4097445b85360f4c73e429b80d61e2414d8ea1184d0a6e3c4806b05360db661683eb184d0a6e00e806700d62e443c4814b006a309c067885b0f120074033806b1722052c07286a10a86309c067836d0a8a30ac0d6844108b6151c580829b18120dbc6b78658853701ac0348be500ca016c00f82db056a1bc403e807917f22db4131829b04f50db63c4801d00ce01ac5c8814b01ca0db461581ad025e1e24035801d006a019c5c8814b184e033c072869f0d461a5c33e81071a0612045ce8bca88b7019c0358b9100d22f9402d8343182e0b04195876d0d210db603586a100ce2e442a18c270b5e12ec0348be50a2e335c22d885f0ef60db41aa832b06861fba1b6c06b1812071460b836f102e0db436f864a8ef71e2400e806700d62e440a58543184e145c22d877b00d2019416d826309aa2e722a1c78900d6150a742c02100223a0e5cd83ae81170a4c0454e818a2636da6c0cd8107be0f9462a4d81988a0fac6244d6f816a029401080111d060c142f585e907611a8603586a117692e6e24081068d431e24065801d006a01ac0338b9b19021a845c84c818a6e3202693c1a1199d2e6e3c4801d00ce01ac5cd853f81ca055406580350a7d343624883ae8d4306843504cfb8342032c3504c818a72116a0fbc07d03ee199262bc0c501191b0e317849e803b1b0c00e8bab80d6019462b8b3a96a30f745a84b31856a2cc25c5c3d11a192cc615d8b308d43053c350806e8d871b0c1ef801d1d01216e33b806e8f170a4c04746c38d8600740358c1a8dbb1d6c32545198a321b7435246c387a60f3400e8c1e8cdf19bc23546958d2a1b7428c423783e608e200ec01d00d6019411b8495164a36045c24237846e0084008801d092214541d7401d803a145c36144df80d6137c2a1c54307ae1dc61e98c368a8720e4614413387ae0f4c1ec8c58803b349c099801d0ee21e2c1e983cd07ae216c2a18c4c90b71dc43c5801d07ae0f341e98b1b189a196474b86d08f1700743b8806b0f1620e61f48c268f1701ac6144771803a137a2a1c0210022125c28683ae89bf01ac0328b3b16820f3c59f44698bca196200ec46900ca2d0c693813308d21dc403285430f160f1c00e84df15822ce43688658803b01940108011003a2ce23c5c4691d251dc63c4846988d20f7c1ca8e8088d304cc0358021002211a42a1878b09be1dc41d986d11b751e2e693806b0042004400e87719d42307a368c02100220ecc2f383ae803b12541d983af0bce0072234c06b18560f4c61c4237804200441d98cfb075d085631c85e718d904ce693821519ae217c0998b8b097608dc42a85bb0c7e19143aa87050da20f4c1e6878b0976135423446d1842a335c42f823710aa16ec5c584bb0c7e19143aa87050266349c0328b3f078e2ce424a8469891220e211bcb8b0266085466b87711a4e01ac034806700ca016c0108011175608dc6b784951d3e2d0c5938c8109c20ecc59581470b8a15c442d85ad167e11a421f86d10cb62cda6b7cd2702662e2c5d5806518af2ce41e38b3e846f2eac66b885f00ca08dc5a24bab87a60f6461d802100222eac24a8d6e97570f4c7404b8b9d2e04cc10a8cd710be019441c84c317562e2c5a683c716ad2e2e10a8cd710be20e42618065175601ac1ca874117152eae10a8cd710be20e42618133079a0f6441c8b8b9d0a192a099c13300d6019459d8ea1171521462d78baa8f1301ac0328b3a846f16ec2e085c310aa21443c4885a82670854693806b171604cc24a8c57185104ce66b885f00d620e42618c29004200441d9877100d601a4033806500b6320459d8e8d17ca2e445da80cf07d606846168b9d1796340c33b85cf0b8e1a7442d88550266117411b4c57842a335c42f8d27099e045c3bd4c5398a60fa41f58c5698a7314c1f68c549a4f349c0358b849d0b1d5438284889be714446dbc471093d349e6938d8187a62e1a6b7c5c70765349e0328b249a4b0e542a985710ad2214210ac537042934361e58b4a988f156c2be4c038c5e12d210ac2151805007600e8011024a310e31e8c6c9807019422d8b3e97e70f346274bd78a2236b210ac45b170e116c10a8bd702d21e2a5ebc45b186e01ac22d83d7184d1e2e66b806b17ad) (q (ReplayFast.packedGroup 6 0x371617f837099ff33fc30d4d9b8b9e186a6c0c4db0ca135e61a9891e9aeb0d444784301827a12ca176c30105d935be2e08e5e9a930ebc2c04d478e16122269ec55b0b8a15f2692c2f50c3534361c5844f0811342611282a89a0333cc42d4cd78992133c46d4ca98a220e9c42b4c9f88ca1502645c0bb028932060f4874c98c70d2c515486f869621ba62bc02b003204924aec34912b9314e237809b097e1f64325497192be210e1a48970906720cc1a5884298570d3c1a589fc97f30d3c4fdc34b13f52eae183831c973b0d3c52a4673820619ca5cdc2f5055d075e0eb80be8fb314543aa87050fb1212e1ca8796841308240fd857c8c9318fc324884a8daf16dc36b4b918c5e12c25c5c5c30c892cde3aa864a966b0e442074b338e722cc63a1860a89bf11f431a41338266137a596c46f1b0632a42424b2388fa050425c4aaf9b7a1d52439c057076521be1a78a0690bf12fc244485b99ea25da42ac2f7055d210e1a789f89067256c1a4896c905b02e40f747218a821c84325481785e20aba3f7c5c70af908be1d4822f0b011f760d880be8fa3173c2be47bb9b8a15aa3dbccdb055d1ece3aa86448e9b143c734427780f209da2d9c0c51af10af61138d3c835306a415e412d8b6604b2045c0d101150b8e06a82e2819b03343a6445b8102116a3d4c0e11ae91e2e01d878a8f4b0f645c546258c7618923d0c0c91a911e761658e0e8e9303443a447998072315a3cbc51510e51dae2d88dd88e6f030c39b4469837a11a239fc11519691cee027823289bb17241e2441d89ba107406d441f88b20b4c05f441d86a61cec20e807f00f21cfc3db85e1083e1ea239fc41d00fe01e42f485e5083e219239dc86f0bca1eca393c4630a791c6e1a7834b0fe5137606d84dd0696202a38bc34b06a61e4a26ec34b06a613742f4879289bb0d2c20e807f00f201f426e8d9b0bbd1bde0f48e5889d30bc466f44dd8aae200a20ec41d0bd2179c274441d883a20b42f583530f51107620e84dd0dee178c387c3530f6d1bde26e84e986a61e6226ec5e50bd620ca20ec3530b7e195c20e85eb0f6636342ab873b0e7e1ce43ab87270e2e1c943a18e5f0ad20d3c3ce83950f2e13a43dd8c7d097613743d284650bbb150430781c505b60dda274c07b00fe191c325861f097613ac24c84790f4110761a587f481b7036c3b587e109d21e3420e87c70bce1f543ee85bf0fa1107603f80790ed61f84230841d0dee1c6c387807b00fa1f742ef862318c617743e744e980fe01e42f485eb09d11f466c685570e760a44393856a8bbb01fc03e85dd0bde1dbe296865c8ed701fc03c876a81b701fc03c80db0fc21dae2f185e109d31f743e387d5083f363439f86fd0732107a06dc76b00ee01fc03c807d0fba205c3b7877309d217746c685df0bde1f542a9865d0bd2171c2d385a50cbe091c1008455038602fc5fb80db16cd13a640b807b00fe1cfc39c87170e8618342f7865d0a2e13a43e7851f0fa21fbc3e385eb10851dbe40b87dd00fe17c43b7884a902f205c3ea85e910871e341a687c0902f16bc2de864d0fc51fbe2318d990c1e1bf43a54789897619123bdc5cb0c991de61ad865e8edf1ce43a1860c8c933654324476d8c6216a23b4c60f1bf2192a35bc6b700dd1d0631983408e6b114c16986008dbf11e429684b08da314b46e746ad86960d2444346a1986a31042eb8bfe8d370e746ff46918b7e16e42e18aae89eb0f4c6c0413382661d0226fc13316b21cd45ad41338266314a14ac033052911a607e84f488b7019406b8c8a865b18d467182a58ac600ba14dc59b0d8d08061008c9e852b030c6fa806e8473143c23441f783f209320e7c04b00e904b631f85551cc2191a05ac58d1ce902ce28a819c814b144424f408f8bce18e4034c50d0cb1016e237848480431ae411c401f8c5612e2008c1a10021007606281ce802303446684001803a01940008011003e052c0a68b40803f004414d806700ca2c9c1eb8b948023007400080650536019c0088b2707a63a42008c01d0002052c5d5806900ca000400e814b165e2cfc00f8b2d03e63a940fb80210022016c1d783b1092215d4096405b800200740a584110ede039414d806500b61454096842d084a2c8c59e80c9011a0e04684401f800200740a581011d4a2e7400f8e410165007e0088021000200740a58ea50aee0ec42088b9d092201940528b2301920a6c0fb8069165e039405a801f06ce04b42f5842504fa2cf412e8b3316620e040478b3505161b2c16f412d80ca000400e814b15821962052c065000200740a58ac1014a04b20fbc065000200740a58ac1014a00e4020803f16462ce4596812d8d220a92000c29b003a019c032845b164e039426f8b3f078e10fc7528b3903ee06b41968b35052a1a6c000806508b600740338b2701ca2cfc14d83c7167204b434f86971d4a01a45978ac100b61a843688b9d165a07cc3328381167a108c32c46a180ca019c59380e517351a6e032845b09be2cfc14d83c716723a94560802100220ebc1d884910ef10006096869f0d2e116c032829b167e0f1c59c801d00ce2c9c07280010ede1044742432d80ca019c5938069165e008400882b501aa33443b48d470edd07de0fb845b00ca0a6c59f83c716723a941e884df097601a4597806b00ce2d0c2a28843065a1fbc1a1865b168e) (ReplayFast.packedGroup 6 0x15a27c2cc5f09313afe1148d629667317413245d996661762647cc8f1d7d3e0e2968f269f030d3c75d4bbb835a04ba5cbcb9717762d0a424c513109133c62648cf1197137e66fc86469ee318c41a046c38bd21b0c2c04dcd840e0a0a045c03901150b8e15c82e28a8f05242a34437813610da117c5eb045d116e0e1845a8f17031c3c5447f8a1211fa219c5051b9904a602f81288143069405044318866195c21842e785ee0b9c05f45038a063dc27bfcd850cb93df62ff865e9ef701541d74f7986220c8a3e8c1ed1ee517e62f087d083cf17e40f34f77880213e27bacf730cbe19841b983711c1b0b347064f7386be0d7405f4f718a3e1532403c50b100d3dbe5c48b4102962e5242ac09310a93db66078bd116e61d9c5f54e9f8106020474f4f6b800200ba7b4cc21187a0f2c6144f67828212d40be84b29ecb05041a04f639e4a137a785c081014602b47854137826e0d0236dc5cf0bc21b6a7b0c0d7013913fe28484fe9ebf160c2be855d075d3d76318833e903f16ec40f4d7d83d235f26cdc5e11b3513fe78684ff0a5606f405f4a599d760d3c52c4b6587562d927adc47308ee32727acc5131d46045c752420984120a0a416c0a910593d5e0d88c9c9eab06740cc80ef00193d4e02a81249e6f06d40ca4cfd99fa0a0c16986189783157c5e042e9855a0abc17482829d2b08c479b4d49861a37a25fac4cd14f5239e1a488e696f72dec5958e9516492f062f08d488f3f2fd43cf8bc09d3f028c0568e9e9e8f021c7a34f51822a07ba23fc18108fd1e86163827e807b00f43d04f4f83f60a027a6c1b901ea05127a5c3731e9306ec64e4f47870a00ba7a2c3530696242a6a4c017005a35227a1c2f9055d3d0625f88a69e7f0b441414f3d82860d020bec455078903fe0be8197036603fa79dcc9d032d13ee363861882ff05fc27d4f3798e23cac79b4f399e4a18d279bc10f06453cd61c18f2a81f30d0407c86349e670f441f58b3a9e6315f431883209e5f15f4318855d0abe0c94796c10f005d3cae1878311005d2d961d18b649e4b0c4c7924f29926612f44964f2788f23c32292c5250a993c9618a802e96cb04845b24dbf8a2611cc27f818b1b7d3c8e0e68ec188be150275ccec11d72132c5494b6596ca0c94187802e9e43062407a816e9e3f04841934f1d88fa0c5431a4f1b81361e4278cc13d06853c5e08a83269b6736cc2704a69897e270252ccebd14b212f45344ebd89863af278ac3170c693c4e02a83af024a0c346714f11828612e2787c50f1a8103ce07880f30c69077e05580bb03dd075e0ef81d6886f145421b4f0d8a1213e2184c309060e2712785c1ef03291d360ed80bf01261d3223fc47f09f53c2622f89869e0f08941564f058a1e1962781c4cf11153c0626184cf10f9234e26184cf11a53bce0118ef29ab712d46ad84b08dab155c36a45df84de177a77fc6070cdd177e1fb85de97ab15242a8852703b52f365e08bd50bae2f3277ec5bf13753bee2ab85d89a17114c6854ef984d601241324ab78b6a2ada772c1e91b393aae7558ee49def3bb41904ef58a461c32779c013024a3a8a2b6c1030ad936462878d90852316c42f882909de3144c24d4cc78bea331a645ced919150bbe17783769ddf07846ce42a58c6a15841524e87872a3a1a331c6630ad53bb610d8227005d3bae2f184388d370e746a3869a9dd311ec6f44ee7869e2532370c5f70c251b76370867e8cc71c7436e42118cc607cc10845db8a661972148c2910e861cac39c8e3d051a176a633cc670c9534663228c6798ce38f2480c35112011ca668c87289a17021c6854da3897a368a498c93113391eee1a9893c8523155c306828905221eec2ed4eab869e3aaa772cee512f1176e2ab85da9dcb0d4c4924da388ca368a598c4650b7e394c5984b3588a62cd2771c5af0c99398e73185d89b6b36d420d4d7987f2106a6bacd79069e35d26bccd7912e53b8608084889dbf065c0cc804d809a049264fc1cd193d3b762f785170cb91d5e38987150eae1ccc323861d0bb53b6e169865e9db311442054ed7845215fa76ac47b0c693b4e08e823106493b462328a7c81b30364028819a9d9f0b743064ecd8ba21932719c1031c653b2e2ad857e9a7b178469e4ec988de0fe425e839708be121420d86fb0e1103660cb819b01b20272763c017005a0eba762c04b04cd3b0e1d085809d83131475c4dfd9bfa191a75fcc9909613af62648a529d773aec4d484bd13293aee26484c313193ae64708eb7897a235275ac55f043a1602759c40b1d631144229865c9d5f15642f885da9d5b0d444724e858a263a12755c8f706a225e2754c1b5032d3a9605180ad03de3252751c0830102066a74fc1ef0331322e64c840b191612e274cc197033603640f7427d858e09f274bc393005d392631c8e489d270e142044e918b86192a6fac1171be93a362ad85c70b4d24c61a989309d0f11b424c4e8588e2134c24c44eb82ea13aa73fc4711cfd2ac62e185c115613a0e0a284b89cff134c2584e7584aa16aa2b1c5630c6939a60c5849e9cc3117c29e4e5f84aa1862622c3e707c20f546224e4b98ce1912431c5e510c538167028e5c9c1f0e6c72f8dff9c961cc26fac1e1033937661ce8dbc9b9f0d3c53445a58c5216926a3cd470e61367e380875298d3155431f8c688753160c2be83a91b3d)))) (q (q (ReplayFast.packedGroup 6 0x18d2004c2611ce9001e0d5805f0656001c37386690d76002c11f4007800e002409a4fbf8c0e0b820d1c1a3056e1bc26f5cce31bd51d9606a84430c0e11ac3b282e09e0f024c0ce4eb99d72233e26184cf0992233a731c34b13f1391e26384cd1521249e4938349122933be2f282f519dd38865c7834d06a2255a6b3c4a30c6924b61a48908910324b44404d29828612ca0bfc50902fd2e3e1a7835306962412451c515085d1ab635688a3069e2212433cb8f167120f632a86370c7618ac2a68db2903f149c6b347b99c5e0ab23d7c1a71a511eae0288fc689df0f4c1e38b4e880f108c27784068e071c0c2dd87b90f5620f443385af1c42207c1a887ae9c4317dc7df481f903e1c0a433c7b911861eac3dc8e271d7e1e3a3d5c7030b821eaa407c1211c411eae40787d70f560d3c40e47ab901e1f5c3dc8e2706a61eaa407c8050f7220341a687aa8f73219c7238f07101e1ee2723c5c30e0538862898ea296a7045475148678e0617042e188669083118c2a0483d85ea391a406c081010a179471047ff8102021471047f78102020c5a947878f0e131c42047838f06131c41e47c38ffe1fdc1fc880c8f1f398c3c7834d0f85398e1a583530f2938be00980251c5d203e1a6880e9c5f0bd411944e787f2398c273482789a61942409c0af015a0d92381c5af0c9a3fa44098e2f0e06209a717ce2f10253fa677187e50696204a7f3c1e11fc60dda7f2c35b06e13c1e2f48081010a3c1a723c081010a391a7f1c2f100353f8605780ad00360d927efc0a3002601d27eec82710253f6e24a83b28753179c1d44fd99b9610d27ebc02d00560c5a7c3c5e70af53ade1108f169c97392c72e4dc98b823ed2688c5eb18d933e62f48dba99df08841544cc98b7e3e1a549c6390c5218dc2ea82570b591cde67c873691c3037402446bf87a60f7c35f48d58b5a1752461ce2700351afe35f8b1890fb33bc32e43d59a22169a098c0e50261010602083d510fa040c26186370c763adc31b84bb11c221f431b86550aa207a41a788c290fb130c66443d5808218dc31d863d07aa222c267899487ab0f5402086370c7621f426488d490fb132c1eac3d50c76010431b8a93099e233a1eac04102020f5431d835310fa37246be834f1171372631d863911a21a2c04d88c5075a0e647e98ac287ab01041ea8101029a05647ec865503363f5c1948dc89fb31a2c5604fd796162b04566826104be096457a8ae90d7a2bc26e4cf4d15b5152e0f4854a960707841bb46bf962a015c7e34041808201c47eb8fc70c7618e41d9838506f2372431b8fd90baa097c12c82610b0a2ba45788af516022c0c0f982b5088a08ec35f83bc9fb30f545854fd795fe0f6c5824fd387c60fa458846b7856a08ea020cac11b9201040a383d51fa618e431b8b0b15fe175435b8fd596020f4c58246b78b0a3f1c2cd859d00a2015c5868af1159a2ba473b80c30d6d3f4e1f18ac0808318e431d8031006a01045618d05158a0f3c5634dcf9b9e26a27e8c24d04c53f2e0d5812e9b9337247e54fcf8c5612ca7e6c5331acd3f2e31d86370c7a3bbc52c4c8d83ce185a033c6530c2633fc033862b191a02fc22b84b09b9312ec6e443d587aa0f9c1f683e10c7218ec5888ac7162e3f260258d049f8f18e431d8d049bfb02ec3298c8c9b9319546c5c1e30aa1332631b863d098a2262033c62b00ce01ac25a4c4b8ab217c42db8dfc91bb18ec66c456f8ade1dec470489f81e600ba2b7c56f11b921fe17e878983ca0dda3bfc35b1b2515be7e488db0aae3f1c46f85bd0ade1dfc00088ab06960d2444788bb0c7a3ef432c8c43113e144c28488c70c820c2c46788d7073a11bc6648e5c8adf22ac2b785eb069a21fa2b7cfc711be3f2446d88c70ade233c1ce83ad189616fc3c44d499b7a1eca625c8e111b6231c467839d11be0eb426184e11b911e2623085cb189d1c761fc840d189515be2388fcb1f92236c7e388df0ef623842de8fcd072a3f3c10680570ade0ec438e8d490eb6227c6c586410f113f3e7e68d8b092a0c9a6c5c6571b15350e00b8d429f9b3f1c7e488db118e237c1cc8461183d3f2e447834b11553f1e2e486e10bca3f1a7e4c55b0b8e3f0c7e3c87f069a22aa7e2c5e9055d3f0e11285e90af93f0628883a509313d8e7b1802e8b8b17dc2e28fbf8bc2184a7dec35b1caa1de41b983711c1b11647064fbb8a6a19820e9c53903a53ee61b482b70ec53ede2388f85827a12d27b0c5131f0901160228f609b4311c46d0472988de155c1ce856907f21ca27dacd6f0986392a7d9ce410a161344687c055093119ae35c86bb0cd61b346874fb18a26127a7d7c60108b21982169c2d305053eb67b986609f570e642b44fa98ba619426fccdf90c1d1ef643487bd041e1f92359c6b30d0d1e163c286a88d9f1abc3674fa7804e0ec2203c451080d3e9614582b305bd3e8e1a589129f4300b4015831719c53e7e06e81b303dd3a6674c81b3032d3e7602381249f3703740f74f99889a110c29e4f978b6e164a3f7c55b0fdd0cce02f806106653e5634582629f2717941544f9185b6183a0b9c13d02e53e3e1a589069f1b015c1194f8b9e5600bc08583228ac315841e085a89f13048465a49338c6612ca496cf8910fe12fc43e4881925a24cc26088809f131334263892a9a9318f46a44f8788c20e64404c60b1012) (q (ReplayFast.packedGroup 6 0x94411a806d0602368425d816b09b613646b68dab1cd6164434783f10dd61bbc382875b07e63a4454c43f380b62a84242861f17150fc61f983f10b86119455445918b22402c2dd863f07e6164c38086e88b231b5c2dc83f30dd61ba438287010b22164c2f8861f090a2a6a36bc63f0dae367c7cb424b8706012c7e38065014602ac79283c5049616846caced51ec53526070836f0609139e2ac85f109cd312e31f8c4a9a771754136441f810a107a643c6d71b2a3aba4dcc9b9190d227e0328047113d342e34885d518792f163cf8289051a2f12683c65f1c1a198267accf5032933f60ca819d0a123d2267ace79030902d661f8bd1186e30a405a8bea88ef18cc23a84771dda21b2673c39d1a8e2eba670c6310b4d32e61128f1a995f16d42aa8faa98db114c2044c3386c23df2610cc21099613144c64c21911e12f44454c138706300e22483c49803118c3074bf58f163384673411b88e23fb426a876502360e0c24c4bc7836a3eea5cac0131f4d2abe17a8d9a9503020415349b982fa300a367c0571a0d086610c8223005d0b7e06882df0d9e07524dbc4711ba126962e08efc933f131c5fa499b94de0d2451a49918c5a18cc6e644498a6611224c2c6310c66081c16782d30b4d25de1a5899e92cb18ec69d48f588ca1184540411b821a046c01744ef87a213ba44ac0c71f49216e4078f5887f711141fd47df82d61d423edc2851c410be617c8f928f5b058c7cf476589aa3eda3a5c5e51e851d1628287ac837311c47d9418583720612396cc9b1e251b060fd8cfc89ff11e427f40f9862a03e2174c5e505d116ae0778f208ac7195c2a4451986ba3b6a286c3130ac5112e28c812e85c7014c65742c38d1632ac6e141c98a1a154205ac0b503922dca05ac1f3016a0b0c1e98b4107a230f43358261181d07260f980b5078e308435d86cd0586083411a81c91866109c3968c0f04c603543038fe9008907260f980b50d8216341e38c2100a216ac35d86cd0d6a1ae4161844b00c60e041e9872d1682303c06b868b01aa0b8c3b287450d2607245dc45ab8b1a17bc11a83b900f201fc3b98b73186616ac2e38c37078e30840288385084e0ec23a2cc9302c62e245ca803f01ca1992396c3d307a22d041308c3c8e473a9c6134721873a12fc6a446ed86d61c8229ecaaf0c950fbe1f7885a8837179446e43ef912a0fbc3ed87df1e6a0d741af887f017e14cc735865d1a162f1c47a43ef883626dc4bb89a5130a118c4b289b9182614f432e872d0bde266c7fb87430e8a1c14376872300b632e41f74723872a0e5c636453d930a25944dc8c1312ee269420d89b708c61f6c3ef85170a6614f439186711fee183c2f782db0cbe1e247b9472d930a25944dc8c1312ee269420d89b708c63c9c1fb8d0d1cfe26441cb872d1b6a1bf40e2874b180125964bb89a5083626dc2318cf50eb61d7433887250a7a145c20d89b712ee269432e88f50bde25947fb4cf5883623d44b2864a99730ee473f89909827106c60989b698db3a144c849b18bee1de24d5c1fb05a5106e47a85e5083623744c8441b883632c44dc441b912a106c4d585c11c9e2cda20dc89511ea106c3aa8cb919e9106e44a88f50bca106c4c289b118d9106e38286f912ee269422f83970836016c1fb8f83133531b647a85e5112a3e444c88e4f135618e46364f919bf623d244ac977134a13242658895137126c62d785bb0dc226c244ace17112925de29189769bf717ac46e4d099bf6191a653c50f194d25964db8fef0b7a259267acbc3136125de67a86f712ed304e2dc877b1361152e287854a98033e441bb4965978626aa25bc4d9096d23d647a834d12c92dde2f482f11a110a2e6008b770516304a335c1f30526031c01d866a82ff14bc0bf50238a221262810c49520013f6e02a8fdaa03f03840f7501d9fae0e3236fc4b501da356a219c6df0ede08fc219501b80aa125464d8124a03317842be501797622e340a78b2ea02b098c809c2d5049940461068c6899db0d6c6764f359e6a198248ac34b122907ae0f5900ca01f0c2c3a74a7d87360e6453e500d85fa0dda805c9bb0696290a74bc11f092a3a5a804c1a103a1349e0a78d26a00f3dcc7dd81e6a00b149c801c5fd0cb93cd61b983711c1a197a035c06b1e69400602a8c5707653ffe014802d1d8e0ea41d94ffd80aa35327fdcd330cc105de22381769ff320c41168f1a956f18f479586348d231a4455b85c10b762ab255bc691156e2ad26dac45f1b6a3b0255bc5670d222ada7fbc4630c152e6e2f2822317353fd62f282f90c3538de7958324983338dc2bf4baf873a15a21d3c3a701490d1e60c8bff068e2eba7f9c2211ac5382e2f582ae99db0c346b18ced06e12da61ad8d5c96cf14d47884b61810e1144705428f851e2da45b0828716cd3dbe5c98b8702962cfa511ca23069626725bcc1bd19392c9e7b78ff316f205645934ff382a605345924ff1918a231c25f88cc8ec70ae43b148098b6215544044fef936216dc4db4fc188e23f027f6c4d51b5936e6188810f1b713c6e2f485809a5734ac0ca4bf7869a257a5e3c5eb1e352f0e2f482250fdd0a3e5e18bf7051e2f1a5e1c29305162f0a79bc1bb1e6d35860698d609fd7109c70a451b8a72146a7f4c28505c139d603580bf004e0f12334c59b0c0108fe1c1829a826b03ec07e800b8b42) (ReplayFast.packedGroup 6 0x11cc31a4f5989363daa7abc047093d31ce31d8ab118e53d1e1a4895a9e870d8405f412386a2242a089c1230225343e5c9814f167d126e687849a8c330bb430c49b7837213441d889b68c37194c30d4f3985c6127a762c0571d893cbe2e08f2e9e6b395422c8778973b2e74798c34f0692259a5ceca05069625e2089c1131ed504de18a8136931f2e744c74f2f8b863cbc51a8ff3069a24da797c5c31e273c4c4d645ff8bfe17f405f4f2d84921582795c1111ed53c961a7834912c123c64b0834d11e13c8679089fe923f0d3448f4f21869625ca789c34b14690a9623d82a49dfb07b48064ef7812e0ec2776c4d1136d38062898e009dc7178c6214edb85721d8276ac121090d3b3e1788f95102d3aa60f1851d8a3a153a275c51509d533ee01b8cfa9d4f3ebc32f41eb83d6365274cc2e505e602fa74bc0a905ae01d41334b358a2218ec31a8b35091610ba74ac33504c53a1629980be9cff0dbc6834417882e2dbe5b7841508262daa5b7cc1d08322dba20bcb711862105c60f4e7986b63f845fd4e659e92327472fc5290cc138de71c80950dee149c29480bf17f60bac66f4e219c1a02fc5fd8f7c9c1b14cc80145938b26066a705cf491f7632726ffc5270a5234561ae874c838f071c0e5c1cb19811b7e68a86de98bf19747bf8c5f1ff537f60df84b89be317546f5c2691aa209926e8c26904ca012c6a84db59e9a3a6249fc0ad017224fa6d5c1bb1d51367e16c893f1ff5317e05d860080cb3f340324a9b85fa317a20fc50f15350006000841e826b000409a4d9580023dd26c8c0011b29046e000811a85c700041714477800211da683c0011a0d086600082189b03000479a42ed80020bb26b6c0011d2d354e0008e369a2700047fc4b6180022d82684c0011ffd0a9600082a4956f000455b406580020192650c0011bd532360008c8c98e7000479c4831800220c2638c0011bf9317e0008d12988300047d64c0b80023d82173c00105cd2fee0008f728fa300043e84bf380023e2a0f3c00103cd2f5e0008e0c89ff000427f4bd580023cba5e6c0011e8d2e9e0008e94974b00047954b6580022d925d0c0011e491d36000874c85df000417743a980020ea2196c00106592e7e0008df08f3b00043ce42fb80020bea5c5c0011941076e00081da8d57000435542bd80020af25afc0011aa52d560008c709573000463940bf800202fa558c00118bd1b862f286e09553212c72e4aa18bd601a254dc00117a92a660008d90934b083471e493f800202ec732489f84de0b6c4234613909636f22dec5bd0c2521b62f58d408c3b0e74390861d0c3e37fc2b448098a5a39523d9cdd90f651f7617a87b587e6211c0fd87b185060b4c168865e89d7026c21b819b07ee13aa3c4c6371a211d7e2f5809b05591ca629186f68e03000479a835f1eea0b9c3c446eb9dc60e741fc87291dba2fea374c0011f791a3e291868e8daf0884178832704da1a8664983768d1f000432e90050cc20b6473246139bb22cda2ebc39d101116e628f865c8b6f000477b45a186b6386a2c9cf57033916461cf90228aa7000408e8f2c8a5f08b42f48f3089f71c9c76e8ff689eb048443686331f6106be01c801c825704ac0d7875e89df17c4767445d8b6e1172242c5e911b9117631f85f11a110fce04d8e0a87e304847d8863306450ee63208d08851717946d442878be2182a13bc5550b6215a20ebc1d716b22fcc62a424385a226420ebc4f509de2d520c1c45f08ca284a07fc5f308ba182a039c3631f7501968038f730cbd008e01185a304b2397a017c6530c25008e03280710486060c040802f048e09540398023078611f405f8277021203fc005808100ca075c14386571cf50a1e12888a3059e0aa402240ff88fa18b432a80fe84ef01c412183c3030602040328073048e02fc0178c9908fa05fa0c1c243048e095403980710b460964128806507860ee401780bf04ee32640c1852f1c2509de167807104a209642d182551b020ee412180231d9609dc14783f10b820a9c2e18937179a0a2c3cf828707e50fc6128802304b23b2c6c085a300e2095412183b904ee0a3c15383f1156a24e4145879f0c0a0fce2eb8c0a87e3094401182591d9636042d1807104aa090c1dc806504ee0a3c01783f1134a16fc153893f041e2f32147cab1156616fc55c4277854e019401780e3051e30945ba8bff0d4230d45e98c410f620df413b43f182163cac19143b9810a021c1dc413581061f72086c34b1211008e01181350492095401181350706012c12c825100ca12ac086830100ea029c697413580963f1c1c183c5095a02f40558075027a080c126402380960e0c12c825100ca008c09a83f1078a02c405e824d19563ffa1f8c13504aa012c12c825100ca04361c1824b0b463f1c23884d506020434101802f1e8e021404083b98e060a9c14786a10f6904d6011825500963f1c1c1825904a2019403a868b0146029c05580dd078a1684121889f0602129c09a4301849636b45eb8657188e0ec209ac383078a04d4125c3b3075e05d62f38c46826b0e0c017847d0966125409a8175032904d61c1802f078a3f1c125813516be2e945cf8fb91741092e1c1802f078a3f1c09a83771a662e9a011c04b049601d4032804b04823f1c1c182491cde0c5401182551b2a154c23e825909f60f140be83950772))) (q (ReplayFast.packedGroup 6 0x1d543958ed50d1e212c09b8e5d15521e82347c50f0d1e12ec6b4468f900e2f0c3fd87ed103a1a3a3f6c1371fe61fb472788048fdb1d5432286410fda1a3a402c81516651fee4038bc3026e0d2432587550ff6201434747fb9fe604dc72787fb1667357464b85231b3d212e1a481371456282430e8dbd10962842501c80f16c9248e5448923069a280a544c351069224420bac5c702e9282650e834914ad17162e485c4922f08846ea830f122d234e15788d30559245e3af83f311a70b9414143b599c601541da48c587360e6446245c58bca0bd42e2433f826e234c19f84c3099e155c7d588c48f430e6c1cc8a088497092c48b42658f4209920f5c53303d526964d28f169463089c02a832682270c3c08983a7174915be26484cf0add08c65d28230940b0d341a9896693f3197c4dcc53317f5043608689b391da0d344ad410d86a604324cdc34f12a513ae1ca84ea927b144c0cb45b79082260a27ac65d1b020ddc2fe82fd1cf108c65f980290b6d087e09084f51f6208c410f4937853e378249ac94b097e251a41fcd5d107e325a0e0c1c1037e19820a0c14112c12486320863f13d5246604b8b9a85df02fc6af8535096501967e68065014e079417749139f76079c32f490d9ee6248247dc46f1c69236e72388da83ef0bfc136826b03ee0b541b848f183860dca474c34d13f9186630c834d069623922a9c7db044e086c2a9447f82fe11e423f8e8291cf18cc1888d5a8fb70c84193811d1749154e2a98ba506450c6618c88f08b7716ec1a8834911f516ee4de834d11f915fe5c787db11ce23a2297c919069a27e2125c34d13ed04de125890d0c861a442bf85af0a5e243412585c30b7624f41a68136921b15fc38185af121a17841148bd5203218c4769490d8b82092c2dd857f121a24d41a68a30921b01cc2d78cef04420bd459947a58a26392209cc139137115fe12585c30b7615fc4d9834b026d15fe3d2824b0b763e4c479421f843e2ac225bc3f91b1d092e25b8bc304950a3e1148f16849712dc125828f0e0615fc6d88cbd07460c3c089428f8b860a3c79c485192a617de1a589cc896f0a3c2e185c1096e266c14785c30b8228d414785c30b8216bc2fb44b7851e170425b428f851e1e962f285af1a4917162e282ae8edb21443d28b5116911b867998b3f07b2309a2e2c68b04d90a3e2e2890d0b5e1e6a125c28f1786092c37085c30e1b1c341a4835112251c36492834d1409092e386828f0eda08a42d78ecb188e179c64d824b00320e140f48da719d6378c7158d771e911db6386828f04521c3414786430b5e3b2c38185af1e2e0c8419384e1023a01ac3b6813304aa1a820bac22902e9092e1258f7b00a235f23e8cfa1075d1c3637085c31e711b862e2828e8c3325041a988fa8bef1b5c1a589ac851f17042e1828f0986132454a8ef515210a3e2e185c10b5e0a3c2fb8f130dae266a2fbc5af0dc10a3e2e185c10c861c0c2fb828f126e186470389371c1a360451a8d95198a09cc17e8bfd06ee1f442704619946a0d245448a6e8bef1c0c2d78fcd0bee1c3429a8618951338340f54a3b872e2a2248fc2f116051eee3dd8cb2896f170c25b490d8b8232cc2e087bb86a23cba25bc937069a28d21dbc5c11ae90cfe26784c311a10c661a583531219082677389d482830d244b941378b7628ea06cc3a11f0d01ce039891f026e036423886390e0616bc2ad850d1e3a2ee209bc073026e247c06cc0d91d7e3e7a09bc91f0c721c0c2d7855b04923c742b08c191d96092c025826881b3247c3818fa501b211c40a083ab07462e8431288311ece124467c8c7281b3247c7d283190c721c0c0a081371aba325c2918e5f18260d8459182091ea60cfc30084531aee399406c821d1832328423d8337097103661048b230b5e3cb41db84b90c5e36bc7e1865701b10ede19d8dd0867f1c0c2d783b6841304f425b41378282247c7d2831900e604dc10482250f75082632184e1123e16bc19f8f5d1ebe01441044f5d9f16247a104c91f0b5e1eec15682af05ca082219fc3a11e5a11f47b34137923e3e9409b8225067d04de0398141123e3e9418c8f5d1e5a04dc167875f0f753d7648f85af1eba3e2e2f487ba9ebb04f431c857d1ebe36bc7ae8055009601441ad836102de09b46e682ad18f53cb62f38f8a80e7247c38185af00e60ede7e682ed076d05060a0891f0bd231ce7d2833f8b763e4a0a0c91f0b5e160c2bd86310aba1c0c60c8141067e0d6c1128b8e8bf70d842fd865e97732ee47658f2d18e52ee61d18bb89f4b247c3818bc30dd22e3a7d1c5230a9935ee2968d7a9f3f170c7cf457f845215fa7cfc5bb13653e5e1788cea91e723cc1a689629f270d4c1a5890e9e733ce47c8c8f7069a259a79cc3531f451eee2e185bb0f7626ca60cc22b043a3daa2bfc7030b5e15fc60c855d0abe044a639c6390e0616bc2bd86571e712ee62ad83ab18e52e265a08b8902aa2ee27c5c7030b5e160c1d083a89eff13547e049b98aba26e2651cca301e5397e1b18e5e94033c94790497592ea0d2c500492192420d345004f7599463c72797c34d13fd236e46d84bf11a1247e2e0891f069e0d244b08ff306a2243248fcf2f13fe0d2c4b98ff3123d3dce1a48351121d027600a809c9e5f0d6c7974f6388e212e20bfc47902fd3cbe6e28f2e9ec307641b944738c76) (q (ReplayFast.packedGroup 6 0x5d453881370c8a1d543958277072a0fc452b87b30f2e2932306c06907de01a467942898572072a11ac069124608d417a81370c8201a4177828902ea08841f983490912287451987b3142117e64258a3289130fc41ca8a33025a28e2144c23500d233da11ac069046a05d4680423580d20bbc5368a712022263a034c13700d21224144823502ea1ffc32086450eba1c940a0870d06a20d2443c8c9f121508d62bf8289026e1224034864106922f0c11286450eb61cbc1a78f31046a258a144c1370c821224322875b0ce21d5403485f902ea087c3ff81370c821c34297890d0ab217c43248c870c1a0fdc1448f83120a246c237900e8fff190c3fd47a18bd21ffc10f82290f411fee2f487ff0452087c31c8f050f4313846e0881d06420e0c47345f98afe04dc32084890c8a1d6c3978069044a2f0c3208b9d046a25d2244c0690b9e17843d08c610eaa1c14244822918ee17e41ca86311dc20c923d0c06905de1e84244821f0ff51e8603485e10b9e1224114821f0bf220544c2448980d215fc177c2251786263a034c0690f421eea157c30b12ad092e125834906a2241a0a0cd5d0a4620fc05d8d3280d305040ba82af0c86175431e8069090204dc1778c97107e344422b83ad08ed0bbe0a08175055e190c034848105b3138468542af828201a4240828b8c860a2c7e682210bca0bd4157880d0c7a246478280930326354c270891308f6185c16c82ee82831e84244834f028122f62708b06891301a43d08a0102ea29ac110863d091229bc17a828b04720fcc2848a6314923b2452e44898c92227c1fb8a491f061222435c6411b911e860348641026e19143aa872b1add01a645e852f00d222f409b886b0f420d2450d47a198c21d5439c86411c96292c1a487a090d708843208a550aae19143aa872b0e7239741ca886a917b01a409b86411daa19143aa872b07e20e5472e87ba916f17c47fb40698afe04dc03488ff0c8219143aa87390e5629542ab8e5d1c7a0e54106886b886e163e36a8a4480d301a409b858f1e49206e2328a828b1f1904322875d0e4a1d5439c872b1cba38f45258395069e0834776858f0b8a1b544c3898108ca222443589808b1f38f41068643131e175436a8c3b130e11944c041c78a6a3a12034c1370c8219143aa872b00d2071c45e86d5116d01a609b858f0c8219143aa872b169217ac31d81370c8a1d5439c83f30b8a0b6c5258a6f1bf211940348a62838f04dc32086450eaa1cac0e3820d1c7a27bc52441c7826e163c14286410c8a17140e3896b10330d2c4fb41c78eba1c943ad86710eaa1cac36a881b103229bc07f8e5b08c217bc2fa860f192e298c0e388408b1f190432287550e5627ac2c788bd116e32bc45f49eb8c8219143aa872b16a227ac44f8aa914d52d464c78b49841a38f479049eb955229ba2c7c6410c8a1d54395858f0c8219143ad872f0eaa1cac4f58a491c7a083411a898f149d27ae32086450eb61cbc3aa872b13d608344f7c4710c8219143ae87250eb61bbc3aa86d31a3225cc5d581011f6239041ca8a6308be3b040aa83f493d708d44c78caf14dd263e17a85e505512616318898491ff31843aa87390e561904347c98f069e1a3a277c9ef11fe13bc4f54b33869e3ab2525cd190aae392c504c20d072a10da501c093017d26167698bd4929b18f4782492d872a0fc2495c7390e56253471e8e5d0daa08341ca843712891b0e2f482250a263c6c3618eb50aba047c795421f8452087a44fcc4b113e1172154c2a9055e31747ca458f94d61b5452542358ab2312c2f8845d04de163c16d82a7046a3e521c7c449071d044e31981128c3b12fc30e48b98c5a2612012c02511710b0622082c083a7034c0e943a981b20ea210fca03101e087a494c2cb1a9120ee055883a81b3157406c48fd891a35b2335c2b50cd51c76271871c8cd3115c33447af81d21eba45cc0171a11068e06881a28a3706946b042c1834a146a003c2c1000d1afe1f586be83a706940e9428d851a3ca2424c7a71a2520ee0588c70903b2e9c3ed468f8aae397471e86d51b920e54106843712f9177e1a988fc89130fe452e44378ebe177c21b4477984a30b41e38c3a851b130c264892a82eb05d414684bb1d6e374c3198849098614ba146c175026e0a34491828f0e7e3c5c3dd85bb041a190468c428d9d6e05d6321868f091205d425d8e01110214bc1a8834d097e27f20bac4890d1e04dc49184770a5e05d475f8d63196a1eec10681011c7a3464398861f1c3905d634785bb0c821a3c2448137124611dc297864309c23ed43dd85c70ab608a40ba8d3d1dae2f6c763870d05023164602846508c20a3449444779f12216c09084770b763ec432083951c961eec1148a0289131a3c2448e03100b3c041a884c3099e22e2244c68f026e248c244820d0452319c3dd44898d1e380c29781371ac616ec32086450eaa1c1472787bb0b8e156c76b839510761222297c52f0ff70d4449647ed8b8e3b2a347c6430d1e3b5475c868f1fe608845e187ed0ff6298c5e189d5117a31bc3ae87250eb619c43208a6d1032206c14281370b8a29bc2a0c46501fe19d4305860f0a82069466347fb8fda3b5409b8b37026e1cac7278a090daa2aa452247ed8d1e08845e181370692192c3ae87250fda289c45681cd0a822f0c2e2846514691fb609b83490c96) (ReplayFast.packedGroup 6 0x30b2157c63107250aa622f8a8c851f3a841e38b3885170b34300427798762cfc1f28c1e84732cc476e8da28463351c13b422f8b62155467342138a462a620e4c831174218920d7c3f30ebe0b1c6e641819af61b4420181811ed504661a583ee82170b54034c2d70cbd0076085801d00d23adc2dd410b803a12241a4834f1281016e4a3894b0c3a251200ec01d124601a475b805b003a33da02dc1af003a04dc02d8a7500d232ac52b8a67097e190432287550eb619c40a3882110461d74392808f149a184c19f8a6c811f118c7fb88410e4e183c7cc82b9034a334a02dc01d0c8201a409b85e51956295c02d81c9051e293453684c30f65016e00e80691956295c2f288250c8204dc53384bf0c8a1d54395805b149a026c11c87d914da188c2378a5f02fe39ac17d83f3041a15aa02dc641003a04dc0348cab14ae299c25f86450eaa1c143d98a6d1c920e5c284805b14bd00760348231055e08bc00e80690216046400e813700d208bc7bf828b011e0aa4320834f0692256c4b3895f097e1712047c137011e19043238755069e1c44382864304260c944cb846f1d7638c402d810109d50c96320834f064a227c25f85f8864b17ac4d38c531339084e32189931d76084a145c01d047208c211ec08501020ab2118c22f046221ac3dd423180d232ac297822f803a04dc034864107ea3adc500411982320a2c11e4119886e01a411e8641026e191c3aa872b134a1eea085c7a7045e04640858849074208c2117c22d0bd60c9411786311d8508be11687a7064a354c318822e886f01a475b823c87eb191c3aa87390e560fd211ec23d0afd0cfe28a8cf8847b007428a8cf900d2007409b8641047a0cfa1fac5571c0a282471e423d8c82191c3aa8739047a28042ab8e051496120c3a7433f8c8e1d543958cab155229520e4c4d903910aa626c8ea8846b1794042808104690a3e31c8f04846b1ee4155401d803a06be034818389b2143c6c5401d830600740348cab024714bc25f833f0692048a0c1c0691d6e00740348cab0306190c7c04183803a01a46558ebc803b00740348183051e08d20c1c57f003b01a475b81af003a0d3c3208137030506be0d78069195617820d7c01d069e01a46558c610eaa1ce43958641026e06bc15486410f663c92154c5df130506be655868e803b01a421b828f0afe10dc3208069028e04dc65582a9045a045419286310c8a3c6c3aa875b0eba0e5437787250cc61c1437c8285026e007402d8a47035e296a00eca53148a398422f8ec107ea10840d2803300390aa632081370c8a1d4c21b8069055208f433186b108de189c2ac8bc312e91ac64fd896e8cc717a4306c6391d1d0aa665582a8886f01a43068437046918362bf843780d204dc30681470c8219143ae87250eaa1c1437c872b050a10dc6e48a63149206be22f8ec11cc20e5c21081a5035e217a306ccab00d108d609b82350f75078e16982430cbd07260f181c88b1f143c7244213931a084c2c745f9978617144d145e1844a17842e789191ebd060e1a48f3112be060c2c745df8c8237247a345c588ca163e3768df88ad3028c057830489df155c2b48e870c4d036606c8b550751117660c87ee886f163c52a433f91d22472157c28f0afd0a2e1478068846b190432287550e562692089c113064501a6145823500d20abc261889c855f0a2c11a8069113612ec7008df6846b08d4157880500d10abe145823500d20abc25d8e0106a20d3c43b42af846a0a2c43d806909760d4c7008886846b0abc31e8437046a10dc32081370c8e1d54395806909760abc700863d15420cfa21bc06909760abc70088ce874b222c25f888e85df132444742af85161ab2154ce6312d90a2e2678068847b0c1c15742398a2a3922109c465131908261e0814189c2356a096c98d0f662602034c069028204b44ec8643041205d44f982130ff62402109c63f13ea04dc32587550e5627b413b839507e2278c3d989df0f2e2402096c0690282276409682ef120104b6034814113b227b448082f500d2050409b820902ea088411c89f307e6279c31f89df0e4204b449689e2841301a44a88141851608241098175028108e631e8238842701a42dd828b042601a41048175026e190c11087a1047a0d244e389c1138a27244e6861d113e26fa11ec9db13ae18fc643823d04de1d7a145c0690b76084c1458208847b274c4e889d50e42273a109c069041205d409b821f07e20e541098ed50c961d543ad872b0ce2397427789d4842701a420d85ba841301a41048b330bbe250a104c213041218e411ac5e91e09084e09b80690b8a08d43258755050a190c1d284370ace08942f48bc30552138416d8c3d17a2098412b8b4117d600dc0f982130d62337411e845d133510de39c872b026e3b9c2ab8e5d1c7a0e541068437069e251c5d78944874b3a9409b80690b8a08d4325875d0e4a1d6c3388209044a17a45e186c305520e9416d85f908ba183c4f2845f13b917e645089e11e4627a2104c13700d21714104864b0eaa155c1a7892a846b0bbc11a8ee68b8b01a4244c943069626f211ac5570cc608342e2898e80d31cbc0348a890c8618343fd860d02ea12243978069046a050409b86410c8a1d541a485f889131cbc034860d02ea087c1a484888e5f01a4491823500d229d432086430c1a1cbc3fd8a6c8e5f))))) (q (q (q (ReplayFast.packedGroup 6 0x45608e802d024601ac0ba8dd50c6604540908fdd0266154a090c06b1aba064c66141158242048c08a41938b8a357208ec12300d63adc1a84115890e086a051c05111a500b608a806b0146145472684eb0aa600b46b1830d0c7a1934671838d07e100b608a806b0146145472684eb0aa60064015802d196231f40c084db1886317c29a84a7044e02a403a8521085a0a3a08ac0a3122e05d2051c06b01463fcc1108dd5090e3adc1268633061e04540f1806904c6064c15182e51d4e0d9470481bb1c55028e31e81751d9a19346588c7d0bda196426c80a3061a358c129825f057a0d02051c1751d9a18f465885ed0cb213643268c7d0146097c08e831f051e0e3c6b3411d82ea385c766863d196217b432c84d91d1e3acc7828c7d00d60c8c1888e0b023a3c2c2a9411d855e129c1df810f9b2e1972051c1751c2e3b3431e8cb10bda196426c8e8f1d6631f403583270642047408786330c620c3c10f8393014601d2126cff31baa120c126453388c2206a1c9cf6b00ea0e4c05384a71ff5087e034821f04c63fec299828b1bde197a104c209151909ce1398ab28bc3071c43e447f9a1a11fa133c06904cd158e23e8302849b17946778cff132101a6126901300d10ed66a18ce30ac9092e6358cc50cbd089e1b28ea6843701ac1a8417580d60d44091c06b02463fcc00e412382463afc2f0412380d605d42fc8ee30bc23e243118227043608342f0830d0bf201ac31e8f750c2232d408083b50246253429182130ac6009c0518d171cde075a091c12304951846311820d0bc20c342fc864300d6094c65d8cb50202184475c824a8c2325343088c968c47358c2f045f98bc23e2403581750bc20c346c486230bf217841868321041a189c3c38c690f05189e2f085f9061a0c8410d84bb00d618f42a98d91071a2e4429181228c471cfc2f04389871215922fcc06b02ea17841868321041a01cc03585f8830338940c045f9966e1cac38687bb0ed624322f0c06b0039177e53489c48b9b144c2968cb68b033d340cb435186a2249a139ca3704e624e21a8c34d06a2281a297ca7d0d1d120e2e48482855f18cc1574521993a164c7a8819889d72d4c74f448384423adc4c74405808a05b40ce43f184be0a3a0c9c2ad032636a2125c7bb0a5e248c34d824a87c33da462283e1189e0f3c62443e187b60f2462a43a187422a5c1cb839b15150e861cc839b14fd087e05c80a7043d0af6255828e822b18f408a868b01be0a960548112845b32c427042298172029c182421f860a3f42104c39d153905060bf840509fd04560248075008e0c9a089cdcd054d01ae03581151ac6044c65a411580d604540f08e1f1e2d04563f58553003201ac24185de8227096c350406b99da01ac6d385c500d633ac6d382cb1c723bf405f85210ded01ae03581150226087c1168db90bd23a2c3d38ab91e2e0c9c3ed8855070605046a0818f0c4d0456713806482271fac0358eb700d6154c11082f10dae00b4015847b1e3e0fc206cc5cd0c9901ae0898ecd0036044c40e802d1572087c03581e102660364114832481b3044c10f801b03c213840ec85e103ca0bac65e80bf12661154473406b86ee006c089881d003200ac55c806b01b2082408a8f1702de24dc67a4209843e04cc17582290bf101ae0898db10036044c40e855d0056087c08a84e105d60bf412e8cbd0742239c0358d0d0b0213fc7a58e42826700ac1044113803601942758323023a04846e981130c9a138409983e0822713ac191811d0242043c1908113003618f415283771a9a063c0c68d41057a0e4421885ec854b18f42ea82a50aa513ae0898b030c66044c00d855306ee0dc40ec81e50bc213ac035862289d718c43198d951d6211241c943f189d6098c0a0859d0ba9044e17f801b0c8a044c1f88323023a043c6e9863d0aa60974152864d1d720b621f8c01b0c8a044c1f8468f94762a5221bca91072e2a0a1f8c31f0622154c17582fd04ba089c326843703c205bc09d8cf5017e24dc73585151e75044e289812107e20c8c518811307620e1417582fd062224dc27f85928c8b006c3ed82fd0c8a0efc6ca466b87320e6c53d46458642006c78b832705fa18cc73f862786e634c4311c9b9097110de3198eb909c2050403583c10baa10da309c46f1c1d12c625884b88bf30c84134830f049912c60b084b080d728c403545e182ba3de40a2413382660eca206c4a71a1a1d121f6cc991ab600ac64743e3991600ac20643e187c610dc1f683e107ce2d2a26fc4df054a3daa1f1c4370bc20f8c1ed8b588bc32d3c1f48c4e8907238424145dfa01a01d22e2c1c3127d044e40781210225085e01d82931a3e1acc10b4437886e17141ee83df16b517165ab83e518b11366289851507590bee17d84d88b6316c446f8461118d101620280be8913122459745bb831a0a9a2d8c45f08ca232a2c3cbeb02a62e322b5c56b0b12162c617456b97ca161c5f844eb8ef60c9226ccc290ee22d02244cbe507a62fa2241cc93064d10de6288c4d07d62d32201c05507650fd64708d9c87af0eb41474133870604ca1d0c5e7074237020ebc76d03ad0c9680a837084ef09dc19283eb07ba2ce2192cb4507be309216ac6e105a90a3e391828f1cfa2cfa089c39f02250bee17d8b3f079e2cea17dc3d710710b5e0f9866b0d6d0b565a28c3b07a6) (q (ReplayFast.packedGroup 6 0x1454099842903963e0c7068e0b1bda158a099c35f0a2a02cc0cc80ef1ea604ca01bc35f0b2210ec7f0851506ce19645858ae50496095c130825d15e62bc45608ae900fa0aec01b874715b6078c0a38ccf034a07ac58441e39a6216020e5cedf1cf606f6706856282673274096c401086104ae7aa8125002e234a07fc64311020d4c068c3a5098e13344c6405b808614540f480d10136066437b81bd00b63202068c6f70a3e149c294859119be39e404a8c8080b707a428a809b033217ac27b8c888087010c02d80ff01a10486321899f1fe103fe1788b030976329c07f84c90256191c3aa84bb0242318a095c56f06a1048618485130e56085c320864709de1d4a07fc2f1160612ec65380eb8696078c0998a1881a301942b3805b008612ec1a980d10a2632ac2388dad0932126c36f40d18976329c32188811fce07ac581865d05b617bc1dc405b808612ec02d82f1160603440478935074a190419340d183d238e42a58cdf0a3a37fa02dc0430976329c02d808f880a133407f405b8976329c2a9834d0c45010e021806500b61ca41b386270a420d2c183864b0ea61b64320833306a6284c3fa85411421016e02180650c961d543ad86710ea61b6439483530eba1c9437c8367011e1904183833301a2016c1a580ea80b71c9c6008ff71082366402d40eb8eaa1cac36a8a2a81a31cac1a586d5147d023e1a985f706961fa43f389c50396272a02dc12b011d010e32587550e56016c06882f107de155c71e8e5d025a251432083950086083446e828501b6144c31d87530db21d544ac830b201e11b41bf849f05120dd41aa8121065e03ac1084289831a064c153412d8c961d5439586d507dd034621080650c961d4c3ae872500b632ac46e80d11f22036c36c875b0ce20d9c096864109be0c2c199862f11de21dc3938c011fee2104095c44d02560a22317c0650c9603443ad86710eba1c947c8834d09bf13ec4af412d91ca0d344a040d1900e016e032864b0eaa1d6c338862f0e52016c320812d09be0d9c3ae8725050a0344729897c81a31be46ec87271b3230047fb88410f961134068462f8842192c3aa8dd913651506325875d0e4a1d6c33885408c4f0d2c4df4405880a051c07f4405899e223a04ec405013a3272032c8c300c9188e4af84bf12b518466a18f8c864f267c26683268bf3130c78145f591920e5c468459185fa0bac7f180be87273d141c94141804e050223ac4750b2111ce2398b348be7044447e45df859a3a5a2e2c02d1a7116ae208871c8273156c09c4583833206740778f48877318641dc8f388abf2a8c5568ff7150d15765138a351fee283a26fc4df130d154e47788eb0c3a23b20e5c4630c961da43ad875d0ce21c940478ff70e4e21042fa85f3034a072a290c34b141914661a58a18864f2634193888e89bf269c30e8992886f132473043ab85723bfa1c8c66b086d0d867eb839085df020c04384fc8007000c5e183aa83df01140ca40038756121432182ef0a3200b452c83ab0bd21464001864303de3c6c2c18eb50c5e18c42ae823d11a6137c7b384e10212346c65d82590b5507be1d585e90a320bbc001802d0c72190c763823d11a6025c04983af07060e1c0f784e11b66071c1b082451e3107be1d7838707063e14396868b0d5a2d9c0f78b888a33143c67c83aa89bf17a478d855f1062025c46943ab85de13aa1d1c34912d50d8e13482c918f507261d583a303910bbe00182ef06b61de416682ff06c63eba243c513002a047c2c944838a2637d204ec09d1901112e22583ee880b07a42878dc686c7171c12487ed1e32374217cc4df1ed618cc1e084b885df3f9400142cf82d61012141c2cf023b3cfc19e411589763ae40f0817281ff32ac17740038c72000c28982828007000c016813706c60be407f866310a22f0c08e834b022a272223fc26f18950be600e8bc101fe11fc17c43638c72143c141ce9d01fd085e1a589c481ff000c0168618800718e400185e919b2007400185e916ee14641418ec71d69000e2438641005a04dc00e836709061e9479c86470eaa1d6c3ae86f90ce21c94001834b06a63d1448384c909f5000e01681370a421fb41ca85c70ace0fbc1c9842108ca085c07f84c90cea3fdc60083631d822f6400181a51db5120e243801d0c8200b409b86470eb61d7433887250db6154c79c834b06a63d1448484bf0905154e00e86db005a04dc321839308423e4475d84fa842f0e4c210846506c6300410b8bd88a4314841a583531e8a3e4c48888b7120d14861f78393084222dc47944eb805a15fa243c7290039112e1a9844a89073e3c27d8f4488ff1464141444b86962442210c8eb069a25621c9cbf711dd0d8e2308420823b252c4a98945129e0fbc08e894881a30ae406881a519810d4631f864113c90cc602583ae85bf1cdc6ac42b7856e0da416f4327898e1eca191c1ad08950c86671824c863f11240eb431186c63d0a187c8d907f22332157ca5114ee0fe4530424d992235c2110c6330cba3c346c38660843f3e0c296847e84371c7c3a184fa809f013c49b41e3899a3d0208ac9c3137e177c08a89ca823b156408e4193840e1ec20bac35d1ef904ce26388aa82472a1453f84c111990486320830b066104762f883f908c6176208ac3f90c9100b6016877b005a0454186863d00d63ba40918fdd0aa5) (ReplayFast.packedGroup 6 0x405c0768147005a010c415444b805a049221dc14b16fd10a62558b8c87e72f9c03f81a2870f061c5d842c187a62f92121c03d17d1022e2558bea8057022c5f4802b17d60fa459780df17be0f3c5f283e717de0f6c5f1823f17e20ae422180dd176214ec06b8b6300f203042578b8d00be05440d08d3e81172fa40158beb07b62f8c1e78be507ce2fbc11f865c80572fa40558af10056022c5f783eb07ba2cbc5f180df01ae03741c184a717be2d8c5d883c50956128c5f686090a7206945c6805f05820ae45f882431ae50b065f4844100f203043378695082210542718c7917cd090e15988b917b9022e0158be90156022c11f859b094e0e1c6e58bed01be035c06e8b6f17be2d8c5d882430cfe1c64160408b8cba129c015cbe9018212245f280df01ae0374031843f078e0f445ef8b6317622f8c5f78079011619fc340802b17e20ae4346851b07e500ae06f8bdf00c62fa421f80dd1762035c5b18079011619fc0d18be10056196c5f644058c0632121d4c65b17c100ae06f8bdf01ae2d8c5f480dd1762022c1d486890d6a10fc0608539034a11ac301802a87532fa40558411082a3a4c5f3408b8096090c208841517ce0e1404583af092a2dfa121c78b04be2efa015cbe9087e018c015824317cd022e1d4808b0aee2efa121c04b01ae2d8c03c80dd1762037c5ef825f177e090c33f8d1e84870e140608af103461bc45f082b317ba31b439a8425048616542e384731a9900ae02580d716c601e406e8bb101be2f7c5f4843f00c6030405580a915e2105412f8bbf00761e2c149867f0eb2068c1598be117ba180412185c71c52338c01543f383422fb41f0c4a917190ea61d88fdb08221e645bf4387965e2fa424483df18ea2f8a16fc65d1aae197a16acad90cb10b3e112800283df0fcc4d5884683d7052c16f417797420cf20b9c22511a5059e51e834b005a26d209cc3ad183d02de01980c302ee1b7404640b582d6010e24a8f528057122c1d940098896010c130817304b60bc4016802b0ca20f84004804509060eb40018210801300ac02182610ca20bfc175807102e600240b3825b016a1a442f3857d02720ea205ac04304c200ac61d826102e630b41e7825502e6096c05a402b80860bac17e807104c205cc0b382f1085207ac05b802b01760bf417584ff193900ae0b581e105e201c4130825b02e600240f580bb05fe0bf405b81ef016600ac21685e709b60266348847680570bc4214807104c2096c0b9800903d602ec17e80b703de00ac28a8dbb11ba02620f7c16b03c20b3c02286570caa144c2788f5f06e637b467e8029005603f46b840b784b607840f780b702d634aa05bc1e102e20f840848117004a02dc1c384b483d70bac0f0807104c205cc202816783c2020c01380ad01621fdc0b386ab075e05ac1f0417384aa098417582fd03c20bc422a8e1b0386196c228404383c2386c32d804308763f9c253817280870bf414782f10086385424181eb0026009c1d7404385fe0bac17e81e105aa2a4c70d828f0852145432c842d0332010c04184fe88a339d454d8ce101063f9c0f78c648897196c70d443b83c21154202442983c2021c228840591e22a6a0f7c15f1a42057c0f743f7823e2ac2047c643011e3aea16dc2f1044a0b6a1dfc5d31fe90ee68028e5f186602fa1d2c06300fe111437340998a2a10d445180990765028e02b80a287432cf45a184e516510dfe107802d12a90d6609b864686ab02a4053836486a3035c218417d9d1a05f2185c19d0616066a199c2cb0cbd0c0e18a830284cb3d3c132432f99f62b6a193c075039e3d5a18fc50710d90c2e0d8901e8613086415342db87e6000a137c26f1d5d0aa6154886f12d10b661c18c1885771d0c2ee42a986920d2c4bd42899d7213841d083ad03963132125c3151ec908ce1ac8f608443131474d4217862a03b46324211842223e41a6896884230d4c48a41e394f20d3c4dd41cb98b60aa4555405380a608ca0dec13d19761d044998f8502fa0efc73a4133849215846f58ba11eca086204bc097090d04b60428a808257012c1d94111814a007207fc4bf1856210c31140a5805a00de2e08036812b11c42f0405b8a623dda021c515016606640848f48806f010c28a80370c7631fc021805b03d238dc37b85030a52320202dc0370c76010c00d85151aaa190c2b3805b03c2079404a84710cbe198465485c5038e05d42ea85de812b016c0f281e103b200dc31d801b0ace0d745fd81c7089204b47b1405b808600dc31d85151aaa016c1ba865f1f760b347d785fd0b21016e01b80430a2a2374321856706ba0d7c02d81e3014a38342b78e790d56192c04a875501661ce40888e0b1f061dbc1fb85ef1df6112a052c47111ba0d7c02d835d0c7614546aa85cd0baa03fc0528f49022202ca07fc51503321aac216868b063d029628a842d1cd1016e28a81170906065c2168f5b014900de02180370bd6193c3da8e7f0a2a17ac04d8ddd033203bc48f812a806f010c28a803703c23bcc0f281d900b6178c17f8c8c80b7010c28a803703c23bcc0f281d91c42159c02d803703c203fc32181e105b104b60a280f7037900de1b9835f0086159c1bb82ff0b2200dc099812d085a383422486430baa11da096c6531fc20d7c28a80b30332042464e812d0a6213d41108ffc826700dc329835f0b22))) (q (ReplayFast.packedGroup 6 0x945bf810701ca2e3401e8be91ba203260b2841e813f03d45df802516fe041c0738ba3010603945c6803d17d2032401c8005005609840e78bdf02ca058c1498d1f17d62ec4343853b0b663ee4336809f034a2f841708bed16be041207acb2f004a2dfc01e8be9019200e4002806f0cf21a0413c80f517cd041e01e8be9022e2fac0838079879e01e45f24107822e2fac01e8be9019200945bf8039000a2f9c20a808d0d061a2434c86b5020e0fa459783cf07ce12f45f28bef190a098411f8bdf020b181c5f8403d97d200945bf8039000a2f8c1ef803d165e1a0c34c83db07ba2fac5f7814b04be041418d8bbe829700945bf80e509062e3209ac4af02e1045e5f480c9004a2dfc01c802b022e04d45f283c717c6348c0e780a1176205945f38b8d082a151c6bf808c826b03240128b7f0072001425384ab17da2e3404580e50d3e1a0434b803d011a041c5f184110902012c6a2411797d22cbc1ef8be30192122403c84a717ce2fb413c86831996022e0128b7f000a12ac04540f580f21222050c07917d20e145f2802516fe00ac1e7848917d6012c1618d23039e13541d78b63176205942088799171a1a0c665854680f30e140128dcb00f2129c20380a117d636b4597804b07662fa42e380e987ce2fba03ccbed022e0e1422780f518f2138c2798be9004a2dfc002844101d22e3419184670a72117c03c8bb103122d8a074c025095603a46d6833081eb372c2278385010e009420884250846109c5f48b630192110403c8b8d095603a407a8dad009611741d9407980f200945bf8005005603940d68cd1025e0ac434f81350d021e645d84117870a113c70940a1894e06cc5f5408b97762e32019c00500563ee41b482b716c607541428feb07e61aa2012c03316c60634012850f0aa2022c050848917d202845f2802b029603161e78bea814300cc5b1818d004a143c01580a1165e052c2a840a180662d8c0c68bb103162e8c0cf80250a6e00145f480d303a21abc1f583e917de2fac24a86cf035100ce01280c50066143c2a88e59094e1222019c0c501422f8c02a8025030e2e8c0198b8d01d32fa459783e902ed00ce07481a7000a34d45f48b2f0066030c33f8279011a2f9c20883e9070a37945f540c582be2fa401280a117c600ac0a58beb0112143c0e28199018a0f3c5f240c580aa045c0a640a18142030c0628b2f02bf324c5d840a1872a00940af8b8d01422cbc776815882bf057c342824282bf009429b80050d461abc6969009070e2e8a0acc0ed008e057c22540a187be2fa2012c0a1004a022e5f1808b17d102865f48beb004a0f6c5f1402580560284012814b82d6073a012cb2f17d2009416040a197d600945f283cf17d100960a5805507060ebc68285151ca2052c015802502121d4459780a10d9e2fbc1f58be8814300ac08487510296015468280a10ae209a2050caf101e500960a580551a0a0e0c40e83af067e05645d1807b082200147b58831024a05a45f582d9004a08fc5f882991926057c1308bb10ba205f45c68bdf051a2fb402f82b901422fa214ccbeb165e06ce1f48be882d305645d1800500562bc43ef816102d22cbc5c68bb10f5e06a40fe8d66835319f406580051a062efa0acc14b029b0154682808301de0e0c1d785e70a2a062c22e8fd882972fa40a5814d17d5045e08b8074829b00ac1ed83e917c62cbc2478497022e0c9a0a5cbe9092a2f8c045c02b07be1f7c5974005800a2fa2036ce8109c10016002806d0911001665f800480db00140a3868b000a01b45d8808b031a2dfa045cb2f029605640458b8c81f310ac3c04005828e2bc420c8be3000a2e3407c80ad01760534597858702962dfc02a849503520e0c20183c50946156c55b80f3008506a6244814d88322f8c0a3802b039d03e60028b8d00da2ec40a6841917c610a400280f9171a017c5b180c900da2ec40a3802b15e2073c597814b16fe38245f081b3203e061c0c78545174619645f680e9035106ce214806d176200145c68af10056051c20c8be301f2073c597814b16fe38245f081ab00be2d8c06481871bbe2e8c07481b317da06a622081a917ba0b1c14c827e8367032403c802b094e2f9421f81a917ba0b1c0008b6117e22f9c1628ce904f103e65c6814700562bc47b8802d01f206cc0e7804308762cba0d9c1470056161c0e78b2e829b2fac2c3814d165e324c5bf400580da2ec40d98147005600140a28d2f002a2dfc23684ab17d6056403a8b2e88db01b45d881b3028e00140a28015005601d4244441f87ce2faa002c41917c600145bf81470056073c597815902ef2fac2558488800b01b45d8842908322f8c5b181470056107c0e7846d02ee020c042808717462f745f38b2f006600145f8823f091111b61c18488883f10645f1842900da2ec40a38bef0e0605dc1c183d117c905de02a817705961ea4016841f08a303b4021442988322f8c0a3802b1df2073c597848904c60fa43678beb092a2dfc0a5842888332d8c0648147005610641e383df07ba2f945978bef04be01d41308bbf00322f7c149878b05361a1c5f8866d05723efa036c147005601b4597846d171a0524228446d80da2cbc0a3802b17d211b401581cf17c6120e2558473878e2f92236cbeb02ae11463a88b7e80db0714036815b202e2fac255806d038a056c5f5815516fe) (q (ReplayFast.packedGroup 6 0xe4a07ccecd012300b4513895f01f228bc082809111560d3c2d089fc812303e451784cf005a289c2e0809112be192c1a9875512161c146fd811681f30244016895f144e03e46588a2d1c2e22ac7a285eb020e083404d8816820f257c2df8637020e1cc43858117025f144463f411780720e6c11041079c7a28aa048c02d12be289c5068091145e0e643bd8a29040a32bc01c87310e16088470b88aa8123289c016810512be20043748090820b257c052809081f327f4073c02d069e257a048c34f13f900ae2818e3b005616e42298d76811f039c481408b869600b402ec05d1122085403cc07900ba224203cc08b00f2225a045c08f1132193404785d1113101e603c808b155e21da03cc89100f232c444c405d80f2017444c40798d5a0444045809080bb01e42da80f900ba22246578c7d0e5612ec10d8e4d111d01762da80f90b0a18dc082887700ba37ec44782391115041607c829107dd017602e8aa1111103e6658889681231dfc43b405d912611841f7805d0be2176466483f91122198c446408f9112170c047875b0ce2396c2f78090811f3a442fc8807011d024644484610b86000c31c860f01f2221c32e87790a2e220c32080910cea17a4782888e81f30b74112887681ef0c3c47140f582c21142074c4a90949039e1bf89f0818f11d47ac40c583da07740ba9005017d028619f82ce806f028401b8003044a3e42050c037067e3e4201bc9ad014200dc4c984c30c961d543958d6f07dd02862e089ac806f03147558037135a028416740c5806e26b416d8f38806f031c01b8073018a269c05089871956225c266864b0eba1c9421b85171ca9031e0508987018a269c4bc8cab112e13342e0864b0eba1c9479140c5973a28140f48dd711ed028631d8d111f21027e0a280f70ac5024643b808b869a221203cc77b112501762ab855911222f0c449403d80ae0ec201cc02d0a322632019c16b092a00b480085d109c100ae0ed851f1b0a16e2012c9f90cb9001605482cd07a900060158b2f17d200041f48bea800300ac5978be9019e00945bf8035000200142538bed199a022a015cbe900722fac0748001007a00cc5d8802b009601d40b18b8d004a2dfc072807917ce2fa421e807f000a08fc12f826117e22efc5ef82b901aa181c66883ff035a06ac5ee8bed17c211545cf403d97c62fa401c83db17d500e601980e7176100060198bb1007a2d8c0c8818900022f94244809f19ca320a000c05d004a2dfc5c680e500f22f9c5f28381088a018c0198bb100fe028434f86f30d020fec1fe800117da13945d1818916c600e404680c7012219945ef828503e209c413e8bdc80032e3402e80a10d3e1a0435380c501ea00045d140f580662ec40128b7f010606245eb8b6317be00e4063808c800300cc5d881b7005600045ee802516fe03940bc83a8818b2f9403c8be7070211145c6805d018a0ef4050869f0d2e12240128b7f01ca00142b58bef04be2efc01f8d64814301e45f38be5171a01740628381088a0ef4244802516fe03940318033176201fc002802b15e204c42a18d2d1f960ca45f68ba317c2020c5af856b17de097c5df803f01420ff437a866703e207d45ee84691bce0b4413d836f02260a746b540a18056020c5af807915e20282062c02516fe039403c8be707021114002802b15e21b8c37286f30d460ff42a18d2d1f962fb45d18be101062d7c050c82908d2064a02ecb8d17d2104403c8be717ca00cc5d8802b082a104c5b18be31c2a06245d1805d019e2cbc69180c480bb069c0128b7f01ca2f940198bb100f22f9c02e869f19961a9c1d2817b056213945f681b7171611645f882b9057e2f7c14b8bdc80bb069c0128b7f000a04ba019c03d16c603d45f1803317d214e428b81c50056028402f805d00c62e345978be50d160e0c0b28beb0a9e0f9c5f78261047e2f7c5f8860710b213747d485c90b9e02f405d885d037a044442740a180662fa429c80d300f22f9c22381a500fe001469f803d16c603d45f18051010200cc28b802500562bc41588105171a02840838bf1057203e45ef40a1807a2d8c5f48be509120f3c050868a820f0e0c69b823f08ae167c05f84ab095a2adc31a8d29027e0c040fe8316820b00cc5f4853901a606940028cd5004a151c5bf40f9807a2d8c07a8be300a22bc415f8bdd01f2384207ac03d16c600cc5f4853901a601e45f38447034a01fc0128b7f000a104c1ef8b2f0d160f6c1ee83c717d62fbc5f2816504c22e345ef805f01ca0eac5f8808b19a21a9415886b5080a19a2050c16517d500ce050803317d62fb40e281b3165e2fa45f58025079e1a2c09a8be480672fb403c8be700fe00945bf8005094e2f94031844517d200f424483c707a22d8c07a8be317de1a2c130825f02ca2f7c5df8b8d01ca00cc5f0845b17e20ae4008403381a601e45f3807f006611943a481a30d9103d60d083e0814300f45b1407997d202845f1807901ea129c23940f5820a2ec45f480d3000a2fb40d2853903a203d4354410597d202845f1807907be2cbc073c16d01cd03d60508be300f21a741e38be5094e022c5f640e7807a1a2c5b140c9805a043203ccbe917d60f6c03c8be2813f2fac015816300ea012c1e48be28093030c33d403d81ea00f40128b7f020e03945c68be904be2fbc01580c9009100f604f8bef01ea) (ReplayFast.packedGroup 6 0x1e443cb839f081d014620d80131956144c403800b08e201440e583e3005a2edc02c8c31055e07346e740519956002c23885eb01361e446ee8797092a0fb2009cdd7001632ac31d851319f2004c0f281d9004a17fc04f8701004f02f404a40138836144c403863b004e38b442688711d4621d467c8c7f1cda316c4348837073216aa005c051090a081400984710c76002c1268321071a106c2ea8098801701441118dfb08e2004c31d8de900a2002c2428205136e0ec4289849f0202085c171880f010e3a7a005c013010a1d94238863b001632ea042cda10eca115431d838d078901466558471010a029c02880e9093e195c1248ece81d303a405382491ba1014607480a7090a004c0428e4108e218ec46e86570bd637a424f83b100a209241858ec481d3029c0428485002611c431d8de901d2195c2f5849f0762014407b82f11b260d5c08940f7810a11c424f8013014e18ec6f4848507620144720819d033620b40d8901f022503a6053801308e218ec6f48085090a08f407482ad01ee3bdc7d840f7802618942cc84710c7637cc1d3824b065903a605380130c4a1664238863b0a1a004c08e40a79bf6029a063c63b076a1892053c085090a004c238863b0c4a0ed47d84085890a081400984710c7623742f28625010a029c10180c70baa1a442b28ce308ed029e05380c791ba17ac2428471002618ec6f48e6d010a30cc147804700ea1a2c1798112814f121446e82050bca047c6f840858c7611c400984850c4a0214051c38d0406002c2b2408588e2004c24288dd0bd6189432b863b071a39b424c84ab1ee101666bd80f71861004e31880a31972081465580590026021418a8313061a3254289811f1ed6031c07480a70152091403a826a814f02142898059023e0c4c18a830d192a3dac06380e90146302c0098991108e046c053809303320aac64e85e5081a04cc04c411b80b2047c051801300ea09da074c24f053e0b9417981990282048c0c28342818f016408f8313062a0c340428c951ed6004c238863b01d20b941798141018d03a6136868b054a01d2063c513010a004c063868b11ba0a8c13640c7862a382c0cc405981463a02009c0a308e23ec4655811f061a0c4c18a80a30026021431884710c7639cc64a84ab094e0be420d85d480271d9405183130026031c1f882e88027028c189863108e2175412485ad05a603a40098059093e195c722825d11a5016618986310baa09242d682d30eca028c0428315061a11c47398493192a06642f9817908a605fc74c83f1054d004e051831500260064111830904c2047c02c40e981461d94063c68b051d028e0518313062a031c0408f6b07061d9434581c9061a046c1868315018e020405183131ed60e0c3b2868b179a02140b985051b7e03a40afcb7b02bd05ce0518313062a031c0408f6b0706021423881791279046e81082fa818f046c23880a306260c540638f6b070612d419c817b0eca05cc31d817d05f601d4054811304be19442b086911a1630b41e78c3a82fb046c0518313062a031c7b583830eca0bcc03a82fa818f05cc18983150236031c5ca4173862617a40b9417b86260ba4112831305d217941868315023608d410c82f507060aac360825f05f5031e23885110bd638fc063411b810a1254248819c81470214189805500a2028c32b819c810b0c4c04280130372046c26a817b00ae01443d88bc7054e341c1b7901e82f70214238851310ad046e23885130935021618a8313010a3dac08d84d11c823bb4649838305f5046e189808502f6237432b811b105a05ec46e85e50626021432b811b03be11c431d817d062a0c4c318865d0cc218046a582f882fb0c4c042817b11ba195c08d8dfb03be0c547b5863108e206dc5c58f9b0a5a102c2c9817d0706129c24c417d8be60bea0bdc6e9010b02140bd885b16ee37ec0bd885b040a009c18684711c460ec424f8101010f389c043808105e204b420b820d106a20dc41786210f9105ee0138dfb1c823bb42858cf91cd905a612e816882f30c545bc8f11193905de4bf834b141505d66048c1706d22ed20b8cf831e9105ae3818081010a020c1a387a30f2905a63818087010a020c1a387c3186904361a5831d021a040c0984121814a236a022c045082e04847b64163893a39c410583f682c32b4c32c415f80ba04d61a58134829b16d449c414b859a0cca09fcbc71f3504d609a80911c9a04c209ac8b1026a22bc0a688a90262052c09f80d9116504fe0a688a90296156409f84650be217641fc82151149052e09888ad029622943758205114d05362c281310a1235ec2968eb11962043a0a5c1310f1221e4148835311663b8c02e413f826204fc76688ac827f04d42da88ae826b1dec098c8b5005a04c445687770d5a1ba40524131916a00b402e83530d5a0b6c43c405b8a0e016a097c0371375048e0dd8dec8243048409141178a0e0602082c34b012103e608389a912e204144d38393155e268407c80a4820f25c408289a7077e0e4a082c3ef0fa625c43748971072604144d0810713522f0c5bb847f1345041e0828ecd134104164b880a51352155c2b385bf020a260423083991f561cc437e81391302209c26984331af2265a082c5bf1c2e18dc1c9831f132e04bc01c8c210c2503e63e986e8812303e4517809101cf00b407389fd05b6)))) (q (q (ReplayFast.packedGroup 6 0x2fec5c58e4500163bca044c093014e020c0f08089026e00b470481e5038a029402d80b101d2192c3ae8725001603742ed81ef069603e42db80368113002c0904083814e024c052805b005a020c06380ab019a022404d80e9026e38342ed89210bde191c3aa875b0df219c406d834b0ab903a60f3886281b7036c07c40dd938e25845108a1b115a190433940db933200dc1f784b71305033602d858305e2195c1ae87b71c89020e04180811c460662063c2e706ed029e02d8e3903d2029c06386f70a4e0b9c68a8374818f0d7c27440a7818e024e016877f0f1e1ba202dc52d00b500260048b0280b7036c066805b026e3954330865d0bde14240538e570125029e229852a8127142405280a700562fec0f280931e0e04041a58091138e283c32083070c8e1d543ad86d30ce20c747fb820d0e9628d202dc50718fe0bbc315805b0cc219745fd82f703dd036e72a80a5005a029c3eb80cd0ede3c9c2298700819b029c72a80c7814a02de0168318814f20243b78f83042a18e4016836118d9028e0f98084813f14d46fe8fba81330e8c4ac408b81f213ec210402181160082022c6290c722352007c045001d025e02281a2802301140084095808a04a2045c0450cc90216022869280a7014c583407f88ca3c2203ec1e119e901ee016895c80ef081403d807d00ee00b4042898a80ef00b411c8e1700fe01dc63e84bb011615b203fc23900fd022e11c820f1c9a24ba03ec07b005a24c203dc07b005a288a03dc20500f6081403e80858696285a03fce4d11ad01f61cd82050ace39343c488f5027101ee016898b047201de72680f880db2894016897680cb00b43584059815202ac3a6405380822b4a028c08b02610116028802d00ca0112028c34f008b01b4022805100b202943f8864100a60d6202cc04500a601cc02c80511362021202cc059008a01440368865014a01dc374406d805a016403687e1008a0284387406d8db6014202cc04500a601642e1864680b3011402c805100f601fc03e861f0c82025404b8073005a1f3c3bc8e550bde145c03683ee812f00b43df4095808a19041a587e90696014402280730c3e016403d807f00fa1ff440587791caa17bc28b806d8eae13b202cc04500a20164052802d00da1f5406d860c80db01140288059014a01b402280a10e2d0216323863f0ee50166404805080a701643aa802d010a014a02cc755005a025402c802d0f260d4c3e040958bd200b4388807b00fe2374331809506961fe46c187fc812b01ec03f87cd1b061f3a042c7391b1a0212036c34b10050116022806c810f040c01c40858232202a036c02d0e361f14032c3490f81014e401834b0fa901463f9834b005a1f12022c04500a201ac20e8f0e808b0114032806d10220114032806d0696014a036c02d1c2e01b4042808718fa0d2c26987f8810f31f426987cc810b107404280870f8e14546a0408798fa12ec03f807b072e2cb2042c07f00f6360c38987071c660d2c3ba406d8f9e0d2c3fe4065808a21844228c7d097601ac2698e17020e00e43be810319590116022805080b30d2c1a6878c80a300b402887e280a700b43f1405186962042022c637005a10747474027805a20ca006c2ff06ce180c0a38cb1004e173c2e480451b3a003402883291dca3714029811509c22c9c6078b41066e0cec0008263019a2ff40fd828280a7371417f8513083625946db86111d2a031a028c1471962009c0228d9d001a17242e782ff1dca00a40288b2709c201b44b2841b1a86184419240519b8a17242e78050801b003403240298c76138475c8b06801b00a40068dc4805318ec7728115117900362e78059031e19642f28053005207fc0fe8625001901660c6818f05fe098c19a85c90b9e0d9c65280591dca04542708b7317a2303c3b18c3e80b3090402c84710c6a0e2424c4059892a123431a80a3051d01460df809e808b36740a3868b01ba073c02285151dd50116013825f028e1a2c3a580dd00ea005c1408019039e014465882590812324c345874b1fbe0bfc1b38ee500da058c0224051828e32c4013825f0d161d2c7ef825905fe0d9c05e80ab04fe073c3a88ee500da058c75c8f6c804f1e6c01381f71fea0bfc1ad816b0dd1009e7fa802719620bfc1b381470d1601641fa81470d163fd40138cb105fe0d9c6cd8051026e05343cf85b504e501466088b7517fe2254365868100a101660b3813718222dd45ff87a305662254487893b0d9a1b2c13a86bb0d0208ec000825100a3347c5e9402784020992012c10501f1004e649807501ae0662005c2050016004c00e8dfb1956087c012809700a100960058013003a121420d8dfb11ba0a841bb8111100e32ac66b81370c961d74392801d038a07940ec802510a63b0441740258222201c66b81370c961d6c338801d0c7600942f785ff0abe027c0138c410a2e33c455285330c15014602884851956106c00582f1025a0ddc0f281d9004a01d42ff85d504cd01462428dfb08e218ec64882071a863ec417885bb06ed004e00584710c7632ac009821f195206bc64881168027106c6558513100e002c238801300a2077c04281cb07c6016461880871ce23ec460f8187031a324c1be8bad16e2105c59f828f016e129c61c4087810e0574649849517262cfc0a98c36810f144c7788db51a463dba042c5eb0136) (q (ReplayFast.packedGroup 6 0x194c30b8037008200bc1ef803d047e3f5201ecb13095600f2020cadf003e08fc1ef8adc807b2c3c58883d3158500de01b8ac107be2c1201bc0050056194c30b861b024e007c11f8afe805f00bc0158ac7006e010456a40378caa12ec2a480050ca6185c30d86370c7618ac75c8fd3047e12c2017c3e9158100ae5608b0507a60f7c01586bf15fe18ec3678b00805700ac002826280572c140178005005618e431b8d3a805f00140178af504a62c2c09b81f90c1200f43bf8036807b18dc31c8ab50caa18ec329863d1f1a1cec57f8439041100de31e863703c500be0fc8069005700ac02c859d161500ae002802b157e0fac57b402b806e00ac3028609163e168c1ec8b16805700dc31c863b00560f641f58b17162234142d183ad0f56015c58f8411159e00bc57540378c7218ec563860900560f445618ac5075a1eac68285a308222aec02b8acb157a00be15c8bf480570f941ee8ac6800b18b4015804f067a00dc027802f0c520014560805304c216a2002c02b000a0dbc01b813d007a2b9431b8b0702b6014201ec00506de00ac01b84ab095220f201bc04f005618b41a0402b80e200f4038802f00560f0c02c402b800a1644017807100b6051c582802b006d016e0568071000a0bf4175807300b614dc0ee8b0b04ba2ba4560837315ca357c197407380e218dc31d80731d72138458d83eb159101ce002865503ba1492038c00505fa00bc314863704aa09842d48b0b00e21d44014868b1af901c631c863b00e23414003cb0507ba2bfa002c63d000a0bd42bf4005960a001c0a3802f000a098412b802b84ba1614560800115d2033c1e98d03160219dc2cd8cdd1cee2c32003c02f000a098412b802b0b0a195431b8b0500522b0400080cf07a60fa40398b01160e2bf42cd84ab161a2b6c2218006800b00ac01785690452001418280df006d001631480bd000901ce4948fa2805700bc0158073102601f40e181bf003e0f0404486550c7218ec3298b0b01162c140b083dd0105022e32a81011b550226015802f00e6204c03e81c3037e06d413080890c7a2b6c5608ae5029e1ab2044c6390c7604ec0b7801f160a0f0456083df0107100c57f407d9c1a3a62015c2e505e619840e3870300560974585407380e6050c05d80ad005e195431686370c7618ac1248cbb068a1e740e184b30a9a1382039c62d00e60b2c164833c80f310443cc4073805e1954314862d0c7618f403980e1049232ec77980bf078616a4130805880e718b401782491976195431b863b00e613842a684a918c901ce32a855100b718dc014402f8c7218dc01785d500b5019e3488b0a80b72c2c01786390c6e1a42017c63b00fa00bc00b805a805f01f403c806705da20ec017801e80cf01e403e807301be013c31b806716162c04000858b026e059a03ec26100e501e6039826105ea18e431e82ff00f20edc5854079809e01cc03c825b017618dc0b382f50caa18e431b8ae900022c2c2c5858916022c34582808f00a62b6c1958afd0cb61e745848ae50a9a14e42da8aa680a718ec0ac84ab00a501e63168f3c805f115c01740678956019a039c6550c7218ec3298ac1160a0f7c1e98aff16020eb46e587ab0869016e17a86390c6e18f43818e2f0f7a2bba02ccfd51581013e12a803d84ae00de5608b0b07d62c12015c653047a15a2007c1a1001d006e5e18b7704de059a00bc01d0142005c0888003005a280200bc0170142007200bc01d002e000c016801b10662e7407f802a8037007400b8003005a1f740128a0100e620cc30e801a805701cc4198a010b7a14f41ca8797003702641a78818802f005c0c1802d003a143c67c802b003634741d68f530136164a00dc01b0a1e007467c8643005a00dc0158e5f00b20ee42ea8523107e35a422481d716461a2c3ef8592806f143c70c8ef2803b000c275401b802e006c2fd8e5f103e163c015802d046a1d3200dc02d0f1e084a00bc003003900463268c7d00221dec2538cb1178e18dc00b801b05e2364c1ae865b0bb612845c5811304be00da00dc77b002232c400b801b007a07940e3403d815202f46ca40179e6a1de437480af0c01004632e86611caa38243bd8cb1021e115c01b801718fa00b40b68010802f197463e86610c9a3954704877b005a051c658810f016202ac7588457006e1a2c12f8d2300ea105c00b801500321ec41848bc5120e0d2c47540379d9a18dc016828f1a863e8401e8324802304d403c40038106028404182150006016c00880ab01760272008c011003600dc43f8bfa806f020c001858f0022006c32f8037018a0dca01bc28b19bd00465b4800280130394008400380120d7c1ad8fe1006e020c001822b00b60784581804f04b6022432b808b1062042403e816e81172c0c12e821d0456022c31c802d0fa215ea01bc08300060874115800906b63f84045820d0db600da045c639005a23742898ab10af215cc24f80f31e2900de09b802d014a192c3aa875b0eba19c43928093011600da049c6d30c86043418386188013020c001821d00b619841b985170012071476c8093014e237428985790ae636dc28980b707ee126205bc4a70be5029e09b802d014a376c07c834b01cd029607580d0812705a41b8408381060d7c7dd40898332399c0ce40838126029405b8d930106024c70481e503c20d740168089173e) (ReplayFast.packedGroup 6 0x372c5cb806116562d1c59e81a503a6034c3c2403d80160eb439483670b6202bc5a58bbd1a4e2e62017c005001600dc2e883ad00a21dec63e8233051e013c6e585ed007a01140174053800a31f402982bd16f5014e00585b1015e307a01ec5ed005e027407e803c806f001410a887f0ef60164005802d0a2a3bcc1b983770596014c0e3803680a71454016800b032e010476f403786e60ddc16581bb017e00dc04e80930132014a01bc0fb006d016670b800480a33bbc002800b18fa1ca4116404b863200142328c7d09760e6c6de871f057500765e787671819006e04380f8802f1dec002400d81420db2002c02d00ee00a4016800d015a006c1a5801d005a016432e85ef0016019c04180510a6e023c038806d000a01ec02585d7002d012e67c8ec9012d0016025866106ba0d7c32e85ef1c1a0b9c040800500b6005c7e28cf919b6391202dc39d00b5001672a802d0126025c002405b87f235e46d28efa80b300b400580670106014429b808f00da145c035846f003a23ec273871500f61bec5e180b11af101460168079005a02b40288f9701f101461a5801b815a012c7cb802d00d20194041805b003a0244231807300f6006c384891f00a203140058058818b040c2608e33045e025c67c801680e7020c005891f178601ca00dc6710e6601ec14385bf0036005a022c0a3008a0f7c1d040a181420f641e88b3e814302845a240bb81762ce41e98c1a81770f1c1ef8b3a801700b4102800a816f2e4c61b815302a22cfc6498bb6816b307c59f83cd184d02c61ce8016811f03e4047812e8103020450140a3814630c2057c8c50be902b60168076814f13640ce40a5972605245db40a3987213945d640a187a630ea002c65d00a617f4002409d89c63272001c4fd0005026e28080028133100400140978a12000a049c4790005006e766801a80fb393409f400d801a01f2005c00b00ed023e231806c811300b4044408b807e0f12041ccb10105022601583b2810b00fc3634083805a0032035c52d000500360068078809700b403c400d80d63bbc0068050802f005c025401b802e006a03ec017201501ee00b816680f3005c1544077802e0842039c017051101c600b87e480db005c4c44069802e25a2033c0171329019600b8a1480b7005c5214059802e287a00ec017003900160028408803b29040168118802f005c005801c80a713e4001404f894e0a3a025ca37069600b44d74045984630742728ba8805f00bc0014005800a0d82020c005194500fe002901c807b00141814037800a158a017c0051d1d00ae0028fa0805300146884025800a35aa011c0051e39007e00280f2801f00142cb4009800a1962003c68100f1000e001800700c9000e0078411000631f4269801f08be00242b38399027100260018c7d09a6003c00483971d9a2a3a004c009000631f4269800f0822008a00fc01f00d60092011cecd075a007c0078c1f08be118454f401f9c9a000a007c009001e0014001821500d6145403b8c7f0631003e0358176801332c40014007869e01ea001c007000600b44ae896e800f2fe4001c00300d900165828005079e0f6c580803d15fd0016003802b000a194c004800f0c2a097c583816504b22c3400084ab00461634580400f801200ac31c8637001e175412c825f0b0a008c0b28b06801f002400386390c6e2c1c25585a500cd0026583801f001e001c2d280050ca6185401586550c7218dc31d863d0d222c845718afb163a2c6415c8443078e2c5468e8d23016a2b9c16a81490011003e00f8007000a194c30b8007001d007e25380070056001431c86370ca6185c7e7801f0baa096412f8585000e00145748b0d15b62c245828af500020ae422681ad01aa028a011c02b000a1a2c5748af500020b5c566401f800e00ac32a86290c6e18ec00f80290782169c1e180231fbe13842a6824703b500a601e8007000a194c30b86550c7218dc31d86911b962c8457d8b1d162a10bc303852e801f00ac31b82590089001e01b802b0caa18e431b863b0ca600a40038b0b160a003c580823f0b3600bc57f8dcb160e129c217816d16120e4429c8ae4801f2c1431b8029028e00ac03183cf160e059456d800f078e2bfa007c02b0caa18e431d865300960eb41d98379070a10d406b87df04be0964691816115d20004572803f03e603940074007800e2c041e88b04800f001c01ec02b0c7218ec7e44037805618e431d8b05006e0f741e88aff1f922c0201bc00515ea2c1406a8037005618e431b8b0b0baa096412f85850b3600045748b01056a0b5c0f9843f079e0f1c5668085160e2bfc3458d2302ca2b940d08ada806f00ac00286550c3600dc01e8b010536129c00c8c830a9900f6002802b006e2bd458280d50c0614dc32a86390c76194c031843f078e2bfc1d68d2300960ecc208854d15ca0e1423584350dfe116c04b8afc806f2c14002861b160e00bc1e78b00805f08fc1ed8afe80570164017803700560014329861b0c2e08fc7e94037805e00ac00286530c36185c56383cf07b62b1411f8ac2805f2b0401780050c7218ec7ea803d00822be458983ad0f560e0c257841115a2100c4398ae115ae00dc5764041894e00ba01ecfd507be00bc2538b1a806f0a4c0f5402f95820014015861b0ca6185c01b8041005e00f458d84ab1fa900f6002802b0c36))) (q (ReplayFast.packedGroup 5 0x22ea00ec01112f1004e0088972801f0044539400d80222492003c01113fd000e0028e17000a31f400280370ba20014007800b001a307c0578037000e172c001828f04be004a001c5151b96129c001843080272f3c0078037005a0174345825904c22dc40008c0d069e1d9a006c0070016004c5c38d23167e00d40028d23167e003c00685d1075a104400e804916e100762168024801b348c59f800f001a129c1c1801d16e2370c0c880038312000a00ec0050022030c6ac82950cf20a14340808d08220eb46a780d906c609b2004ce4d0009001e0028013003a001c345864d0ba2029a003c005003a2edc0058013170e003c59f800916e2193400280cb006a174403783ad000e19e2004cbb7167e032c0098b87006a00740078009001a12ac39e8b92801300142e8800b075a13642168008803b002c5db8013170e307c00e8b3f016a12ac29f8b92803b0014007868b016619342e880ae802700143268005005a007460f8013001e17442e58dcb001602bc21880410099007e00287df0b9602ac1e2800b18ad004e0168c2700c6004c00e828f0d16324c028825f04c22dc412c8bb717262f3c606800103420ad416b83bb06d61d8200ec043003a4082009c02d187602841e58047183e010c80d80ef0a2a004a00ec571003d000e0518002801f0044002802d003a2edc010800f1ede02dc0c781470016393462b81df006e00240198575204100ce362828e804300140058e4d004230dc26284cb00710086008802d0016003c25580b500420eb4014857e8043001400784ab167e1744006401d805a003c59f815b02aa343c61b8b8701ea0af2007c0050c9a00140168147009600740528b87008e014c6a88c0d0d162dc43a880c10156002c7ce80f108fa038c62b84d71726017c12c825f0066003c0008bcf183e309c0f982d7056a00ec1bd83bb012a008200ec00500a600b40258bb7028e01445c3800b09ae006c34581cd16e2193412c825f04c200740004053805a012c5db8147186e05440ab8b93170e0146076800b1f39012e0028011028e01f2013c011004d00ae015812a80630f1c5c2402f873608c2008c005005a00bc0f480110f120e4c002802d005e00443c480511e72001401780110f12085432685af006200b4025404f8ba2001201ec45f1da100de32680048063002c064402f86ee0bc40028377005e0984326402f800a385c002802f00a200dc394887f0ef600b40058c7d0c9a17441d68053024a03bc6e38097051e013c6e58044805f001402880370e521dec1b98377001631f41b380190062016432685d104ae0eb4029802f1a6200f44338e89051e013c00083df0536) (q (ReplayFast.packedGroup 4 0x340004013805a006c02c8003020600f2008c02900a9003e15a800500821a2c0038329046e1ae43408d1f16da2dac1e38002801b001c1948b8116ba1af45be4007800a003400380410956002c0078011028a347414740118382001a007c007000a05947a6802d00a21a2c01d80430329001e003800d809e00da003c00b000a01040048083002e001c0088bc70091001e0028007000600340168037002e003c130802b0026300c00c801500961f7a00ac0370d1609840018019009601d400e8015017202740ca401d9e6e00ca00cc175078e00e2009c083003200fc23d8075013e02a4024400f8006005c016800f009a021405d805302bd003e01680bd0296042c04582630176015c044400d802e00b4049806b0cba021425c4007802e00240418007001e000a003c00500820084016800b001a004c1a58006801b00b400680f900b60072006c0270aaa00dc2d780050976040c1a9802f19ce0034014803480430084012805b88ca000a02cc02d00fe000a01ccc15180e0da45d9400f801e119401c40478052011a02ac02d008d014e02a808880230044416404d80220b7a025c01106a901260088226808f00442bf404380221eb2002cc7d0009010626d80048077135c00240398022299201ac011149d00ce0088364804b004446040218022) (ReplayFast.packedGroup 3 0x37009e00040058011075900060028041001600041478001000a001c1c784a3094e005c0118661071605c4022809a800300340028009006e020c0038fdf0006000422482590956005c1a1838b06220d4400985b0800300dc12f82610d16003c12c8000801f000c00783c70029003e5e4800f180d0056003832918122f2c35e8b6c801b00dc003802d002a000c00680191f3a0964125401980622e0a006c005006e097c130868b005a007c0064015802a2c945c183df0005005601b802d18ae005c0278014802f00dc0028c030b36129c32e4015805a011c1eb400d84b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22886 : (runProg 6 (evenMask 217) (s22886,get4 s22886 0) p22886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h84 h92 h93 h100 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22886 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4396 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z5516 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R (R Z7651 u28 28) u92 92),Z1899,Z1899⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4782,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5725,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2136,Z3373⟩,⟨⟨Z440,(R Z5218 u117 117),Z440,Z440⟩,⟨(R u84 Z1227 84),(R (R Z6542 u28 28) u92 92),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2347 u125 125),Z3696⟩,⟨⟨(R u78 Z632 78),Z5366,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1672 1),(R (R Z7118 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2611,Z4026⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4453 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R Z5560 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7744 u28 28) u92 92),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z317 7),Z4810,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1115,Z5830,Z1115,Z1115⟩,(R u107 Z2216 107),Z3425⟩,⟨⟨(R u78 Z485 78),Z5242,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6710,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u107 Z2432 107),Z3760⟩,⟨⟨(R u7 Z710 7),Z5397,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R (R Z7310 u28 28) u92 92),Z1744,Z1744⟩,Z2655,Z4223⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R (R Z5582 u93 93) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),(R (R Z7768 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z334,Z4835,Z334,Z334⟩,⟨(R u7 Z1146 7),(R (R Z5990 u28 28) u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2255,Z3506⟩,⟨⟨(R u107 Z535 107),(R Z5313 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z6844 u28 28) u92 92),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R (R Z2480 u46 46) u64 64),Z3823⟩,⟨⟨(R u71 Z749 71),(R Z5421 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1805 107),(R (R Z7502 u28 28) u92 92),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u36 Z2680 36),(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4667,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),Z5630,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u36 Z2042 36),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4887,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),Z6218,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2294 u100 100),Z3620⟩,⟨⟨Z576,(R Z5334 u93 93),Z576,Z576⟩,⟨(R u127 Z1597 127),Z6957,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u121 Z2547 121),Z3866⟩,⟨⟨(R u78 Z796 78),Z5461,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u36 Z1832 36),(R (R Z7588 u28 28) u92 92),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u126 Z2809 126),Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4404 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5532 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),(R (R Z7690 u28 28) u92 92),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2897⟩,⟨⟨Z247,Z4788,Z247,Z247⟩,⟨(R u30 Z1078 30),Z5740,(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R (R Z2162 u46 46) u58 58),Z3380⟩,⟨⟨(R u78 Z467 78),(R Z5225 u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1242 57),(R (R Z6558 u28 28) u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 (R u78 Z2384 78) 126),Z3712⟩,⟨⟨(R u78 Z680 78),Z5371,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1695 65),(R (R Z7133 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2620,Z4038⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z5567 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1960,(R (R Z7750 u28 28) u92 92),Z1960,Z1960⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z321 71),(R Z4818 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),Z5845,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u107 Z2222 107),Z3469⟩,⟨⟨Z496,Z5261,Z496,Z496⟩,⟨Z1341,(R (R Z6769 u28 28) u92 92),Z1341,Z1341⟩,(R u127 Z2437 127),Z3775⟩,⟨⟨(R u7 Z719 7),Z5401,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R (R Z7354 u28 28) u92 92),Z1757,Z1757⟩,(R Z2663 u123 123),Z4231⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4631,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z5602,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),Z7801,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4853,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z6014,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u36 Z2259 36),Z3545⟩,⟨⟨Z547,Z5319,Z547,Z547⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6856,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R Z2501 u104 104) u128 128),Z3830⟩,⟨⟨Z768,(R Z5426 u93 93),Z768,Z768⟩,⟨(R u36 Z1820 36),(R (R Z7523 u28 28) u92 92),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u84 Z2699 84),Z4272⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4688,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5636,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u36 Z2049 36),Z3322⟩,⟨⟨(R u1 Z398 1),Z5195,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R (R Z6362 u28 28) u92 92),Z1212,Z1212⟩,(R (R Z2319 u46 46) u61 61),Z3652⟩,⟨⟨Z585,(R Z5338 u93 93),Z585,Z585⟩,⟨Z1614,Z6990,Z1614,Z1614⟩,(R (R Z2581 u54 54) u58 58),Z3895⟩,⟨⟨(R u78 Z800 78),Z5491,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u36 Z1836 36),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u126 Z2816 126),(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4415 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R (R Z5538 u93 93) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,(R (R Z7695 u28 28) u92 92),Z1924,Z1924⟩,Z2905⟩,⟨⟨(R Z272 u14 14),Z4793,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u30 Z1087 30),Z5768,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2173,Z3386⟩,⟨⟨(R u78 Z473 78),(R (R Z5231 u93 93) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1271 121),(R Z6610 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2391 126),Z3735⟩,⟨⟨(R u78 Z693 78),(R Z5378 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1704 65),(R (R Z7250 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2636,Z4196⟩⟩,⟨⟨⟨Z35,Z4535,Z35,Z35⟩,⟨Z910,(R Z5572 u93 93),Z910,Z910⟩,⟨(R Z1972 u104 104),(R (R (R Z7754 u28 28) u92 92) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z4822 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z5857 u117 117),Z1129,Z1129⟩,(R (R u107 Z2236 107) u123 123),Z3488⟩,⟨⟨(R Z517 u43 43),Z5289,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1364 u28 28),Z6818,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u127 Z2441 127),Z3782⟩,⟨⟨(R u71 Z733 71),(R Z5408 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u100 100),(R (R Z7413 u28 28) u92 92),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2667,(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4650,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),Z5606,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2018 71),Z7813,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z6086,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2269 107),Z3550⟩,⟨⟨Z553,(R Z5323 u117 117),Z553,Z553⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6864 u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2506 u104 104) u128 128),Z3854⟩,⟨⟨(R Z780 u14 14),Z5433,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u36 Z1824 36),(R (R Z7527 u28 28) u92 92),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u84 Z2707 84),Z4287⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4716 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1030,(R Z5643 u117 117),Z1030,Z1030⟩,(R u121 (R u107 Z2112 107) 121),Z3335⟩,⟨⟨(R u65 Z421 65),Z5202,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R (R Z6410 u28 28) u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2325,Z3661⟩,⟨⟨(R Z595 u92 92),Z5345,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z6996 u28 28) u92 92) u104 104),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2589,Z3947⟩,⟨⟨Z811,Z5497,Z811,Z811⟩,⟨(R u36 Z1840 36),(R (R Z7596 u28 28) u92 92),(R u36 Z1840 36),(R u36 Z1840 36)⟩,Z2826,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z5544 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1937,(R (R Z7739 u28 28) u92 92),Z1937,Z1937⟩,(R (R Z2929 u104 104) u128 128)⟩,⟨⟨(R u78 Z291 78),Z4797,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1106,Z5781,Z1106,Z1106⟩,Z2183,Z3415⟩,⟨⟨Z480,Z5237,Z480,Z480⟩,⟨Z1288,Z6646,Z1288,Z1288⟩,(R Z2423 u43 43),Z3750⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5391,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u36 Z1724 36),(R Z7267 u104 104),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2643,Z4211⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4562,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z5577 u93 93) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1976 u104 104),(R (R (R Z7760 u28 28) u92 92) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z330 71),Z4828,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5869 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R u107 Z2241 107) u123 123),Z3500⟩,⟨⟨(R u107 Z523 107),Z5301,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1381,(R (R Z6840 u28 28) u92 92),Z1381,Z1381⟩,Z2463,Z3803⟩,⟨⟨(R u71 Z742 71),(R Z5413 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z7449 u28 28) u92 92),Z1765,Z1765⟩,(R u36 Z2672 36),Z4244⟩⟩,⟨⟨⟨Z87,Z4661,Z87,Z87⟩,⟨(R u84 Z1006 84),Z5615,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2023 71),(R Z7844 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4881,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z6162,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2275 107),Z3572⟩,⟨⟨Z561,(R Z5329 u93 93),Z561,Z561⟩,⟨Z1585,(R Z6876 u104 104),Z1585,Z1585⟩,(R u57 Z2518 57),Z3861⟩,⟨⟨(R u78 Z787 78),(R Z5439 u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u36 Z1828 36),(R Z7559 u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R Z2740 u54 54) u61 61),Z4295⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4770 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,Z5650,Z1049,Z1049⟩,(R u121 (R u107 Z2121 107) 121),Z3352⟩,⟨⟨(R u65 Z428 65),Z5206,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,Z6518,Z1223,Z1223⟩,(R Z2342 u125 125),Z3672⟩,⟨⟨(R Z620 u14 14),Z5349,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1659,(R (R Z7043 u28 28) u92 92),Z1659,Z1659⟩,Z2605,Z4006⟩,⟨⟨(R u65 Z840 65),(R Z5511 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R (R Z7645 u28 28) u92 92),Z1879,Z1879⟩,(R u127 Z2859 127),(R Z4383 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4399 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R (R Z5517 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z7669,Z1902,Z1902⟩,Z2878⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4784,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5732,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2138,Z3375⟩,⟨⟨Z456,Z5220,Z456,Z456⟩,⟨Z1228,(R (R Z6546 u28 28) u92 92),Z1228,Z1228⟩,(R u126 Z2377 126),Z3707⟩,⟨⟨Z638,Z5367,Z638,Z638⟩,⟨(R u65 Z1689 65),(R (R Z7129 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2612,Z4028⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4455 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z5563 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1955,(R (R Z7745 u28 28) u92 92),Z1955,Z1955⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z318 71),(R Z4813 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z5838,Z1118,Z1118⟩,(R u107 Z2217 107),Z3427⟩,⟨⟨Z486,(R Z5243 u117 117),Z486,Z486⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z6721 u28 28) u92 92),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u127 (R u107 Z2433 107) 127),Z3761⟩,⟨⟨(R u7 Z713 7),Z5398,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R (R Z7322 u28 28) u92 92),Z1746,Z1746⟩,Z2658,Z4224⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4578,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z5584 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),Z7778,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071⟩,⟨⟨(R u7 Z335 7),Z4836,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5998,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u36 Z2256 36),Z3517⟩,⟨⟨(R u107 Z538 107),Z5314,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z6845 u28 28) u92 92),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2481,Z3827⟩,⟨⟨(R u71 Z751 71),(R Z5423 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1808 107),Z7510,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u36 Z2683 36),(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4675,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5632,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z2044,Z3317⟩,⟨⟨Z387,(R Z4899 u117 117),Z387,Z387⟩,⟨(R Z1207 u20 20),Z6226,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2295,Z3644⟩,⟨⟨Z577,(R Z5335 u93 93),Z577,Z577⟩,⟨(R u127 Z1598 127),(R (R Z6961 u28 28) u92 92),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2548 121),Z3868⟩,⟨⟨(R u78 Z797 78),(R Z5469 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u36 Z1833 36),(R (R Z7589 u28 28) u92 92),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u126 Z2812 126),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4407 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z5534 u93 93),Z859,Z859⟩,⟨(R Z1921 u117 117),(R (R Z7691 u28 28) u92 92),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R Z268 u14 14),Z4789,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1079,Z5741,Z1079,Z1079⟩,Z2164,Z3382⟩,⟨⟨Z469,(R Z5228 u93 93),Z469,Z469⟩,⟨(R u57 Z1248 57),(R (R Z6562 u28 28) u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2386 126),Z3713⟩,⟨⟨(R u78 Z683 78),Z5374,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),(R (R Z7192 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z4042⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R Z5568 u93 93) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1968,(R (R Z7751 u28 28) u92 92),Z1968,Z1968⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z322 71),(R Z4819 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),Z5850,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u107 Z2224 107),Z3470⟩,⟨⟨Z499,Z5270,Z499,Z499⟩,⟨Z1358,(R (R Z6783 u28 28) u92 92),Z1358,Z1358⟩,(R u107 Z2438 107),Z3776⟩,⟨⟨(R u7 Z722 7),(R Z5404 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R (R Z7355 u28 28) u92 92),Z1758,Z1758⟩,(R Z2664 u123 123),Z4232⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4640,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,Z5603,Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z7803 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4856,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z6026,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u36 Z2260 36),Z3546⟩,⟨⟨Z548,Z5320,Z548,Z548⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z6858 u104 104),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R Z2503 u128 128),Z3831⟩,⟨⟨Z776,(R (R Z5427 u93 93) u117 117),Z776,Z776⟩,⟨(R u36 Z1821 36),(R (R Z7524 u28 28) u92 92),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u84 Z2701 84),Z4273⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5638,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z2054,Z3323⟩,⟨⟨(R u1 Z402 1),Z5197,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1213 84),(R Z6382 u104 104),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2320 u46 46) u61 61),Z3653⟩,⟨⟨Z587,Z5341,Z587,Z587⟩,⟨(R u30 Z1620 30),(R (R Z6993 u28 28) u92 92),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R (R Z2582 u54 54) u58 58),Z3911⟩,⟨⟨Z801,Z5494,Z801,Z801⟩,⟨(R u36 Z1837 36),(R (R Z7593 u28 28) u92 92),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u126 Z2818 126),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4416 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R Z5539 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,(R (R Z7696 u28 28) u92 92),Z1925,Z1925⟩,(R (R Z2925 u104 104) u128 128)⟩,⟨⟨(R u78 Z287 78),Z4794,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1088,Z5772,Z1088,Z1088⟩,Z2175,Z3388⟩,⟨⟨Z476,(R Z5232 u93 93),Z476,Z476⟩,⟨(R u121 Z1276 121),Z6614,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 (R u78 Z2393 78) 126),Z3737⟩,⟨⟨(R u78 Z696 78),Z5379,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,(R (R (R Z7252 u28 28) u92 92) u104 104),Z1706,Z1706⟩,Z2637,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4543,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R (R Z5573 u93 93) u117 117),Z915,Z915⟩,⟨(R Z1973 u104 104),(R (R Z7755 u28 28) u92 92),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z327 71),(R Z4823 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5858 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R u107 Z2238 107) u123 123),Z3489⟩,⟨⟨(R Z518 u43 43),Z5296,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1365 u28 28),(R (R Z6819 u28 28) u92 92),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u127 (R u107 Z2444 107) 127),Z3784⟩,⟨⟨(R u71 Z736 71),Z5409,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),(R (R Z7445 u28 28) u92 92),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2668,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1000 84),Z5610,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2019 71),(R Z7823 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z343 7),(R Z4864 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z6130 u28 28) u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2271 107),Z3564⟩,⟨⟨Z555,Z5324,Z555,Z555⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6865,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2507,Z3858⟩,⟨⟨(R Z782 u14 14),Z5436,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u36 Z1825 36),(R (R Z7529 u28 28) u92 92),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u84 Z2710 84),Z4288⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4722,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1032,Z5644,Z1032,Z1032⟩,(R u121 Z2115 121),Z3337⟩,⟨⟨(R u65 Z422 65),Z5203,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R (R Z6454 u28 28) u92 92),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2330,Z3663⟩,⟨⟨(R Z597 u92 92),Z5346,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z6997 u28 28) u92 92),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2593,Z3955⟩,⟨⟨(R u1 Z814 1),(R Z5499 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1842 36),Z7614,(R u36 Z1842 36),(R u36 Z1842 36)⟩,Z2828,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4447,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),(R Z5545 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7741 u28 28) u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2930 u104 104) u128 128)⟩,⟨⟨(R u78 Z293 78),Z4800,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1108,(R Z5784 u117 117),Z1108,Z1108⟩,Z2185,Z3418⟩,⟨⟨Z481,Z5239,Z481,Z481⟩,⟨(R u30 Z1305 30),(R Z6674 u104 104),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2426 u43 43) u63 63),Z3756⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5393 u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u36 Z1726 36),(R Z7273 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2645,Z4212⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5578 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R (R (R Z7761 u28 28) u92 92) u104 104),Z1977,Z1977⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z331 71),Z4831,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5954,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2242,Z3501⟩,⟨⟨(R u107 Z526 107),(R Z5303 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1384,(R (R Z6841 u28 28) u92 92),Z1384,Z1384⟩,Z2472,Z3805⟩,⟨⟨(R u71 Z745 71),Z5415,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1771 36),(R (R Z7450 u28 28) u92 92),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u36 Z2674 36),Z4247⟩⟩,⟨⟨⟨Z88,Z4662,Z88,Z88⟩,⟨(R u84 Z1008 84),Z5625,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u36 Z2035 36),(R u127 Z3257 127)⟩,⟨⟨(R u71 Z363 71),Z4883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R Z6194 u28 28) u92 92),Z1182,Z1182⟩,(R u107 Z2278 107),Z3579⟩,⟨⟨Z564,(R Z5330 u93 93),Z564,Z564⟩,⟨(R u127 Z1586 127),Z6879,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2535 121),Z3862⟩,⟨⟨(R u78 Z788 78),Z5440,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u36 Z1829 36),Z7562,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R Z2741 u54 54) u61 61),(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4771,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u93 93),Z5710,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u121 (R u107 Z2123 107) 121),Z3353⟩,⟨⟨(R u65 Z430 65),(R Z5208 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z6526,Z1224,Z1224⟩,(R Z2344 u125 125),Z3675⟩,⟨⟨(R Z621 u14 14),Z5350,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1663 1),(R (R Z7072 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2607,Z4022⟩,⟨⟨(R u65 Z843 65),(R Z5513 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R (R (R Z7647 u28 28) u92 92) u104 104),Z1893,Z1893⟩,(R u127 Z2860 127),(R Z4384 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4400 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R Z5518 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,Z7683,Z1908,Z1908⟩,Z2885⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4785 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5736,Z1076,Z1076⟩,(R (R Z2157 u46 46) u58 58),Z3376⟩,⟨⟨(R Z461 u14 14),(R Z5222 u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1232,(R (R (R Z6550 u28 28) u92 92) u104 104),Z1232,Z1232⟩,(R u126 Z2380 126),Z3708⟩,⟨⟨(R Z651 u93 93),(R Z5369 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),(R (R Z7130 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,Z4030⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4456 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R Z5564 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1956,(R (R Z7746 u28 28) u92 92),Z1956,Z1956⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z319 71),(R Z4815 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,Z5840,Z1121,Z1121⟩,(R u107 Z2219 107),Z3430⟩,⟨⟨Z490,Z5244,Z490,Z490⟩,⟨(R Z1339 u94 94),(R (R Z6738 u28 28) u92 92),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u107 Z2434 107),Z3762⟩,⟨⟨(R u7 Z714 7),(R Z5399 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R (R Z7343 u28 28) u92 92),Z1755,Z1755⟩,(R Z2660 u123 123),Z4227⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4623,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z5598,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),(R Z7798 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4849,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z6002,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u36 Z2257 36),Z3519⟩,⟨⟨Z540,Z5316,Z540,Z540⟩,⟨(R Z1393 u123 123),(R (R Z6846 u28 28) u92 92),(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2487,Z3828⟩,⟨⟨Z758,(R Z5424 u93 93),Z758,Z758⟩,⟨(R Z1814 u100 100),(R (R Z7512 u28 28) u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2693,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4683,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5633,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u36 Z2047 36),Z3319⟩,⟨⟨(R u1 Z389 1),Z5193,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R (R Z6310 u28 28) u92 92),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2310,Z3647⟩,⟨⟨Z581,(R (R Z5336 u93 93) u117 117),Z581,Z581⟩,⟨(R Z1600 u93 93),(R (R Z6972 u28 28) u92 92),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2556 u117 117),Z3875⟩,⟨⟨(R u78 Z798 78),Z5489,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u36 Z1834 36),(R (R Z7590 u28 28) u92 92),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u126 Z2813 126),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4408 u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z5535 u93 93),Z864,Z864⟩,⟨(R Z1922 u117 117),(R (R (R Z7692 u28 28) u92 92) u104 104),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R Z269 u14 14),Z4791,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 Z1081 30),Z5750,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2166,Z3384⟩,⟨⟨Z470,(R Z5229 u93 93),Z470,Z470⟩,⟨(R u121 Z1265 121),(R (R Z6566 u28 28) u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2388 126),Z3715⟩,⟨⟨(R u78 Z689 78),Z5375,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),(R (R Z7217 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632,Z4191⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R Z5569 u93 93),Z908,Z908⟩,⟨Z1969,(R (R Z7752 u28 28) u92 92),Z1969,Z1969⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z324 71),(R Z4820 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),Z5854,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u107 Z2230 107),Z3471⟩,⟨⟨Z514,Z5275,Z514,Z514⟩,⟨Z1361,(R (R Z6796 u28 28) u92 92),Z1361,Z1361⟩,(R u127 (R u107 Z2439 107) 127),Z3778⟩,⟨⟨(R u7 Z723 7),Z5405,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),(R (R (R Z7357 u28 28) u92 92) u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2665 u123 123),Z4235⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5604 u117 117),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z7808 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4857,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z6062 u28 28) u92 92),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2261,Z3547⟩,⟨⟨Z550,Z5321,Z550,Z550⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6859,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R Z2504 u104 104) u128 128),Z3833⟩,⟨⟨Z777,(R Z5428 u93 93),Z777,Z777⟩,⟨(R u36 Z1822 36),(R (R Z7525 u28 28) u92 92),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2703,Z4275⟩⟩,⟨⟨⟨Z141,Z4699,Z141,Z141⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5639 u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z2083,Z3326⟩,⟨⟨(R u65 Z415 65),Z5198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),Z6386,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2321 u61 61),Z3654⟩,⟨⟨Z590,Z5342,Z590,Z590⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z6994 u28 28) u92 92),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2585 u54 54) u58 58),Z3915⟩,⟨⟨Z804,(R Z5495 u117 117),Z804,Z804⟩,⟨(R u36 Z1838 36),(R (R Z7594 u28 28) u92 92),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R Z2821 u117 117),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R Z5540 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1928,(R (R Z7733 u28 28) u92 92),Z1928,Z1928⟩,(R Z2926 u128 128)⟩,⟨⟨(R u78 Z288 78),(R Z4795 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1103,Z5776,Z1103,Z1103⟩,Z2177,Z3390⟩,⟨⟨(R u78 Z478 78),(R Z5233 u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1277 121),Z6622,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 (R u78 Z2394 78) 126),Z3738⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5380,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1712,(R (R Z7253 u28 28) u92 92),Z1712,Z1712⟩,Z2640,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4544,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5574 u93 93),Z917,Z917⟩,⟨(R Z1974 u104 104),(R (R Z7757 u28 28) u92 92),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z328 71),(R Z4824 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5860,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R u107 Z2239 107) u123 123),Z3495⟩,⟨⟨(R Z519 u43 43),Z5298,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1378,(R (R Z6829 u28 28) u92 92),Z1378,Z1378⟩,(R u127 (R u107 Z2446 107) 127),Z3789⟩,⟨⟨(R u71 Z739 71),Z5410,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,(R (R Z7446 u28 28) u92 92),Z1763,Z1763⟩,(R u36 Z2669 36),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),Z5611,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2021 71),(R Z7825 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z344 7),Z4866,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z6150 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2272 107),Z3568⟩,⟨⟨Z557,Z5325,Z557,Z557⟩,⟨Z1553,Z6867,Z1553,Z1553⟩,(R u57 Z2509 57),Z3859⟩,⟨⟨Z783,Z5437,Z783,Z783⟩,⟨(R u36 Z1826 36),(R (R Z7530 u28 28) u92 92),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R Z2713 u100 100),Z4291⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4724,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1041,(R Z5647 u117 117),Z1041,Z1041⟩,(R u121 Z2117 121),Z3339⟩,⟨⟨(R u65 Z424 65),(R Z5204 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),(R (R Z6494 u28 28) u92 92),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2334,Z3665⟩,⟨⟨Z599,Z5347,Z599,Z599⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z6999 u28 28) u92 92),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2598,(R Z3995 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5503 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1844 36),(R (R Z7633 u28 28) u92 92),(R u36 Z1844 36),(R u36 Z1844 36)⟩,Z2829,(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4448,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R (R Z5547 u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7742 u28 28) u92 92),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨Z296,Z4803,Z296,Z296⟩,⟨Z1112,Z5786,Z1112,Z1112⟩,Z2186,Z3422⟩,⟨⟨(R u78 Z483 78),Z5240,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6682 u104 104),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u107 Z2428 107),Z3757⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5394,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1729,Z7274,Z1729,Z1729⟩,Z2649,Z4215⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R Z5579 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1981 7),(R (R Z7764 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z332 71),Z4832,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5974,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u36 Z2253 36),Z3503⟩,⟨⟨(R u107 Z529 107),Z5304,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z6842 u28 28) u92 92),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R (R Z2475 u46 46) u64 64),Z3806⟩,⟨⟨(R u71 Z746 71),(R Z5418 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),(R Z7463 u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2677,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1009 84),Z5626,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u36 Z2036 36),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z365 71),(R Z4885 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,Z6202,Z1197,Z1197⟩,Z2280,Z3613⟩,⟨⟨Z573,(R Z5332 u93 93),Z573,Z573⟩,⟨(R u127 Z1588 127),(R (R Z6891 u28 28) u92 92),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2541 121),Z3863⟩,⟨⟨Z794,Z5459,Z794,Z794⟩,⟨(R u36 Z1830 36),(R (R Z7568 u28 28) u92 92),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R (R Z2743 u54 54) u61 61),(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4774,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),Z5714,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u121 (R u107 Z2125 107) 121),Z3355⟩,⟨⟨(R u65 Z431 65),Z5209,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),(R (R Z6534 u28 28) u92 92),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2345 u125 125),Z3677⟩,⟨⟨(R u78 Z626 78),Z5363,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u1 Z1666 1),(R (R Z7085 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2608,Z4023⟩,⟨⟨(R u65 Z845 65),(R Z5514 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R (R Z7648 u28 28) u92 92),Z1894,Z1894⟩,(R u127 Z2868 127),(R Z4391 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4403 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5519 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,(R (R Z7689 u28 28) u92 92),Z1919,Z1919⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4786,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5738,Z1077,Z1077⟩,(R (R Z2159 u46 46) u58 58),Z3378⟩,⟨⟨(R Z462 u14 14),(R Z5224 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z6554 u28 28) u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2382 126),Z3710⟩,⟨⟨(R u78 Z679 78),Z5370,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1694 65),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2619,Z4032⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z5566 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,(R (R (R Z7749 u28 28) u92 92) u104 104),Z1957,Z1957⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z320 71),(R Z4816 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z5841,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u107 Z2220 107),Z3443⟩,⟨⟨Z493,Z5245,Z493,Z493⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z6754 u28 28) u92 92),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u127 Z2435 127),Z3763⟩,⟨⟨(R u7 Z716 7),Z5400,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R (R Z7353 u28 28) u92 92),Z1756,Z1756⟩,(R Z2661 u123 123),Z4228⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4624,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),Z5600,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),Z7799,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4852,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z6010 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2258,Z3521⟩,⟨⟨Z546,Z5317,Z546,Z546⟩,⟨Z1461,(R (R Z6847 u28 28) u92 92),Z1461,Z1461⟩,Z2493,Z3829⟩,⟨⟨Z765,(R Z5425 u93 93),Z765,Z765⟩,⟨(R u36 Z1819 36),Z7520,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u84 Z2696 84),Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4684,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5634 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u36 Z2048 36),Z3321⟩,⟨⟨(R u1 Z392 1),(R Z5194 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z6342,Z1210,Z1210⟩,(R (R Z2316 u46 46) u61 61),Z3649⟩,⟨⟨Z583,(R Z5337 u93 93),Z583,Z583⟩,⟨Z1606,Z6980,Z1606,Z1606⟩,Z2560,Z3881⟩,⟨⟨(R u78 Z799 78),(R Z5490 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u36 Z1835 36),(R (R Z7591 u28 28) u92 92),(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u126 Z2815 126),(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4412 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5536 u93 93),Z882,Z882⟩,⟨(R Z1923 u117 117),(R (R Z7693 u28 28) u92 92),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z270,Z4792,Z270,Z270⟩,⟨Z1082,Z5762,Z1082,Z1082⟩,Z2171,Z3385⟩,⟨⟨(R u78 Z472 78),(R Z5230 u93 93),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1270 121),Z6602,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 (R u78 Z2390 78) 126),Z3733⟩,⟨⟨(R u78 Z691 78),Z5376,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1701 65),(R (R Z7249 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2635,Z4192⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4532,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R Z5570 u93 93),Z909,Z909⟩,⟨(R Z1971 u104 104),(R (R Z7753 u28 28) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z325 71),(R Z4821 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),Z5855,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 Z2233 107),Z3472⟩,⟨⟨(R Z515 u43 43),Z5285,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1363 u28 28),(R (R Z6808 u28 28) u92 92),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u107 Z2440 107),Z3780⟩,⟨⟨(R u7 Z725 7),Z5406,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),(R (R Z7360 u28 28) u92 92),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2666,Z4236⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z5605,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2016 71),(R Z7810 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4861,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z6082 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u36 Z2262 36),Z3548⟩,⟨⟨Z551,Z5322,Z551,Z551⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6861,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2505 u104 104) u128 128),Z3835⟩,⟨⟨(R Z779 u14 14),Z5432,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u36 Z1823 36),(R (R (R Z7526 u28 28) u92 92) u104 104),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u84 Z2705 84),Z4283⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4711 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,Z5640,Z1023,Z1023⟩,(R u57 Z2089 57),Z3328⟩,⟨⟨(R u65 Z418 65),Z5201,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,Z6394,Z1217,Z1217⟩,Z2323,Z3656⟩,⟨⟨(R Z593 u92 92),Z5344,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1640,(R (R Z6995 u28 28) u92 92),Z1640,Z1640⟩,(R (R Z2586 u54 54) u58 58),Z3931⟩,⟨⟨Z809,Z5496,Z809,Z809⟩,⟨(R u36 Z1839 36),(R (R Z7595 u28 28) u92 92),(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2825,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4442,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,(R Z5543 u93 93),Z889,Z889⟩,⟨Z1931,(R (R Z7734 u28 28) u92 92),Z1931,Z1931⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R u78 Z290 78),Z4796,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1105,Z5777,Z1105,Z1105⟩,Z2180,Z3413⟩,⟨⟨(R u78 Z479 78),Z5236,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1282 u93 93),(R Z6634 u104 104),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2401,Z3739⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5390,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u36 Z1723 36),(R (R Z7254 u28 28) u92 92),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2642,Z4203⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z5575 u93 93),Z935,Z935⟩,⟨Z1975,(R (R (R Z7759 u28 28) u92 92) u104 104),Z1975,Z1975⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z329 71),Z4827,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5866,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R u107 Z2240 107) u123 123),Z3498⟩,⟨⟨Z522,Z5300,Z522,Z522⟩,⟨Z1379,(R (R Z6839 u28 28) u92 92),Z1379,Z1379⟩,Z2454,Z3801⟩,⟨⟨(R u71 Z740 71),(R Z5412 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u100 100),(R (R (R Z7448 u28 28) u92 92) u104 104),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2671,Z4243⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4655,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1003 84),(R Z5613 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2022 71),Z7828,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z361 71),Z4876,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z6154,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 Z2274 107),Z3570⟩,⟨⟨Z559,(R Z5327 u93 93),Z559,Z559⟩,⟨Z1584,(R Z6874 u104 104),Z1584,Z1584⟩,(R u57 Z2512 57),Z3860⟩,⟨⟨(R u78 Z785 78),Z5438,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u36 Z1827 36),Z7548,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2735,Z4292⟩⟩,⟨⟨⟨Z194,Z4768,Z194,Z194⟩,⟨Z1046,(R Z5648 u117 117),Z1046,Z1046⟩,(R u121 Z2119 121),Z3351⟩,⟨⟨(R u65 Z427 65),Z5205,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,(R Z6514 u104 104),Z1222,Z1222⟩,Z2336,Z3671⟩,⟨⟨Z615,(R Z5348 u117 117),Z615,Z615⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z7000 u28 28) u92 92),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2602,(R Z3996 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5510 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z7641,Z1871,Z1871⟩,(R u127 Z2856 127),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,(R Z5549 u93 93),Z899,Z899⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z7743 u28 28) u92 92) u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z314 7),Z4806,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z5820,Z1114,Z1114⟩,Z2187,Z3424⟩,⟨⟨(R u78 Z484 78),Z5241,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1322,(R Z6686 u104 104),Z1322,Z1322⟩,(R u127 Z2430 127),Z3759⟩,⟨⟨(R u7 Z707 7),Z5395,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R (R Z7297 u28 28) u92 92),Z1743,Z1743⟩,Z2651,Z4216⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4571,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,(R (R Z5581 u93 93) u117 117),Z943,Z943⟩,⟨(R u7 Z1984 7),(R (R Z7765 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z333 71),Z4833,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z5986,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2254,Z3505⟩,⟨⟨(R u107 Z532 107),Z5310,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R (R Z6843 u28 28) u92 92) u104 104),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R (R Z2477 u46 46) u64 64),Z3808⟩,⟨⟨(R u71 Z748 71),(R Z5420 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1802 107),(R (R Z7491 u28 28) u92 92),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u36 Z2678 36),Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5628 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u36 Z2041 36),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4886,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R Z6214 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2281,Z3616⟩,⟨⟨Z574,(R Z5333 u93 93),Z574,Z574⟩,⟨(R u127 Z1589 127),(R (R Z6922 u28 28) u92 92),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2542 121),Z3864⟩,⟨⟨(R u78 Z795 78),(R Z5460 u117 117),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u36 Z1831 36),(R (R Z7578 u28 28) u92 92),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2744 u54 54) u61 61),(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4777,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5715,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u121 Z2128 121),Z3372⟩,⟨⟨Z436,Z5216,Z436,Z436⟩,⟨(R u84 Z1226 84),(R (R Z6538 u28 28) u92 92),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2346 u125 125),Z3689⟩,⟨⟨(R u78 Z629 78),Z5365,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1668 1),(R (R Z7097 u28 28) u92 92),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2610,Z4024⟩,⟨⟨(R u65 Z847 65),(R Z5515 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R (R Z7650 u28 28) u92 92),Z1895,Z1895⟩,(R u127 Z2869 127),(R Z4392 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22886 ok22886)
