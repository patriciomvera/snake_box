import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s42780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195179) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1080958476085461032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 9150593986731289870426) (lf 1613893) (lf 1613893)) (node (lf 6510223393) (lf 675616911396077580) (lf 6510223393) (lf 6510223393))) (node (node (lf 9887797112474035109892) (lf 3342673) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 102816082665643) (lf 102266124582956) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 134702522892308) (lf 120410416439491) (lf 120410416439491)) (node (lf 57731273498665) (lf 8560262104693537964044) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 84023517546408279781031942) (lf 3187075) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961229026328720) (lf 128655075131446) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 46734814781461) (lf 1103500667102363686) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 7231889373497756303386) (lf 2023669) (lf 2023669))) (node (node (lf 990895282853224602) (lf 918820090991149084) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 7969624018563054534664) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 7453277330577507614758) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 12482723880) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369543813) (lf 9150666049822886068324) (lf 15369543813) (lf 15369543813)) (node (lf 15369789603) (lf 76973196083212) (lf 15369789603) (lf 15369789603))) (node (node (lf 385035) (lf 3473755) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 1103483073842315286) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175145191) (lf 972867685371379732) (lf 16175145191) (lf 16175145191))) (node (node (lf 12416458889) (lf 126452897726504) (lf 12416458889) (lf 12416458889)) (node (lf 12550824099) (lf 8855464076158700388406) (lf 12550824099) (lf 12550824099)) (node (lf 65426915254343) (lf 1103509463866605616) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147495) (lf 7453223284083444187168) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829783) (lf 8412526031313100505116) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 128658296356966) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410684874907) (lf 6124994647185017716744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 972868784883367974) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 963886874261880872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503843527) (lf 1103490769484300296) (lf 15503843527) (lf 15503843527)) (node (lf 128108474425541) (lf 6125039685380314759180) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 846773498580123788) (lf 131953475846196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 1103473178908606496) (lf 6375989323) (lf 6375989323)) (node (lf 129207784521898) (lf 1044953867785797652) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 85232590957988797898440714) (lf 14228185172) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098979476296319140) (lf 9150539925943575281722) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804116066455) (lf 1103492972534120516) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 7231871364596804927524) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954589) (lf 123155772080156) (lf 123705863954589) (lf 123705863954589)) (node (lf 12684992669) (lf 9150666036628746534988) (lf 12684992669) (lf 12684992669)) (node (lf 8265136760400524181660) (lf 6493992579054663139336) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277079) (lf 8560181064089500958776) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 1035953265466703912) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556637982856) (lf 1103486371706159116) (lf 127556637982856) (lf 127556637982856)) (node (lf 128108608643271) (lf 8191102043237306908684) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161240211) (lf 3309935) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 8634103146174271488052) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1103486373316771876) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 6051252716781923729434) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888236565) (lf 16107044875) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091751) (lf 131955086458956) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248956297300) (lf 1103503968992739416) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16376365244) (lf 7305739405685070168100) (lf 16376365244) (lf 16376365244))) (node (node (lf 12013838499) (lf 8412724189696705167388) (lf 12013838499) (lf 12013838499)) (node (lf 12819292319) (lf 9150639019429028773972) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 7305703361494888349704) (lf 14967070935) (lf 14967070935)) (node (lf 3326241) (lf 1044943972583931974) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 954862082686615592) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042021381) (lf 9150639022727563657306) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709958095064) (lf 747674506507747340) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112710479126669) (lf 3473749) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 119858310889516) (lf 129205167038635) (lf 129205167038635)) (node (lf 981897982156300482) (lf 134703730999316) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642341) (lf 828746997589819412) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12282224791) (lf 85770966990876) (lf 12282224791) (lf 12282224791)) (node (lf 3691421747) (lf 8265096208204882935862) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 1103478677137915946) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023651) (lf 7969759136447480545306) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 1080949679992406044) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 128657491050586) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 693629111150739464) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7231952430489609371686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 13690830888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377182341) (lf 1103458883646619656) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 7969669056758351577100) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 3244383) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 7896026217641687826484) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 134700241387542) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712016101) (lf 1044928579017981972) (lf 16712016101) (lf 16712016101))) (node (node (lf 101165808402568) (lf 11543085067) (lf 101165808402568) (lf 101165808402568)) (node (lf 31339638464533) (lf 9150666024534118629430) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 1103490772705525816) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 6789149504627947126816) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 100066027552796) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 136355146301546) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 675614716265152520) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 1044928579018293290) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3309887) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 981902372551442472) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564253893) (lf 1103503963624030216) (lf 14564253893) (lf 14564253893)) (node (lf 1099005867797004484) (lf 7969714092754625363980) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 10805715081) (lf 3309929) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 7896161325630509187124) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1103489671583268896) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 7231862349700968775702) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102814874558611) (lf 14630469643) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638441930791) (lf 9150593969139103825978) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1103509465208782916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 7969741127546529169444) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 123705863938193) (lf 131951865233436) (lf 123705863938193) (lf 123705863938193)) (node (lf 11732412989545260630046) (lf 9150548947436481200212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756520526) (lf 7969732104954111623176) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3195163) (lf 1044936276002537528) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188972292462395396) (lf 3244363) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57728185999369) (lf 1117019159478976552) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829174317131) (lf 134699570298892) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608413863) (lf 765688909849247756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 9150666023434607001652) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 134701180911652) (lf 6107619411) (lf 6107619411)) (node (lf 1974504) (lf 7231844337501482516506) (lf 1974504) (lf 1974504))) (node (node (lf 1279039888305635348) (lf 963886877550231636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 135802102669463) (lf 123159530176596) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 134705744560232) (lf 14564384981) (lf 14564384981)) (node (lf 16510599358) (lf 828752498772082724) (lf 16510599358) (lf 16510599358))) (node (node (lf 15235080355) (lf 8855464061865049227292) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 8412724221582542372950) (lf 5033730115) (lf 5033730115)) (node (lf 14967038111) (lf 8560081958509419560968) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 127550731649104) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3457325) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 1026919677798285352) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295802051) (lf 9150612004428334268512) (lf 14295802051) (lf 14295802051)) (node (lf 1859683) (lf 855760899175251980) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835717) (lf 3178841) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654370) (lf 128654404042796) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1053962173398212802) (lf 134705744510996) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860044900) (lf 747685501624123412) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 118209782145171) (lf 981870486713761803) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405347) (lf 8855401025763917086774) (lf 3691405347) (lf 3691405347)) (node (lf 1098999269854716114) (lf 134701583810602) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1859763) (lf 7453313352777456877594) (lf 1859763) (lf 1859763))) (node (node (lf 6375612447) (lf 94568469331996) (lf 6375612447) (lf 6375612447)) (node (lf 16711622839) (lf 126458870415456) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224209946) (lf 765686706262409224) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 7969822193439333613606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 15033172008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664488512300269574) (lf 1103469878763061256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731139264581) (lf 6789095450437302304780) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1433745) (lf 3342687) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 112162266251316) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 1103469879971020826) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 61030076604459) (lf 101160438923284) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 972878685320429704) (lf 981883680853491723) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1387137825643986964) (lf 119859250413626) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804250415303) (lf 1103503966845255736) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 882793493264105504) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966841503) (lf 7527109337371195686940) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844155546) (lf 9150548943038434689100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 6272586614173472079880) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 828759095841849392) (lf 3178773) (lf 3178773)))) (node (node (node (lf 73735) (lf 3195205) (lf 73735) (lf 73735)) (node (lf 31338833174537) (lf 1117010363385823272) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564253833) (lf 1103464381473275916) (lf 14564253833) (lf 14564253833)) (node (lf 1099005867796758692) (lf 7453223273088327909388) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1204243) (lf 3441003) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 8412679166894570913844) (lf 3154468903) (lf 3154468903)) (node (lf 122059683872966) (lf 1103500666699710496) (lf 122059683872966) (lf 122059683872966)) (node (lf 110620845065368920025317422) (lf 747680006884605974) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073901723) (lf 15301927012) (lf 120409073901723) (lf 120409073901723)) (node (lf 93694038668630720082395158) (lf 9150666026733141884986) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 134703462858822) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521933528) (lf 7305703376888051138596) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2617548835) (lf 7896161312436369653788) (lf 2617548835) (lf 2617548835)) (node (lf 1432179319744348190) (lf 8486511196778003169364) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12913148743045081579550) (lf 7305658325498614562824) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391773) (lf 8560262132181328658494) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1187977) (lf 3457357) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 134699570544652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108013067185963174) (lf 7453367388276404027404) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 10182981059645083369476) (lf 3539315) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11216124826914795126824) (lf 9150422830154240180278) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916691) (lf 134701181157412) (lf 14295916691) (lf 14295916691)) (node (lf 16175136944) (lf 7453223280784909303834) (lf 16175136944) (lf 16175136944))) (node (node (lf 88521223397517) (lf 1008923970718318603) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777879) (lf 5903588682303826657288) (lf 1777879) (lf 1777879)) (node (lf 991329) (lf 7969885242734605287460) (lf 991329) (lf 991329))) (node (node (lf 1351717) (lf 9150638988642703196188) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (node (lf 6510338137) (lf 7453367386077380771848) (lf 6510338137) (lf 6510338137)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 963870381587218472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295867589) (lf 9150666047623862812768) (lf 14295867589) (lf 14295867589)) (node (lf 6913024035) (lf 76971182817292) (lf 6913024035) (lf 6913024035))) (node (node (lf 918828891648401540) (lf 3342681) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944579064422562) (lf 8412679162496524402732) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404901) (lf 972865486348091412) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14563942551) (lf 327691) (lf 14563942551) (lf 14563942551)) (node (lf 12148170899) (lf 9150566945342316298294) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1103490772168654896) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 1044919782925271066) (lf 2007269) (lf 2007269))) (node (node (lf 4228112407) (lf 8486276978811053899804) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 126459138850916) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 972852292208459784) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 7453367402570055188518) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 16107044904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165251) (lf 1103478674856214536) (lf 13893165251) (lf 13893165251)) (node (lf 1603338648727339044) (lf 7453178237092054122508) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1103490770692259866) (lf 5436465223) (lf 5436465223)) (node (lf 129207851638955) (lf 972888576092618772) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 50029859659795) (lf 12482723851) (lf 50029859659795) (lf 50029859659795)) (node (lf 103915996995749) (lf 131953878499386) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 1103490773108179006) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023607) (lf 1044923081460154400) (lf 2023607) (lf 2023607))) (node (node (lf 1297089471455674396) (lf 112160655638556) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12685107373) (lf 8634112166567665778764) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 6125039683181291503624) (lf 15101304989) (lf 15101304989)) (node (lf 3326229) (lf 972874282441506864) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122439) (lf 3162439) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 1026943867054456872) (lf 26940786647049) (lf 26940786647049)) (node (lf 15637979273) (lf 1103473177566429196) (lf 15637979273) (lf 15637979273)) (node (lf 57731273252903) (lf 6789149493632830849036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111059) (lf 3162479) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 8412697181293080428596) (lf 7449468967) (lf 7449468967)) (node (lf 1513271052884099148) (lf 1103473179177041956) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1974385) (lf 8560199059796312801302) (lf 1974385) (lf 1974385))) (node (node (lf 981886983952629915) (lf 15704580202) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93696104730989123407757334) (lf 123158993305676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987498068) (lf 134704670638160) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1121530463204868280) (lf 8191147092427720228900) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 12819325111) (lf 9150611997831264501844) (lf 12819325111) (lf 12819325111)) (node (lf 15101321431) (lf 8560036922513145774088) (lf 15101321431) (lf 15101321431)) (node (lf 3178785) (lf 8191327254005001420868) (lf 3178785) (lf 3178785)))) (node (node (node (lf 614411) (lf 3211601) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8633886968994110799916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 134701180551188) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108012517094375590) (lf 7969903243938975268876) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10256632915856606773254) (lf 3449251) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030833297) (lf 119858981978166) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 1103489671985922086) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 7453232287984164061210) (lf 811091) (lf 811091))) (node (node (lf 103914654638221) (lf 774704900767809564) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076653869361651925158) (lf 125358687682646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 7231754255613330292744) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 765703201487142950) (lf 3195139) (lf 3195139))) (node (node (lf 55528357437477) (lf 963864884028997672) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235342531) (lf 9150621006130030886998) (lf 15235342531) (lf 15235342531)) (node (lf 6510338081) (lf 909801896888844296) (lf 6510338081) (lf 6510338081)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 1116987273641295912) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505150531) (lf 8486529214475047567450) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212121) (lf 693631310173995020) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 9887797121270128132100) (lf 3375445) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 129204361732267) (lf 112161729380396) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509461699) (lf 134702925594644) (lf 129206509461699) (lf 129206509461699)) (node (lf 66528037642343) (lf 738675003700232212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (node (lf 131953275027600) (lf 131953610063926) (lf 131953275027600) (lf 131953275027600)) (node (lf 48933972254741) (lf 1103503965637296166) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 7305676349792728727578) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615939724) (lf 954848888546983964) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 31339772813353) (lf 123159932829786) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843417) (lf 8559919828922833928200) (lf 1843417) (lf 1843417)) (node (lf 3318163) (lf 7969786164642314584102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 963872580610506792) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377247941) (lf 9150639029324633423974) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 5682272791614206427148) (lf 15772475619) (lf 15772475619))) (node (node (lf 647179) (lf 3490139) (lf 647179) (lf 647179)) (node (lf 26941055082509) (lf 9150638997438796218412) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 1103486372377247766) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712016103) (lf 792724797103849492) (lf 16712016103) (lf 16712016103))) (node (node (lf 14563942537) (lf 131948911853575) (lf 14563942537) (lf 14563942537)) (node (lf 12550824083) (lf 9150611981338590085174) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 134701986463792) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 738678305187987488) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819112095) (lf 8486313007608072929308) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559963) (lf 131956831289446) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253867210) (lf 6272568599774962565128) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 8560172049193664806954) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3162431) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 1008922871206674472) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503909063) (lf 1103492968507588616) (lf 15503909063) (lf 15503909063)) (node (lf 128108474425509) (lf 6272613637970259607564) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9731940489) (lf 3408231) (lf 9731940489) (lf 9731940489)) (node (lf 846771849111306380) (lf 136351522422836) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 1103475377931894816) (lf 7449731147) (lf 7449731147)) (node (lf 129207784521898) (lf 6125057705276382412822) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 85232590957989897410068490) (lf 14227767307) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098981675319574692) (lf 9150548933142830039098) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571270) (lf 134703328395332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147481) (lf 7305658340891777351716) (lf 8121147481) (lf 8121147481))) (node (node (lf 15100813471) (lf 125354795368476) (lf 15100813471) (lf 15100813471)) (node (lf 851282596235411612) (lf 8265105231896812109908) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1826911) (lf 6789140484234552836104) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 891813888671662136) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188972292462395396) (lf 3342663) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339370061833) (lf 1080989262411497512) (lf 31339370061833) (lf 31339370061833)) (node (lf 127557845958792) (lf 1103489670241091596) (lf 127557845958792) (lf 127557845958792)) (node (lf 128108608643239) (lf 8560036924712169029644) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 945853788618670227) (lf 3342703) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11745452199) (lf 9150611980239078457396) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1103489671851704356) (lf 6107603027) (lf 6107603027)) (node (lf 7584161873) (lf 6125039693076896153626) (lf 7584161873) (lf 7584161873))) (node (node (lf 18143888236557) (lf 16644104312) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091735) (lf 136353133035596) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 1103509466550960216) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577716415) (lf 828752496758816804) (lf 16577716415) (lf 16577716415))) (node (node (lf 15235063971) (lf 8486511165991677591580) (lf 15235063971) (lf 15235063971)) (node (lf 860289795624386718) (lf 9150666041026793046100) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070927) (lf 7453277314084833198088) (lf 14967070927) (lf 14967070927)) (node (lf 3359011) (lf 1044946171204337738) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 155659) (lf 3375405) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 963869282075574312) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868503918561476612) (lf 9150666044325327929434) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709958095008) (lf 765688905285664780) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 112711552868493) (lf 3490133) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361715875) (lf 123156845821996) (lf 129204361715875) (lf 129204361715875)) (node (lf 1053955576194228418) (lf 16442327060) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129454227497) (lf 882790193923571732) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14429708439) (lf 10470088732) (lf 14429708439) (lf 14429708439)) (node (lf 3959857203) (lf 9150539923744552026166) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522401300) (lf 1103483075184492586) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023635) (lf 765696606430642202) (lf 2023635) (lf 2023635))) (node (node (lf 2214846491) (lf 1116978477548240924) (lf 2214846491) (lf 2214846491)) (node (lf 1405154423445291048) (lf 131956025983066) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 52232909840411) (lf 720650709317615624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 7305739406784581795878) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 14227767336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 134699301371912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 6051225687487578062860) (lf 15772442787) (lf 15772442787))) (node (node (lf 9961593105864873558022) (lf 3277151) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1351106279510409228) (lf 9150404814656219037748) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120960038027460) (lf 1103500666028621846) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712081641) (lf 828759092217905172) (lf 16712081641) (lf 16712081641))) (node (node (lf 118757994446984) (lf 12080701492) (lf 118757994446984) (lf 118757994446984)) (node (lf 1387139475112869924) (lf 112162668904506) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441748167) (lf 1103492971728814136) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 8560036935707285307424) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579355) (lf 8264961085922410414108) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 136355548954736) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 675614718278418440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 8560262121186212380714) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 1008923970718318632) (lf 31339370061863) (lf 31339370061863)) (node (lf 15637995717) (lf 1103509461182251016) (lf 15637995717) (lf 15637995717)) (node (lf 1099005867797004452) (lf 6125057699778824273932) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 11879456905) (lf 3342697) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 8265096207105371308084) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1103490771094913056) (lf 13893198023) (lf 13893198023)) (node (lf 61030076833839) (lf 738672807629848598) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120407060603027) (lf 15033171975) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638441930775) (lf 9150611983537613340730) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 134703328641092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543862660726840) (lf 8560036937906308562980) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15100813457) (lf 136349911810076) (lf 15100813457) (lf 15100813457)) (node (lf 1432179320012849198) (lf 8412697198885266473044) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 105784551419033653416149022) (lf 8560027915313891016712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 8560181067388035842110) (lf 3244315) (lf 3244315)))) (node (node (node (lf 145138219294726) (lf 3342667) (lf 145138219294726) (lf 145138219294726)) (node (lf 89464347826477860678582308) (lf 1080992560946429992) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 58829040083011) (lf 1103500665357533196) (lf 58829040083011) (lf 58829040083011)) (node (lf 127008828350631) (lf 792710505600253964) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46732801122309) (lf 3424627) (lf 46732801122309) (lf 46732801122309)) (node (lf 62125695688745) (lf 102266795671606) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 1103500666968145956) (lf 14430150867) (lf 14430150867)) (node (lf 16175136944) (lf 7969714100451206758426) (lf 16175136944) (lf 16175136944))) (node (node (lf 1279039888305635340) (lf 963886874261880843) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015642841255) (lf 125358553464916) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272279) (lf 630578715964833800) (lf 15101272279) (lf 15101272279)) (node (lf 1818814) (lf 7305793448880598712356) (lf 1818814) (lf 1818814))) (node (node (lf 12013887651) (lf 9150611967044938924060) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 8486511197877514797142) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 792708308590264328) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260709) (lf 1044953868188581976) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3522861) (lf 548883) (lf 548883)) (node (lf 1026919682631049378) (lf 1080962874132037672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15369543875) (lf 8855473106447699329120) (lf 15369543875) (lf 15369543875)) (node (lf 6913040483) (lf 882782497342128140) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 3211609) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053937981860438178) (lf 131952938975276) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1679437) (lf 16442572820) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040680) (lf 828750296124751892) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7896026205551422750854) (lf 98965106622504) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 9150548930943806783542) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109380) (lf 1103483075587145776) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1728691) (lf 909811792493494298) (lf 1728691) (lf 1728691))) (node (node (lf 2080595991) (lf 7527046286976412385308) (lf 2080595991) (lf 2080595991)) (node (lf 16711622837) (lf 128657893703776) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 792708304429285384) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 8191183122324250886182) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360931) (lf 15301640232) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736546106338197510) (lf 1103472077786349576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 55531981545509) (lf 7010456379322219577356) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695889) (lf 3514795) (lf 1695889) (lf 1695889)) (node (lf 103915460059301) (lf 116560312827956) (lf 103915460059301) (lf 103915460059301)) (node (lf 120960037978252) (lf 1103472078994309146) (lf 120960037978252) (lf 120960037978252)) (node (lf 1630363545429098570) (lf 1044939574134423572) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 118759605141640) (lf 12214919222) (lf 118759605141640) (lf 118759605141640)) (node (lf 1387139475112755220) (lf 123157785346106) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311441649815) (lf 1103509464403476536) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 7969876233336327274528) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191210140627843104918) (lf 8486340029205837201436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 846779546229620890) (lf 9150566957436944203852) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853149) (lf 7453178234893030866952) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 8560145030894435418160) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (node (lf 57728185999399) (lf 1026940568519524392) (lf 57728185999399) (lf 57728185999399)) (node (lf 15637995657) (lf 1103466580496564236) (lf 15637995657) (lf 15637995657)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3457387) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 8486466143189543338036) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 1103503965234642976) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503521126143666798638) (lf 8191102048734865047574) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 120409073868947) (lf 15301640203) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730989123407855654) (lf 116561923440716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 134703731048522) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933496) (lf 7453277329477995986980) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2885984291) (lf 8043735265026314502172) (lf 2885984291) (lf 2885984291)) (node (lf 11732412989545260630046) (lf 8855446078252865290324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195735) (lf 7453232278088559411208) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440925) (lf 1044939574537420862) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106507) (lf 3490125) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 7896017206044386557996) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 134700240912404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1044962122311188646) (lf 882782500161093644) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 1369155862660497452) (lf 112162400469046) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14698602707) (lf 1103475378334548006) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7969732114849716273178) (lf 974947) (lf 974947))) (node (node (lf 103914654638235) (lf 1117010364392734806) (lf 103914654638235) (lf 103914654638235)) (node (lf 135802505322663) (lf 136353669906516) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 6124949611188743929864) (lf 16711885015) (lf 16711885015)) (node (lf 925793) (lf 909817290051633188) (lf 925793) (lf 925793))) (node (node (lf 24741763391523) (lf 9150666010240467468316) (lf 24741763391523) (lf 24741763391523)) (node (lf 15235326147) (lf 8855464093750886432854) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 882780299124572168) (lf 53332690018337) (lf 53332690018337)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049348) (lf 1008906378532012072) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15369609413) (lf 8855473108646722584676) (lf 15369609413) (lf 15369609413)) (node (lf 15504023779) (lf 972854491231715340) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828892453732493) (lf 3359067) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417261) (lf 8412724198492798189612) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1103473178237517846) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 999887084514967572) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12416376969) (lf 116557292929064) (lf 12416376969) (lf 12416376969)) (node (lf 12550856883) (lf 8486511180285328752694) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587207) (lf 1103492971191943216) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007253) (lf 6125057710773940551712) (lf 2007253) (lf 2007253))) (node (node (lf 6375596055) (lf 9150359765465805717532) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629418) (lf 128658162139236) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066955) (lf 1044909887320129544) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 882796791798988838) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036163) (lf 1103483072902791176) (lf 14430036163) (lf 14430036163)) (node (lf 13134550210374361710628) (lf 7969687071156861091852) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 125356405981236) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 134700509823002) (lf 6376005711) (lf 6376005711)) (node (lf 15772434634) (lf 118753162035220) (lf 15772434634) (lf 15772434634))) (node (node (lf 50031738740763) (lf 981886979388424203) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447589) (lf 136351925076026) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 1103500668712976446) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 8560262115688654241824) (lf 16577781975) (lf 16577781975))) (node (node (lf 158336117121054) (lf 116558702215196) (lf 158336117121054) (lf 158336117121054)) (node (lf 12685107357) (lf 8855473095452583051340) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 6493974564656153624584) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 1044931877553176624) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3211591) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 1035951066443415592) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638143113) (lf 1103475376589717516) (lf 15638143113) (lf 15638143113)) (node (lf 61029808136231) (lf 7453232280287582666764) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013723795) (lf 3244399) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 9150566944242804670516) (lf 7449600047) (lf 7449600047)) (node (lf 1513271053890756686) (lf 1103475378200330276) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913489) (lf 1044917583902015510) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 981886983818403986) (lf 15704342539) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091763) (lf 125358016593996) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549291054346977364) (lf 134705073340496) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2007261) (lf 8560081973902582349860) (lf 2007261) (lf 2007261))) (node (node (lf 87650737709102135901454371) (lf 8043744272225569259548) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325103) (lf 8855473099850629562452) (lf 12819325103) (lf 12819325103)) (node (lf 123710025162911) (lf 6494019600652427411464) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211553) (lf 1044942873072304196) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155085) (lf 3244369) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 8855247897879028072492) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410282221763) (lf 134701314785300) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908841) (lf 8560199054298754662412) (lf 1908841) (lf 1908841))) (node (node (lf 10256777031044682629126) (lf 3473785) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97318457409680) (lf 123157516910646) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 1103490771497566246) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 747682205907861530) (lf 811059) (lf 811059))) (node (node (lf 121506840682637) (lf 810733698323644444) (lf 121506840682637) (lf 121506840682637)) (node (lf 9076653869361651925142) (lf 126458199326806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 7305541231908302716936) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 8560054953404329705510) (lf 3227907) (lf 3227907))) (node (node (lf 55528894308389) (lf 981879282806915112) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 8855491115348650704982) (lf 14161633475) (lf 14161633475)) (node (lf 6510288977) (lf 7969903241739952013320) (lf 6510288977) (lf 6510288977)) (lf 3408169))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 12080021544) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 9150612001129799385178) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 720652908340871180) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 112709673787525) (lf 3391829) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 116559775957036) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314800843) (lf 134703328296980) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454243881) (lf 747682203089190932) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12282159251) (lf 3416479) (lf 12282159251) (lf 12282159251)) (node (lf 131953275011216) (lf 136351656640566) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522516036) (lf 1103509463195516966) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007251) (lf 7453250302382673575962) (lf 2007251) (lf 2007251))) (node (node (lf 990895282651873420) (lf 1008892084880736284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 66524279136309) (lf 125358956118106) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711950553) (lf 630578722004631560) (lf 16711950553) (lf 16711950553)) (node (lf 3326211) (lf 8560081975002093977638) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597575) (lf 3473717) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 1008908577555300392) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747289221) (lf 9150666050922397696102) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 6124994649384040972300) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 3539291) (lf 385055) (lf 385055)) (node (lf 1351106279510458404) (lf 9150666019036560490540) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 1103489670912180246) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 828753594659684372) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14564139169) (lf 131948911853579) (lf 14564139169) (lf 14564139169)) (node (lf 6863008549520194945170) (lf 9150620988537844842550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 1103486374658949176) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 7969732118148251156512) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966595743) (lf 8855247889082935050268) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 136354877866086) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253867162) (lf 6493929528659879837704) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 8560181056392919564330) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3244351) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 1080980466318344232) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007486173379) (lf 134699301863432) (lf 127007486173379) (lf 127007486173379)) (node (lf 125909316706469) (lf 6789122472035066576908) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805715085) (lf 3457383) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580074636) (lf 8633995059783214399540) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 1103483074513403936) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 6493992586751244533782) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 87421711769747) (lf 14362402902) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098981675520925860) (lf 9150566947541339553850) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 1103500669115629636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121032793) (lf 7453232293481722200100) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805813393) (lf 126454307012636) (lf 10805813393) (lf 10805813393)) (node (lf 1564735) (lf 8412679184486756958292) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 7305649318299359805448) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 8560199078488010473528) (lf 3326231) (lf 3326231)))) (node (node (node (lf 145136138895364) (lf 3162443) (lf 145136138895364) (lf 145136138895364)) (node (lf 57728186064937) (lf 1117018059967332392) (lf 57728186064937) (lf 57728186064937)) (node (lf 127557845942408) (lf 1103490769752735756) (lf 127557845942408) (lf 127557845942408)) (node (lf 135805324288199) (lf 7231889365801174908940) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 8634112153373526245428) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 1103490771363348516) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 6272613645666841002010) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944730714125) (lf 16643981323) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 134704670818392) (lf 14564384981) (lf 14564384981)) (node (lf 2015454) (lf 7969822192339821985828) (lf 2015454) (lf 2015454))) (node (node (lf 11476983971) (lf 9150593952646429409308) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 8855419057754612645974) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 792708306576998408) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 8560262138778398425162) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286731) (lf 3391789) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 981883680853491752) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512599404548) (lf 8634103170363527299168) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709958062240) (lf 792710503452540940) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 95118293049477) (lf 3539285) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 125355869110316) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173398221003) (lf 134704670638100) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500738601) (lf 972862187813158932) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429905047) (lf 10469212171) (lf 14429905047) (lf 14429905047)) (node (lf 3557187619) (lf 8265105215404137693238) (lf 3557187619) (lf 3557187619)) (node (lf 121510330785989) (lf 134701583564842) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023603) (lf 7453277323980437848090) (lf 2023603) (lf 2023603))) (node (node (lf 2214846487) (lf 6641602571436743295004) (lf 2214846487) (lf 2214846487)) (node (lf 1405189058262908968) (lf 136354072559706) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1558297154224275530) (lf 738665108095533064) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178761) (lf 7453313359374526644262) (lf 3178761) (lf 3178761)))) (node (node (node (lf 873787397950718084) (lf 3408183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120682653817520134) (lf 14362001448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 1103464381204840456) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 6125012663782550487052) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187975) (lf 3293535) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 102266661453876) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 1103509462121775126) (lf 112713499443340) (lf 112713499443340)) (node (lf 1117024664621465828) (lf 96762392346644) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 118759605141654) (lf 12080021515) (lf 118759605141654) (lf 118759605141654)) (node (lf 1387139475112869908) (lf 116560715481146) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110881991) (lf 134702523088952) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040055) (lf 8560081971703559094304) (lf 2040055) (lf 2040055))) (node (node (lf 12819095703) (lf 9150404801462079504412) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844221098) (lf 7896161338824648720460) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305051) (lf 5903651732698609958920) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 828759093828583472) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 1026938369496236072) (lf 26940786663433) (lf 26940786663433)) (node (lf 13356277897) (lf 134699302109192) (lf 13356277897) (lf 13356277897)) (node (lf 9003056068993060733092) (lf 6493992581253686394892) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879587985) (lf 3359083) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 9150539922645040398388) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 1103492970118201376) (lf 14966972619) (lf 14966972619)) (node (lf 13503521126143666995278) (lf 6494001593950499291158) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 120409073885339) (lf 15033491552) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772698647) (lf 9150620990736868098106) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 134703462613062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 6789194542823244169252) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1008894837821505680) (lf 8412634117704157593628) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1432179320012849182) (lf 9150566961834990714964) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 12913153249393756454942) (lf 6494001586253917896712) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 8560199081786545356862) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9731907717) (lf 3375437) (lf 9731907717) (lf 9731907717)) (node (lf 89464347826474012186542088) (lf 1117021358502264872) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 58829979623499) (lf 1103503963892465676) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 7969786150348663422988) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10182836931262867980292) (lf 3473779) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62125695672361) (lf 8264979114614571089974) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 1103503965503078436) (lf 14698586323) (lf 14698586323)) (node (lf 1974448) (lf 6125057707475405668378) (lf 1974448) (lf 1974448))) (node (node (lf 1279038238836817932) (lf 1008922873824018516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015642841239) (lf 126458065109076) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272279) (lf 5534653800828964536328) (lf 15101272279) (lf 15101272279)) (node (lf 16510599358) (lf 7969876235535350530084) (lf 16510599358) (lf 16510599358))) (node (node (lf 15235113123) (lf 9150620974244193681436) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 8855446079352376918102) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 7969822176946659196936) (lf 1843297) (lf 1843297)) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 1116991671687872552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311491) (lf 9150621011627589025888) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 891789696731086860) (lf 7181475939) (lf 7181475939))) (node (node (lf 774704907479523460) (lf 3227993) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053944579064430763) (lf 136350985551916) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535388921925) (lf 1103466581167652886) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605860044840) (lf 882793492458504212) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10805764233) (lf 100059182333963) (lf 10805764233) (lf 10805764233)) (node (lf 12550840499) (lf 8412697182392592056374) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269653364932) (lf 1103486374122078256) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1108019663920054450) (lf 7969903251635556663322) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228112411) (lf 7822194192156302082076) (lf 4228112411) (lf 4228112411)) (node (lf 136351858475188) (lf 131956428636256) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610379350219) (lf 891787497707831304) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 15435874344) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736550504854511622) (lf 1103473177297993736) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731139018789) (lf 7231817308207136849932) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1302663) (lf 3375461) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1103483074110750746) (lf 1695823) (lf 1695823)) (node (lf 1630363545429098538) (lf 1044943972181000212) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269787) (lf 12214255627) (lf 1269787) (lf 1269787)) (node (lf 103916265447603) (lf 125356808634426) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976631495) (lf 134702523334712) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 8191237162221244547104) (lf 2023655) (lf 2023655))) (node (node (lf 1318945) (lf 8633913981795782049820) (lf 1318945) (lf 1318945)) (node (lf 855786745484361882) (lf 9150593979034708475980) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 693629114774667272) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 8560181059691454447664) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3260741) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 1053962166686400552) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143173) (lf 1103469879031496716) (lf 15638143173) (lf 15638143173)) (node (lf 61029942616135) (lf 6272640659568023879692) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 3506539) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 8634040095779488186420) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 1103509462792863776) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143398363182) (lf 8560054944608236683286) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 837756402579759250) (lf 15436144742) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93696104730989123407855638) (lf 117661435084876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 1103500669518282826) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 792723699739787300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3422855203) (lf 8265096193911231774748) (lf 3422855203) (lf 3422855203)) (node (lf 105015911309487) (lf 9150593983432754987092) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195727) (lf 747672310303211528) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 8560199085085080240196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 221195) (lf 3539277) (lf 221195) (lf 221195)) (node (lf 32438747488291) (lf 8043591158634331406380) (lf 32438747488291) (lf 32438747488291)) (node (lf 113813212455107) (lf 134700509380628) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076843046387410583718) (lf 7453376395475658784780) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 47830836371475) (lf 3375481) (lf 47830836371475) (lf 47830836371475)) (node (lf 1369155862660497448) (lf 116560447045686) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14430134467) (lf 1103478676869480486) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 6272640667264605274138) (lf 974931) (lf 974931))) (node (node (lf 103914386186381) (lf 1080987063388209163) (lf 103914386186381) (lf 103914386186381)) (node (lf 135802505322647) (lf 119861129461846) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272277) (lf 6272523563778688778248) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 972867685371740196) (lf 3162371) (lf 3162371))) (node (node (lf 55528894275619) (lf 11543085096) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 9150611998930776129622) (lf 13624729795) (lf 13624729795)) (node (lf 6510338129) (lf 891787498379329544) (lf 6510338129) (lf 6510338129)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1080963973643681832) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 9150621013826612281444) (lf 15369674949) (lf 15369674949)) (node (lf 15772459235) (lf 999876089398591500) (lf 15772459235) (lf 15772459235))) (node (node (lf 918828892453707908) (lf 3391835) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131685) (lf 9150593961442522431532) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 1103475377260806166) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15638257893) (lf 747687700647411732) (lf 15638257893) (lf 15638257893))) (node (node (lf 14563860617) (lf 116553870016523) (lf 14563860617) (lf 14563860617)) (node (lf 12282388643) (lf 8855446061760190873654) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 134701986218032) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 6493992592248802672672) (lf 2007221) (lf 2007221))) (node (node (lf 6375858207) (lf 98966515908636) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629402) (lf 131956697071716) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066907) (lf 74774172827656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 891803991053746214) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1008918473160097832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777987) (lf 1103486371437723656) (lf 15503777987) (lf 15503777987)) (node (lf 1603336999258325028) (lf 693631315811188748) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (node (lf 846773498580123812) (lf 126455917625396) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449747535) (lf 1103500666297057306) (lf 7449747535) (lf 7449747535)) (node (lf 15772434602) (lf 122052099571732) (lf 15772434602) (lf 15772434602))) (node (node (lf 85231410240267290920763402) (lf 13691314252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759972) (lf 9150503897146556252218) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1103509464806129726) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 6494001601647080685604) (lf 16577781943) (lf 16577781943))) (node (node (lf 158336117121052) (lf 117658213859356) (lf 158336117121052) (lf 158336117121052)) (node (lf 12685058221) (lf 9150621000632472748108) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 8560009900915381501960) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 8560262124484747264048) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3227975) (lf 1368199) (lf 1368199)) (node (lf 31338833158153) (lf 1080987063388209192) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557845958852) (lf 1103478675124649996) (lf 127557845958852) (lf 127557845958852)) (node (lf 108203214782563847118798886) (lf 747674509326467084) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161207443) (lf 3260783) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 8412724202890844700724) (lf 11879702699) (lf 11879702699)) (node (lf 1513271053890756684) (lf 1103478676735262756) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856913457) (lf 8560262110191096102934) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 981886983952621714) (lf 16107044871) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107957927) (lf 126457528238156) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486510676) (lf 134705744511056) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2007229) (lf 7010591500505180471332) (lf 2007229) (lf 2007229))) (node (node (lf 11208532131) (lf 8265105201110486532124) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 9150621005030519259220) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 765686710825992200) (lf 15101321423) (lf 15101321423)) (node (lf 3244321) (lf 1044943972181082182) (lf 3244321) (lf 3244321)))) (node (node (node (lf 42334217805837) (lf 3260753) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 9150395803058917769260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206375243971) (lf 134701583253524) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243941) (lf 909804097925365772) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256777044238822162438) (lf 3506553) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 131953275027628) (lf 125356540198966) (lf 131953275027628) (lf 131953275027628)) (node (lf 8043744303020015894674) (lf 1103492970520854566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 6494019610548032061466) (lf 679987) (lf 679987))) (node (node (lf 846764701413228684) (lf 819740897712603164) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076626847213796245654) (lf 128657222615126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777877) (lf 7453115184498247565320) (lf 1777877) (lf 1777877)) (node (lf 3252619) (lf 6789194543922755797030) (lf 3252619) (lf 3252619))) (node (node (lf 55528894341157) (lf 1008900880973791272) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 9150639020528540401750) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 972852292208951304) (lf 53332287299617) (lf 53332287299617)) (lf 3457321))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 918833285130780712) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412128261) (lf 9150621008329054142554) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025179297) (lf 738667307118788620) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 117659287601196) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 134703462531092) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500754985) (lf 765696601867108372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 9150503894947532996662) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 134701315375142) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007219) (lf 765696604417376282) (lf 2007219) (lf 2007219))) (node (node (lf 990895282853224588) (lf 1026906483658653724) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 66524279136297) (lf 126458467762266) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040025) (lf 675614712372822024) (lf 2040025) (lf 2040025)) (node (lf 3350935) (lf 7010591501604692099110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1116994970222805032) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311429) (lf 9150666053121420951658) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 6272568601973985820684) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3162463) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 100067638165556) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793849485) (lf 1103490770423824406) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175145189) (lf 1044926379994693652) (lf 16175145189) (lf 16175145189))) (node (node (lf 14564139145) (lf 11543830572) (lf 14564139145) (lf 14564139145)) (node (lf 1482805) (lf 9150639002936354357302) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 1103489673193881656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 6494001599448057430048) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579287) (lf 9150395794262824747036) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276715) (lf 131957099724906) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253801626) (lf 7305586267904576503816) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 8560199070791429079082) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1117009263874179112) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 1103500665089097736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 7231844329804901122060) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456909) (lf 3228009) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 9150503893848021368884) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1103486373048336416) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929839) (lf 6789140491931134230550) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 102815008792731) (lf 14362001419) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 8855446063959214129210) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1103503967650562116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8120901689) (lf 747687703466000420) (lf 8120901689) (lf 8120901689))) (node (node (lf 15100813469) (lf 128653330300956) (lf 15100813469) (lf 15100813469)) (node (lf 34638576148527) (lf 8855401042256591503444) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001951) (lf 7453223270889304653832) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 8560262128882793775160) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188972292462395396) (lf 3195211) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727649128457) (lf 1080990361923141672) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 1103492968776024076) (lf 1663051) (lf 1663051)) (node (lf 135805324288167) (lf 7453250294686092181516) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 46732801122323) (lf 3359091) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 9150639001836842729524) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 1103492970386636836) (lf 5704933395) (lf 5704933395)) (node (lf 7583965233) (lf 6789122479731647971354) (lf 7583965233) (lf 7583965233))) (node (node (lf 18143888187405) (lf 963886874261880839) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802102669479) (lf 119860995244116) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 134705073471582) (lf 136903762043093) (lf 136903762043093)) (node (lf 2015422) (lf 8560118002699601379364) (lf 2015422) (lf 2015422))) (node (node (lf 12013854883) (lf 8486529180390187106332) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 9150566962934502342742) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 7969786148149640167432) (lf 14967038159) (lf 14967038159)) (node (lf 3195173) (lf 1044953867785797712) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3440941) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 1008905279020367912) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565911115702276) (lf 8855464099248444571744) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123709823844512) (lf 828739301008375820) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 112710479093893) (lf 3359063) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 126455380754476) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053962173263995074) (lf 134705073340436) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66528037642281) (lf 738678302235164692) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 100615985488019) (lf 963856091224653852) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 8486466144289054965814) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 1103500667370799146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859795) (lf 792718202181648410) (lf 1859795) (lf 1859795))) (node (node (lf 4228128799) (lf 6715389547731715719196) (lf 4228128799) (lf 4228128799)) (node (lf 12416639157) (lf 125359358771296) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 747672307484491784) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211529) (lf 828753596270444582) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 14630469672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687883331) (lf 1103466580228128776) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876069) (lf 6272586616372495335436) (lf 1876069) (lf 1876069))) (node (node (lf 1302673) (lf 3318163) (lf 1302673) (lf 1302673)) (node (lf 103915728511147) (lf 8633913994989921583156) (lf 103915728511147) (lf 103915728511147)) (node (lf 120960038027404) (lf 134700241633302) (lf 120960038027404) (lf 120960038027404)) (node (lf 1925227) (lf 1044931877552914452) (lf 1925227) (lf 1925227))) (node (node (lf 118759605059720) (lf 963869285364187188) (lf 118759605059720) (lf 118759605059720)) (node (lf 11363446580124630417428) (lf 117660227125306) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881943) (lf 1103500668310323256) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 8560145022098342395936) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579351) (lf 102265050841116) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844221082) (lf 8855401037858544992332) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853205) (lf 6051225685288554807304) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 8560118009296671146032) (lf 3326223) (lf 3326223)))) (node (node (node (lf 882795696314450053) (lf 3178821) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 57727649128487) (lf 1080981565829988392) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638143175) (lf 134699569807372) (lf 15638143175) (lf 15638143175)) (node (lf 1099004218327990436) (lf 6789140486433576091660) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 792721505079361672) (lf 3391851) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449485359) (lf 8265105214304626065460) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 134700912476192) (lf 14966972615) (lf 14966972615)) (node (lf 13503521126143666995246) (lf 6789149499130388987926) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 102815008776339) (lf 15033171979) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 9150639005135377612858) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1103500669249847366) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 7231916400593078714404) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1335331) (lf 8633995046589074866204) (lf 1335331) (lf 1335331)) (node (lf 1432179320012783646) (lf 8412724220483030745172) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12913153249393488019486) (lf 6789149491433807593480) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375389) (lf 1044939574134571070) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122437) (lf 3440973) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 1117024657037197352) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99739700883462732043010058) (lf 1103509461450686476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108013067185963206) (lf 8560081960708442816524) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 10182981046450943836164) (lf 3506547) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1369121227842879528) (lf 8855274924974350483510) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14295916739) (lf 1103509463061299236) (lf 14295916739) (lf 14295916739)) (node (lf 16175136944) (lf 6493992588950267789338) (lf 16175136944) (lf 16175136944))) (node (node (lf 1279039888305586188) (lf 1008923973335646294) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 100617327796375) (lf 128657088397396) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 5682227753418909384712) (lf 16711885015) (lf 16711885015)) (node (lf 991345) (lf 891802891542118436) (lf 991345) (lf 991345))) (node (node (lf 8338730055520019054755) (lf 8855491083462813499420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 9150593984532266614870) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 8560117987306438590472) (lf 53332690018385) (lf 53332690018385)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 12214255656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182403) (lf 9150639026026098540640) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 909804095509004300) (lf 7181492323) (lf 7181492323))) (node (node (lf 918820095555379332) (lf 3277145) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944578930204834) (lf 9150503889449974857772) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388921869) (lf 1103469879702585366) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860028456) (lf 87966299193364) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 12416458903) (lf 1105960) (lf 12416458903) (lf 12416458903)) (node (lf 12148170915) (lf 8855419040162426601526) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269854716100) (lf 1103489672657010736) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2040053) (lf 972862187813601306) (lf 2040053) (lf 2040053))) (node (node (lf 6375596059) (lf 8412490002516081475612) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 909801896485748744) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 828753598283710502) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3309881) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 15704342568) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 1103475376321282056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727339076) (lf 7305604284502109274124) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (node (lf 103915728511141) (lf 119858847760436) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 1103489671180615706) (lf 5436465227) (lf 5436465227)) (node (lf 1630361895557480490) (lf 111056043720724) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 50031738724379) (lf 12483354682) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740197) (lf 128655343566906) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 1103489673596534846) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 8560181050895361425440) (lf 2023639) (lf 2023639))) (node (node (lf 158331889238044) (lf 8855274910680699322396) (lf 158331889238044) (lf 158331889238044)) (node (lf 12685107381) (lf 9150611993433217990732) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 6051252706886319079432) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 909823887121399856) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3342661) (lf 581639) (lf 581639)) (node (lf 31339370061861) (lf 1117012562409111592) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564237449) (lf 1103472078054785036) (lf 14564237449) (lf 14564237449)) (node (lf 61029942616103) (lf 6494001588452941152268) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812127763) (lf 3539307) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 9150548929844295155764) (lf 4228243495) (lf 4228243495)) (node (lf 1513262256791076940) (lf 134700912721952) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 13503516619794991923246) (lf 8560081966206000955414) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 981871590655615122) (lf 15435874315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104703966975552176150) (lf 119860458373196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769429) (lf 134703731294282) (lf 66526963769429) (lf 66526963769429)) (node (lf 9187586568371679461560) (lf 7969786163542802956324) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6644080675) (lf 8412670146501176623132) (lf 6644080675) (lf 6644080675)) (node (lf 105015911309471) (lf 8855464092651374805076) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321435) (lf 7969741112153366380552) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 999906875724660804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 352267) (lf 3178833) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8264952087519248678956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 134700912082964) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108013067185733798) (lf 7969885229540465754124) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 47832447049751) (lf 3408249) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 117659958689846) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 1103483074916057126) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 6789149501329412243482) (lf 974899) (lf 974899))) (node (node (lf 121506572230797) (lf 1117015860944044043) (lf 121506572230797) (lf 121506572230797)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930389) (lf 6493884492663606050824) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 6789167522324991524902) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 954857684640038952) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161600707) (lf 8855473100950141190230) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 891787500392595464) (lf 53332689952801) (lf 53332689952801)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 1116992771199516712) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295801989) (lf 9150639028225121796196) (lf 14295801989) (lf 14295801989)) (node (lf 15369789635) (lf 1044912086343385100) (lf 15369789635) (lf 15369789635))) (node (node (lf 253963) (lf 3440987) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 8855464070661142249516) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 1103478675795738646) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905372803303) (lf 792723697592205332) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14564139159) (lf 117656804573224) (lf 14564139159) (lf 14564139159)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1103500667773452336) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 7231862355198526914592) (lf 2023543) (lf 2023543))) (node (node (lf 10805829787) (lf 7527082315773431414812) (lf 10805829787) (lf 10805829787)) (node (lf 1414162721943142426) (lf 136354743648356) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 6051207670890045292552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 909818389563260966) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1117004865827602472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430101703) (lf 1103489669972656136) (lf 14430101703) (lf 14430101703)) (node (lf 1603338648727093284) (lf 6051252709085342334988) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 128654940913716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 1103472079396962336) (lf 5302214727) (lf 5302214727)) (node (lf 15772237994) (lf 127550328799252) (lf 15772237994) (lf 15772237994))) (node (node (lf 85232590831888008332066826) (lf 13690830859) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098981675520925874) (lf 8412670162993851039802) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804653068439) (lf 1103490773510832196) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 6789149506826970382372) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805829789) (lf 119857237147676) (lf 10805829789) (lf 10805829789)) (node (lf 12685058205) (lf 9150639015030982262860) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 6125057697579801018376) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 8560145035292481929272) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3260743) (lf 1630343) (lf 1630343)) (node (lf 57728185999397) (lf 1117015860944044072) (lf 57728185999397) (lf 57728185999397)) (node (lf 118760544960648) (lf 1103483073171226636) (lf 118760544960648) (lf 118760544960648)) (node (lf 108203214755541699262988326) (lf 7969741114352389636108) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 9150593965840568942644) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1103483074781839396) (lf 1728595) (lf 1728595)) (node (lf 7584211025) (lf 1044917584304865302) (lf 7584211025) (lf 7584211025))) (node (node (lf 1286173) (lf 16107233392) (lf 1286173) (lf 1286173)) (node (lf 101717107957911) (lf 128656551526476) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956297302) (lf 16442572880) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1810621) (lf 7231952429390097743908) (lf 1810621) (lf 1810621))) (node (node (lf 11476967587) (lf 9150548916650155622428) (lf 11476967587) (lf 11476967587)) (node (lf 12819292335) (lf 8855491114249139077204) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 6789194527430081380360) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 8560262136579375169606) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9887652997285959254020) (lf 3293521) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218878664867) (lf 100067101294636) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314784459) (lf 134701985955860) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755045) (lf 972854491232206860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256777044239291965446) (lf 3539321) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1080961229026328720) (lf 126456051843126) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 134701315129382) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 6789167515727921758234) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 990879889489084556) (lf 10469310492) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9076653868811560468630) (lf 131955757547606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 630578719991365640) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 7305703377987562766374) (lf 3260675) (lf 3260675))) (node (node (lf 88253503491431971867082756) (lf 1026915279751708712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 9150666042126304673878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288929) (lf 972852293685411848) (lf 6510288929) (lf 6510288929)) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p42780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8528b3c4430a91430e08d85488f5717b40dd40ab8f5602aa3f7c5830c1d1efe3f780828f6f237c3db47a980a202ac02887a911e61efc86151658dc213628b1c8590f191e0e02880790f06450a8b0c5830c11457e028824d00c544f647488c290bb0fac89b47a581561ea4479885d0f4a24043c6913d228101ae028806aa1a7434c055515d85a2427a433c90310cd456e16e80c080cf014405587a512021e3403380052259456617c80c0a2ab01448aa50d58156435407d515781561e943d4890111e61e3442e915580ca001c21851538ada183a807d00f09b5454602e82df0181452e0ca80752295453e028913ca29b0d3c3fb514b81ae0d3c879514981660c0a8a3c6d909b145160188082a28712dc02883eb086545060288432a27f21dc26c513d800e01923d7c7af015544ee02880faa27304241bd51378d6211ca89ac5f7201944ce3c8887a8efb01443be51318f0610d2897c7a5015544b6850822a91d3241447486fea2570144123803500c544a63c88818a1934324035512780a200dc03250dd8bee136a857c6d906051fde02890dd115e1fdc1148011000a42ba86ec0510f2a1f0c86e50d3a1a608ba423c8df108d449614d82faa247435c3e550b9802e02ac85c8778900f22bc403485391e6214a890c1df0581218e4258862a23f421487d47ef8fde02aa88ec049056a446e0ef82108f4f1e9c05550bb873202ac85d813ca01b02ac26d900d0f494466019805102c201943d980eca22f031c17d51158826402a889d0f5036d431e0ee90c6a223014403f8065221f1e443ce4277873209da886c4e90b8a163a84ac05d2129442e03b827690432414410483b920a20ea884c8df1009441e440884b0f451e8640388af0f41441606382b905f543ae06382b921d5440e16f8238a20320943fec8e50ff94266055909900c9425616f9094913b241444e47ad8f5a02aa442c905110943fe185832ca1fb0c2c1ce50fb86160caa3d9c7b312061e3a3c3c0c30f0d43c609b830b21e1200605590b910011ffe48087fea1f3076432d8230a1ef23cc3f950f58fba1e464798790a1e7014c05590d5020143c61959075073920e64838838902f200440b82f090432084195479b92061e6a877d09b05e143b631c90a78dfe429c45a50eb80920252874c9031001434e86987f2a1bf015486f50cf815602043f7c7a512021e623c3c04301291e0e43180ab0f0e1eba3bbc7ef0fee1ddc3c1878d10c2433a873c7a901551df605587a50f521ddc3be878d10ba433e8678066a1cb02ac21987a921c723cc42e50e18fee22bc43050df83b208aa3c0c0530f014376031800301f1434686880aa902f240c40b50db80a603e286cd0d501551e063c080aaa1af23cc3df50d58f7e434e47987a88f031e043d550d18f5a0bcc40dc7831035433e00384328f7724043dd50cd80a600d4865c063219302ac84cd0990f19431e173805d06c208e2862c8df0f991f060fd8be88f031e043e080f8a18708e41a380f8a15742ac3f750c1832603e285fc9010fdd1f2648187c8a17b077c14c48599202216285dc7c92173240c3d350b78fb206e285ac0ab21321f62859c0af05f542c63e088df0fe942be07c8063215b1eec855c9010f191f6e3ed90a992061eca853c90711cd42960e981ff865200f40ff50a38f061fda467c905119d42863fb80ab0f061eb210dc2e50529084e109801d0435427e0ec8228a13b03640ae509b8156205484cc9010f49425e02e82e7212b077411c5093803e00ac10848318e3610642dd850e8f131e244185075a0ea20e2848c71b0ace1d52847c1e703d21c52846c7170af61a8c3a8508b821a0df2844c13702d1421e196908591ee420e4828820a1031c74189833ea0ff40a4016507d8092085283dc3bb20f520ae483882aa0f71c5c18a8393067d41e635586e8a0ef1c6c27585690b7a144283ac907103d41ce2718506a0e30c24837c22506a523ae47586fe910f23e4443489b9136241c3e7506d8e5a1d9a3c5c78b11361632835c58f073a41a645188b3107d419e4419065920e226a831c0cd05f5418638b86ab0ea1417e060905d8396183a82dc58f111f1bfc44f88f911d5149e2938883120e223a82cd0530e29415e3e9882391f2208a82ac4e90b1d414e01380290c5941461728290a09f0b8c149504d8b6211fc25546498e321922825c4e10a0941260f081df0765411e1d783b3208b077c821c2e5052541060ef82b3052140fe29e853501c5152e1fa854aa07b132c1fa8490a0770bc43f78901102940e61dc83b2a06f24044215035a03e40b42a4503390be40c646f87c08ccb19843328714a05f0edc18a833ca05b1cdc80f502b817200b2814c1e103c61c52813c4cd0921409602f87510e5e1cc422350238b6e12ba810c7090e1e151a80fc1a50bd51d5e3978756914f2404453501d8b6e12ca80dca9507722cea3acc7170eb1406638b872d0ea9405e181901581760732809c0cd0605404626b900f90b2403648088768a97132c24445458a961c2c2a2500b841e081c01650098a6e14a409650078b7e40161e08760a00716fc3b0500183ca0a427ffc8f7116f241445b4ffd8b6e1d827fdc46d0b253fe607081809fef03840ab4ff58e1e1c2c3374bed9fea2f4c2a98bec9feb15542ab8bc69fe713bc278802c9fe3079417182409fdf17147f6c4e90b19) (q (ReplayFast.packedGroup 6 0x314060525b8036084292cc5b10b5144f689e865ca4af012c04b5255891a12441f7901ca4a71e6c42d52518866493e8b18068a49b133c0cf8535246a16740e485eaa49700e4029924901f21eec3cc524982ce01fa923c71d0e32085a922c03704ce01a2921c6230d75427e166909f0f5949062dc8186a47f00dc2198e7da2c6019273ace7d0cb639d291ec5ad0b6e055c00d8096a477010c04b52398bba175c060802102ad48de0d380d902a948d62ce8ff6a4671b6c32a86d0a4631cdc3b3522f8696436a916c5830c19018e0c78062a45706641a790daa453191c21584550b5e1442913c1130a5e04ca912c213077e084c10a8317067d45ee16881d922f5488e01d849b010548863a48694a43f05540ac80e10b45205e14e81d3102d487601a8068a2eb18ac8ba521b8c5a1c5290cc24722b9485e2de8760a42b1ce43b2521387f20fdc38a50bb80ee0b4c85d52118b6e12aa855d0ab045547268e4915ca41f22ac2e7520d91b2227c2c6520b85c2418a904c4e30b19481e8c387ca91df00c4477520583a244ac8558228a4070c4c19e520181aa471a8ffc4cf088d47f625d88b2a3f7016c0d680c0a3f30b8417d51f78e6e17643b451f58062126c8f9c065221e02028f8c79723df220426d51ed897a42628f5c00300c947a624d84d8a3cf187432451e5835a0b848f1c36307c5478622d812ca2db016c8b651df806201928eec2d521cd476e2c48142a3b300d403251d783620f8a8eac78d00d1474e1cc8195027947462b2883189d620c28e7c5fd09ad47361f38430a397212c3fc51c9a15601a28e3c03d065203b28e2c0150865470e16586570dba1b428e0c61d0d8146fe3da879ca37b17f403590f5a1ea06e28ddc30b073546e624d8080a36f00c403451b58fb206da8d9c5fd037146c619b8216a35f03ec85882308eff40c43bf51ada05208528d5c7170ec140ee16586570dba40ec11551a98a4a04028d3c8b3216d469628180eea1bb0a6c86e51a3915e1b4a8d0c34707c5467e1f68446a33b14643298446a33716ec3b051998f0a207a8cbc659232b0f9c2195193817e0f8a8c8c7370ec9463e20d84aa902f0b2440b82788577012406282bb231b05e404a513f916644fa8c5c1b723131f748c3c79100c946163dd90c0a3070e5c1f15181806201fc870879ca2ff1e44035517d8c8e084a8bdc07f0f4209e28b8c16511dd452e81891458f2601928a0c17902f61d821f9c3f307e21c5289dc197116544de03490ad218144be370912d897a136288cc737222317643b250f99056207a870c79100d143760af8094a1a7428c3ca806aa19b4384219438d8e920e323d4c05d0f511efe03987bea04b0154896501780aa434a3c1c4bf0f051dde02b8776920f063486647f380aa1fca13bc07704ed241625d90dc92070b3417a490180f244da42ec07910b923e616b914a91e7015c87c48f181aa4462477c073222123b638b902491d7033480b40f9831a03e2472c18d2275238e25c914091c301cc8a2406980a201a2032c05100c904f603a813c84530154114408380e6020a13cc07704f104fe03a813e828701d40a1443380ae10ca03fc07300fd11c603c84708863015c218443780ae10da21ac057086908b602a822c84630154118422b80aa08aa117c055045d0406029810081f7014c07d40fd80a603f207fc05301fd11be03c846e810301cc040427d80ee09f2239c07908e509ee03b827a828301d40a048df8e2e45c246cc8f911d520be47c882e917323e445c480d920a20323e8c9050fa11dee479877a918f23cc463489591e622523f4c8f30fd11ed647987b491672404897477592021dd2432c90111b121364808864908321344204829909a20a2409c84d10251f5e42687d6914722cc451488b9166222a439c8b310e51f5645987d491a7239446948c591ca2312438c8e510e122ee47288ba8f0b241c3c241db920e076a466c9071199230648388c09097212c47148cb9096232a458c84b1161226642588989103212c44048579096215a457c8af11c1232645788c8906f22bc41b47ed915e1fb2455c8df1155225e46f8896906b237c41a47df91be1f7a3bcc9030ef1214648188508fcf240c3f346ff91e21bfa473c8ef0dfd1f8e47686fe8f0b239c37f41db8fc6076a00bc785002d1dfe3bf80168ef71dec00b47798ef2005a3bac775002d018e0288062a2f30e640ca82d30791457602a915ca183035c02990c0a2ef062c8bb510380ba440a846c72f2119424639890908eaf1c5c3ab464b8e32192a1a0c71d06810d0e38e83428473017411c424180ba090211ec05d047908ee02e823a847f017411f47518e2e1d42288c71b0a21044e02d81128ca31c64328464d8e321932327c7190c9d145e38d85168a271c6c289450f8e36143a28ac71b0a290cfe38e833e868b1c741a2433d8e3a0cf23a9c7170ea51d5638b8754a05f1c748174ff180ba3fc2889c2bb0ec1018e8898062a2ef01d406a8161027945d6314802c9087240442183d0a2e70aa4408c82502ff2394408417d82fe1d7c0be51718ade1cc43a85109859a0bba424c0751091427e42283d2888f017c2234849828609f43e6d1090f99211645788488fe70b5c0ca8399213e0f4c3f988f3108921ae425886a8f8f24043e340f981a603e28b7c029085545b60d080c0a2d700ac215516983ba) (ReplayFast.packedGroup 6 0x507623f86baa7ef024c25953158e6a4fda6d6c1932629362e3b889629ae335c46c58d6b02c636226b8d41d1ae205946d6541d82ce05846b7541b83fa18fa8dfd1bf01dd494600a800524a15066249842aa82f00dc032840d10a21e3aa0ac6130c6d502e2c3940aa4a7494c04054139102504626b877309b1503e895878d044e22caa05c9172816016c02c8393025d502ea0583812031502ea05940d8e660e443aa540b80be016423186a90d4619ec495893312a22554a04830928053b0e2918ec2a47f0f9c91f5409925607ec4a84f7f9e8609647bf5407a0c20c0aa02d1990655379e12182471bcd500e95792bea25344a41785401861207ec30992bf27ff1ca485353fd90a2102a9fdc72d0ec94fe63998752a7ef017c02e8676a7eb0edc3b05003877e400a9f9cdb9049e36ea9f8c25504ce3c9a9f7c2ad05f54fb62d98760a7d73abc6c982551d454fa699d90fea7cf017402d83d906360dfa9f2c24d048e3d329f1c05d00b60c4c1be53e18032008c10b83bd04294cde3ae9336a7bf1e4c42f9154a7bb1ae433753db859640923bbc777045507be387871303dd4f6614c829306364f5e1dc83aea7ab07449e9c2d904554f462de850ea79f135c870d0e110f54f3625b849508de102c42988689e5b19a498d4f2b9e5a093479553cb8c4619ba9e4c4a5278f0fbc24453c5819a0734303812ea78703540b2813ea7831ce43b353bf8b3a05729ded08f04714eee04a809927730eec80153b78b16050a9dac19d05b60f4a3d0c2c90f414ece029819b0f594ec60628171012948be0cc80d3245d4ebe27a93ad87fa1c529d5c59f0a954ea61688230a74f037429c8112a74b15ac30453a3878249029c7c1c1271d4e8646988a0a73f233440f539d8e461dc43b78b9522322dfa318c81f10521e1447f86310e954e6e02e80c0a0b70c3c09b905aa733163c44d816aa72f1cd43b2539589d64e4e39f8714a723185431b46f58dea1bdc99f538f8b72182a9c6c38f25914e2e0d192e6a6db186c9b6538990e622f29c3c61d270b0a0c35e52a9904622e4954832ca7070c641a153818d8a185c359537f88261084016516f803645ba9bec57925554dee025809ca6f33ddc7c686b11f2d4dde1c382251f294dd630a93738c724abe95788bea6e3161c3ac536f8afe1d52855d0ab00d14db634e8648a6d71cd43b34f5f917220f27a0cf5f1d920d347a0536985d20aaa9b3c72d26cb161c3aa53638b0a1d529b0c40526bf239c9aec88b0a094d6e2368feea6b316fc2574e93844a3bda744ce931d12058c70753578aea143a9aac63926a722ec412535186120cb29a7c73b22cd158e2da8563252d4d36261934b8daa22bc3d64e339d1e058c7034e239c4638b41a78e32a69307e49a3c6150c714d163458638a68711b42c653418c2a09cc23686b6a67f141c99ec32d267720a444653398b861da299bd24705854cd645d8636a66707e495f533189321422997c4f30b514cb60188065221e2382995c7310ea939260b28e48a6531cc42b98754a64f0b8c0f2823aa15b42b486d532585be0bea991c2df26354c86025809883d707ac0f68714a63f1c540f683b2a63b01dc16487aca637077411d531980aa07443ba53178cb610d298ac0d721a94c4e03c84c111654c461338de91f294c3e16b819d21cd3f6629c83f7088d3cd62f785ce9e673ccc2f785fd1e693cce7ec85f71e654c3606382b101314c2e0d483ab02a94b6606692d8a6130334983c1a501814c1616e82ad2607077c1484f8583464bd26f4d3031bd209447c2530384ca092c1318dd8a50f13cc94353018c2a18f297fc497092a384a97ece7d08610d660628e1886a30d4437b8358a5f71ac440b52f98062125c04047a1853e1e8272ac2c90596395297bc84b10111e8603f87a1221504f60c980d702794bd617083e2a5e7219436952f1a26613628b8c03122e14bbe8c3879ca5db17b426b52eba21e01fa8d2c03f23494ba635886d2a5cf0b9406052e58d7a40f23d9c5030f660192971c0df075217840ae52e181a6035c70152df85c203023d9c7b301dd4b7606f815ca5b71de43c752d98346030296bc03300c9435602990d4a247064c09e912301f54b56026802ca5a71cf438a52d181160b02967c4c70caa10ca966c6e105e94b2e0d380d9022543660c690d901fd4b2618992c7877e0cfa962c1a907564b0e17283e2a5830eac8284305818e026217ec30501620bf295fc6130c714af627085510a0d43b630990eca57716d43b052b98b6a143a95bc7330d4a1d4a95ac4f30b494ace276850ea5630c24957c82906554ab6388864ea55716bc2768510a5531bec31b52a7910a22dc31b86f90a094a962768514a547082c1a152a18d4e192294fc73f06f54a7620e929b89d6144a94cc41d0a2d4a5e2758510a52b0c4c1a05293a0ea43fa948c73f021a0dea947c28920714a3630e86baa51716c423f85a2a51316cc943c14d0b494a1620e8648a507188430f802ca50313b42d1515985ee456293fc3b90ec149f63808764838307240e080c0a4f715e430452798e161d9293bc0e902d949d61d18760a4e7175c3b2527185121af2937c289075949b643888a0a4d70c2c1cf526983be0a4a24fc07900e6135424f52678ec60eba932c6150d6d498e2718592a4c3015443090e32146439c006822aa4bf01e426188b2a4bb))) (q (ReplayFast.packedGroup 6 0x54c42a6807b125625444b1890b12b224cc4a089450c2a49dc184872509c21f544735537877252ac1ee81570eca1c341d954aba9561da2a9ac55313b954ce81c83ad0352055aa98c0190046085c16152d1a2b24b440605511815e5442a97c7370e2954b639d8678aa570e141c48a1caa23055c059950780521242212c5bb084a1452798cf312a22541a834d069073d2f4e5e987730ede2f525e9cbd30ee22f8aa88d51107724fec3b287011ffa54a67998b68aa4b5494a93c7710ede2e52a92cbab0ee62e5aa88c3b92a220ee4138846727f64e5c3b287010e3e1cdc39c8ffd29fb53f43b88afb16ee2e4c5c8830909c2185ca7654fd97522e345d28b9717022c1427194fcaa234feca889523958654863b88ab8aa3f007c10b551d870a2bf205cc0250171546e27a802caa331bf41955517837e030205cc0b9092154561fe8490aa270f64a855511a4fa3ff2a87d1590dd954363988542aa171ce43b65509911622f2a83c76b05ca0a6401584912a0b02f44c6550388364db2a80c4010c9153fe0d380d902ad53f67f783090c2e223a196c8f72106221419686fd0a0d53ee0ab93d6a9f34ebc24854f7805a0c8ca7ac4f70e29419e271926320ce1412a78c7010ec13cc6a788f30a9e70b949c754f18b620f04a77d27d0ec141d6935907521f553b646c88d10d6d53ae39390a6a9d303a495e54e795721dcc5604f319e6216c493c85a4a9cb1a8c33854e397261dcc5d354e18b4a1c1493f54df870a4d42a6ec82926a1536e21394d9841a193aa6bc6a708361182a6ac9f301d22f8aa69c19f0181534620d864ea1b3014c86c54cf870a2c02a65c12d08ae04a2a1bd4370a153cce3b88b729e633ccc23b94cb1e6153360f282e30531532e05880af0532009c0aa54c98e5a1da2798cf310ed53f5e0cf81cc9e6716c41dc83ab298d3af675e85ef0bfa334a798c2e5261606a401080c09d371c643b04e978a9e3a5c2f785fd1e66140c74d4e979d2e3f5c2f98f3095af155c2a88ad69d7b33442fb8d609d2f140c75e85f31d2d531e3b087010ed1524633e9402a62301849885229809a48a2913c1af244d42ee0ca90baa7e300fca4853cd87d24f32795d3f11e554dde3439376a61f01549874f3589763cd2971c1b125c548ce2639232a47306ac91c503b849e40eaa62c0cd039950f606a943ca7cb09449f2544380aa510a9dbc197276d4e5638d9394a62f131c98b52d985c24b62891c0d7224548f62dc923ca49300e4924427785a609daa61c4c31201217625f885c91e70b5447953578b6a4d5aa3bc5af28ed52360f3948ca8f70134a3d5449896e5122a2cc1ab28b1511601c9444a7ef16fc9fb54c18cfa4afa943c5b3250d03e602980f8a97f196c4ab5497862a525a91dc1ab2475519e3319466a0830b948205235835648d2800c2e3200152f60248218a977123424584ed07de1452a5cc0bf091552de1d585a4a96b196c3bb54b3a1c22412a58c14d295f169438983b2a95b01d403b926a9b8f52b46e3824d1ea552b612182471bc552862c394a0a9571c341d654a983fa0aa2a53c5750c1d51de0a69476a94b077411c54a38b0252863549428a93f0c6c1bc534583f64d12a4ec5650a1d526e1e293c0a93315c42a25497876e0eb2999c6812665525616f823ea92722dc3fd54918a0603c2a47c0270036085a8abd1570002003c97e518d818a4632a46c35d047949460ee823c845b4944116548b8c3a192aa44c315076e0eba884c29d22111dde9288776a90f07441228228a75307649d454518e6e13cc2f08542a56b178495a4eeb880a4c02724d4511c923baaa42c5b50a21520e066860ca9031cf430d866ea8ff032c181547d87660ab482353bf97ba10145de523b81c24efa4cbc5fd09b52656061923a9327264c4cb8405132951ee156864728f3077c10a547789da1692a3ac71507e651ce313802ca8930fa424a846ea09f079482751e383520eac17291e29eff3dfc1269448931b48541f149878c5211f435d497992f2261c4c681fb132d261e0fb81f9134125e64bc898703fa25eaa38c5b9200951be02d837706de423c38a83fd005951b6339866f06ee1cec089546ba8d62da42a98b96a8d715442aa8b72a8d30a2415e54678e121c0c387908f28cb0b7c11d500d859a1b9480650b9809602524b7c07501ae064c85c496d92de25b42aa896892df155c2a9896ea7a7196c9e954638b7e061aa30c171012d517e2ec9396a8bb138c282542b83a250aaa2dc5890bd551662cf8156a0830e8482054578422193aa2ad10b100e4c72a29c3472589246e42586d49227236c36a4909923624240748912a8a3059c0b08e3a8b9f14942e7944f8336513629280faa89716c42575449848e3d42a23c05f0032008c9238ce4a88b059c040544380ee07643bc54418e7e0dfaa1fc5bd252d50f601c816501dd50ee07787b50f9550e616582d11bb536766c7865b1b39483e907885ea86f223441483328b9f1f1445885cea86b4e743a554338cb64f52a18c1d9204950be0fe8333285b4d4c31f50df85a2437a902c247240950ae12193daa8531cb43a85427831a06ea6bfcdf9093235fa9f3c73927cd43d687a912aa84b1e1447a54238e6a19e23fec85f21c640c4873800b01f509b641287fd04d9508630d864aa0071c74801541f85ae453233bd083066519ce33b87090ce5) (q (ReplayFast.packedGroup 6 0x3d0645c8f410c7955e67ff874aaa87186c34c864895cb02e42d78ae4a9df1cec38a4f41880214524c8d355066521d62be851082df16bc276804d0a2902e60b780b916dd05be9fd80b910ea05bc9cb951316e62db457a83850c2e0c24a5b872516ce119c3b2876b0e6e0f145b284e911ce1bfc3c288a30f1223d42c683550a3e1d2a485c31b076905be55980b990ea02e40b787192ad2242c93f848d091e02f43b293fb0dda00a41fe83ef0e1a193c15695432a8d05be9fd80b92a2626444858f410b6e182c30481b50a9e53bc1dd8abf17522a445cd89c7299e07f40b754058e1a0ed24c8c0b92a264e5c43a87650e6e26429d8c30928093d0605c95469323123405e848f0052044c05f802b04820fbc00f8395042e2afc5cd8a3716022d7c0fd8f40817321d405c93fb13221c64ab483b9121649fc246848f0b7202f43b286ed00520ff41f7870d02ae51f4327499190ea02e44c885b71216182caa893b0aad74e449aed35d1179264643a848d13225542aa1c75f0b72055c1d954fd89c22f9a4c8c875091a544c9cb80bf091e00ac12087650e021c3405c9119005202f423383b924fe1ba42dc867b02ae0e5481c82711322550ca7e861524ca234445c93910c7210140fd8a28a9fb2e6457e8a3313865474a7e5543973e185493288d111724e4431c840503f628faa7ec0e9044a3a924c8cac315762ad455884e10aa655aa05cc87529fa55a448594fd10ea02e42478991005600a4aa15577870219ec9b8551183fa07ec4fa54fd90ea53f4485955109220fbc01580b90ed61d941ed83dd0e1a1c0414980c12772544437683b3018e1d7c259490b8772242ca7755758ee2154c5bb55738ee22e3aa7ec875091a4feca91848f0056007c23394fd0dd955c60bb82c2a9fb544c3b287370e3e1c0438693fb016602fc9cb82fb077249fc2e082172ae20b0c13894fcaae30ee40bb82b107653d062028f40aadf08e433c54f387060caa485c5bf12154ec605c849124aa007c062918d27764ec404a8707076653cc1d7556d880a4a9aab5c4050a0a222445d887111a63bac250926503e201ec13882c2aad343e4aa88490aacf02cc05f82faaacb1c04381866eaac716dc304555b84e2499299ed33d0a1555564648860aa9313843c254df81d254e4980495992b222f2a1bc15107ba16949c4c70b0ed121d643a85b115c949d640f861715cf0c24394878495cb1dac3b2870b0e0249d42d24ae186120caa56ac711208d2b162d08714951f13cc53cc73f021a151a0b7c0e9066650dc41384010faa12cc03d816e8ea70e443a948d58d421ba243ac8d5132221d453c8b6f2a262dac5428af503fa0c24547882506560e0c5154a8f8c2a22eca5b863894f323544c888751565264687c956090eb235453c8875151e271c53c951313224fec4e54991938626444dc955b13512a3e4ce8a798b660eeca774875a72e23542338a7910ea2d7c5488b9b174210140fe807d0c2612849c4863c90eb235453c80e92a264b442338875151e2b542028ac5104a222428585090a9e1bf42709451066207f45434ad5a7f62d8a562c8bb2ac52a3e23388d52a2629e443a93fb173d21d607493972a9216b4562861515aa101443a807d151e29fc33f94df26a64e4256acb5d15e62a0c33f94df03fa4d52562c0e915fa2a345ad8b9906121c94a6f807d0c2e207c41387850faa555253cd39708ce55945628a7915c22b94202807d0c26128443788b9110e18dc33d867f15ce50a446f854f20962b52ab2c46715762ac42028a7100fa128443788b92ac752dc9c85561aaa2122aaafc049013955762c39060aab707f41848385255e3baaaacc309070a0caa9d6c3fb2759555e35286e893fb07ec4fe487581d212844378875110e1f5c2849555a4ee137c09a85a4aaa71cf43374be98aa6155c5f450f98056007c87c5551817e02cca2b554f80fa1282aa0c7050ec130362fb8c0ca8af0bec37650f987fa0fbca2b4f318d4e192a46ad3fb07722354799954116d123561dc88d51e625504aa34f3187723cc4a559513078a5504a9190f92a9b272caa5c771138143e69cb80e92a922c145d283090e5228ec112838306a643e49a8554981d21dc457d8b9106121c94a6f8617103e1e14270919116ed54e645e88bf1052222ca9c8330aa8316b4a7755398dfa1422a5bc67b0dd12566445850a91ab23549fd94b72a5123569fd88d50e3254e4aa388d50e3254e4aa08f3108ce09c4a91951312b2272c0748ba5160a185c35b88d110464d449cfc383147525663b88b9113822bec30b80e929be4e7c35b48d584e225647988467272e544ca5b88d52a8f2ea4954c77117252356a9192a916c6235407489ca91ab2e5c5cf9265080a234446a888710e6142ca63c5fb093952de1dc85ad2a72531c38294b6a5531dc4a918b8f13822bec5c88b5924ca101407483850cfe4aa44685545871228daaa1c6a726fe192432883fd041a00b2aa0d53b2a7f0ab4376553d871228a2a9dc61b0d32192aa9cc5ad24fd54de27d81530b4954c60fd92bea9bb03a4a6e54e1982215445fa54b1880a412aa57c73b0cdd4b461fa84cb09153cc62d9814d29c125661dc85b11e6252c4485cf3112160ee4a7786e92a6e129c16186a7291d242e79885b124fe1c641dc8707075a1c04a5781510b4204d48d5847707b60f64968805b00be) (ReplayFast.packedGroup 6 0xc2439586ff2c2f20a49cf832aabc32b94799546b95ca0eec38e83152bc2585c9dc8b6917262ddca35960eac3722dcb0cd607268d585eaf083150e3a2b941dd8f330ee24ee45c68b8117522d8ca359066ac2b4cec2845613abda4c02ae2d5c5103d49b623692ae96af54247754ae595ca2d5c1908b8e96af0c84572877320f22e72572d26d250e41ecb008b5715ca2e4c83b861515162d6455c8b6915f62e0c0fe840506123bac9b988bd0a9e222ca2e526d8e2e0eec90b926cac1315fca145577a6a64c02936cb57172641ec5ab8ae515162ae45bb8b6915f607f493653738e5a50a43aa867b07024dca936c3090c2a138439586ff0fc620a445d832b2aee4d1a5abc7170776485c5ab449da4da1272957c72b09d258225abd07b2c265854b00872d15ca585c2b994290eaa19ec1c094e30ee62d5c27192af080a11b456a93910be21e2e3c588b4a55f55745b04b5796ae2be455b89fb1dd60c2495756178e5a585ca71d55d29c5585e30a96170e5a1dccaae858715262d845bf94e7285207f42a8867b2bd1585e5ab8af916ea2adc20283090aa21cacaf2535d880a13849ae8eeaac2b1cb43b9955d16e1584e38b96118b660eec3b0560f9706419c5ac49fb83f627eab06c567252d582e35188deac13223c7f7560783e20d0a2b7c7310ade4182b02c6150d694c7e98f9042ac0707f49ba5493a92609bab00c717277157fe30b87290d8a1976112865cabfb1064ac855fb8bce10fc2a255f9899a17aaafbd3a10d6557d601584fcabe71424a849390ab17562cae555f188da1272af7c1fd15c1419e236840528ba419c444813511a6556c1d955eda0ca22d2af5d213088d57a6202945d2bc7542431f4ad5880a55aa190d4a115aa578ca92894d06414cfe18484e3267d579e0248210ab2700acac955e589c24d7aaf1d5e329422b52af1d07b1b160c84a9255e187760c540a695dfa08e0d0aaeec5c327f5576e35488deab4b48c42f5876aab331cd4337511589ea54ba190c6a707760c54acc95a506424a8488a864aabb31334246511582924452aebc4f50e295756854885aab8b41942c755b9a0ca5722accc20f0685562e44f888728b953ce18481f729e555a60258184aa874dfc324442188421932572c3d915c9531e54582ed14612b5656a85b307763a6a7e2c4cd09152b56a918ad5171a1dc45c14ad5ab123f14ae38b972b320eec799952516c6551c6c58b0509c61a9c190846d061204d47fd88a110e22b5420094c720cd2b56aa195d50e522e92190c6a72b8a2b54190832326fd3f16ac587470e8a1dc4aa395c72b1254945ac86a72ad211b41ca8fc4ab17551cae395892bae138c3b883bb2a4a2becac58b590d4e0c24392846d2baa1004adc55d78ee256645b455d595aa192409a86112ba7223c7fd506f821a41baacdc1df2b35574630d864ca95f110ca5755cf8e1a1d9aae6c5c30ec956e61dd945d20ce22344458135105223f4adc832b0e9607c433d864aab97138c2c75441821a5102ae4c4e31ff5571e1ec93c0ab8b56e4823864aa5a71c6430d92d2ab4b188430f95a4a50f178494355c3882a193aae0c7250e422bfaadfcaa7070e2812213c5bf011e109c25955bd85da0a92addc3090e4a0d4aadcc7110c42410aadbd5b5273f4e7c58255b587120e1450b55b3871228aaad8d58b172d564e01384fd2b2556bead083ac9ff33fe427e55ad891a56ae26693faab5356841d755a789d654baad2c3bb2b4200b40a49042ab4702cc2f555a186420c8c016559f8e4a1c8c57b559d878a1da2acdc2dd052556661dd85bd1d352c363918725161941be18d83d90e7241bc1bf5597817e17aaacac0ef0fb606e2ac9c7190642188438a55918b7a15f428b558f83ee0caaac6c1351ff52b563248ad50ca1562e1c28afaab131c649dc5587a0520842572c73306360eec1d6904f15c9561618d83d9075d560e18d83d90759543639a9474a4f30fbc24748d189d623427a0c80d11ed20be05c927b27f6551c9fd882e95cb0e44a4f49fd83fa27f2468c5672a1920be05c927b2a462b947a0848f0eca1c3441783ef07f602e4abe848f091a0fbc1fe8029017a119c0ab927920721ba437682710cf60ab43278b9f0c2a499446888b90c7207ec51d527987de0fec015958520853d06a91927915ca20bc05c871b0b761d8493f9569171a119c5cf8615072e2e5c80d81fd1e82227c3b28fef0e6e2e02abfc6270e2920be05c882f24f6548a837d04f0759410e1d99043075d20be57280b9105e41bc24783fb07de49ecaa5957d8b7a1452544ca8b15123fbc54349fb83fa27ea837c0b92afa20bc38d93b92a9520be57280b908ce057cabf9583091a123c05e927b0052055cac393972a261d943b5870d0e3e0f1481c827124ca1dc44688b9115f628c44178309070a41baac3cae52b06123c014815f091a02f40ab83ef07f600ac05c80bf05261d9438683b32b0b1d7c28a5583817255f405c85bb2afe185438d93972a2649fc3b88b9115162bec33f81fd06120e149b9557f82be2b9405c957f091a123c05e802907fa0fbc0ab9583077249ec3b286ed0e1a51f43279572a4f716d493d5583aafe123c014815f091a02f40ab802b017e02e414987652ad21c341d9875f24f655caabfc0b90e3616ec93f957eab031c441d6557f817255f4ab49572aafb16ec93d557b83f6)))) (q (q (ReplayFast.packedGroup 6 0xc97e4dad80ea36b283fc04520fd5b66b538320ad9b16b4b6656d781d243fab6ac3bd0ec15b4e0898319067d5b462ef860aad9f15e4a4256cd8bae182ab65c6bd200219e2b64d6a505fd53d6b3794f4ad8f04141be56c58e161c3407156b3ab4200b40a484f72d655b0e0618098ad8356c455c56bf8e221c241bd56bd8f921e3a33ac73d0ce95aee31082050c955ae61e096b78b7e3a6ab5ac6211e615ace08380e2abaf1cfcaeb5683841e5a0aa9ed53d15615ac6108966583ba5992b57cab7071228bab56d6a50dd95aae13982a4ad53554424656a7877656fab29c1b1075d4e4eb3793928297052cb29539389e64e4a87cd0f909155a9616e86bcad470b7414856778c3a192cb3b804d0c9142ce05d90b2ad4351745c151b9807646e2b4fc1df052d5a7618a833ead3706a40ae525b804e496ab4cc3ef00592f46521822517a15a5e07d800b11655a5606980faad270b9414c56918d6209e2b47c3fb0911546e02d81ad01ba546c089568d8af2145ab1cc7130e2258e2b41c3bf2d054a7e0869665253e5a2e173823aad1305c409954fd86fe0e520a2c145030206840714b0d961a53f45e656878cb648fab42c0c70de15a0eb39833ea7cb1cf4b3787149bbf377c6e193e51e7d5a0655a967f871228b2ad9d5b3156559f60fb826aacf707dc87d5679a44e04a2a7ac73f29e959de30e86c12236192ab3ac1750ec159ce18b8319005959be18e966eace30e54b35c10502555976279965c9bbf59ac6ef566f863e00b2b36d38306860c5c0165657acae2ae2b35c2590486373a7d7cdef1f5e09347ca56698e7e13dc18f8714accf061c0c281bf02b9599639f908aa6b3024c9ac5663838e18326efcf7d27ca377ab30c3250e29455e02b91569bd337a4134826504a63732b2fc0e10e29545e0e29516aca359447be82551bbd12c62df84b08ea71ccc3a9565d8b66168a576c30b06122bb2b2dc963122e1a1c4aa565981b61522b2bcb97071228c2b2aca5f044a30529d1c1c10182021c9d1565389f61692b28c24f04ce373a9cfd5b5273d593e30e9270a73f4e7c56155bf8b721d82adad5b52b7d59363b78bec804b0064012805900be10ac22f502385ba0bfa23ad02324aa11d4813564ba59604aab24c43b08c550b6a16832aac8f220426c56458ede2e9ab1fc2712c7d590e0a685a8ac830a8c8c05613ac263feab1fc4670d6d58f60fe81fb140558ee304860f0bba0702b1cc3ff2b4158de47b874a97cb138c2708be49493138452456358612580ab19c3d926d553be2b594eeac631dbc549562f8d1a28e2b16c4e309c22dd2b15c76f16e158a61e291f6ac4f0c84abbc5b92aed58962c28750ac4707ec4fb53a58bb216e49d256218b061192b0fc72f0b021a8c3a856178b02183aa60d0a72981051e1dd83dd028e0ebaaf0c5b90b0256360e3860eaaef071c3f754778bba1d92586c4e309d22f22572c3db0ecd12762de8510864312741908b0d15ca55cc60853b1a7423fea83ec1df20f92c363b88b0ca63f15545e24b0d961a1276572849d2a8d49b6abb832a893b563498f9477093a18549368ae527614c7e98f83152c41563693695e0a8ef51dc24e526da4da2b94aa3526d8ee2127483b849d0c2a4c7c18d8707060e2b945c08b0527722d8ca3b926d171951de98f87130b7a0eeca3b814d0b52178c2de8515030a1294a5d531f95ca551c24e931f2b1a585c57286152c3e4ec654581fd20ee2e0cae38b7709d24ec2b0fd6172bc151ce31294728c631c94318558d95ca551c24e958d15ca587ca9187450a9e18542de871b2c2e0eec1a192ab0a2207c426f8639116a41941dd9047026a2e0c9dc8ffb16b1587e30a958d15ca548cb0b83bb068607c419f83812b8e2bec51887250d1a55e431c558dac2e2b9456f961715ca0eec24e8343208e0534600813503e21c6c60b907717de13a4ac688b520ca3fec9dc8bb4ab1b563498056178ee2127483b95c715ca585cb0f95472c42127438d8ae50c2a4ee45c08b0516c60c24936562195ca548ab0fc49d15ca2e3498fc14d07760ebc38d84ed28ee1d8c98f56178ee2585a94bc565252d585e572954715ca0eec1a19047029a051c09a81f1067e1c7430a8b8d27722d8c2368a3b2c2e18e445a9065221a16445c085c32321585e33d8681174a4e5c9b590c70ce6110c26785eaab1b1004ac85549aa9222d2a77c44308b941be27a862529dd127624e83212ae61274586c32115ca2e7a24ec49d15161274ac6961f2c2e2c349438ae50776551ca918615170607f4271906f27632becad8872527615636b0f9617161a4a1c24e958cac1f441c26b558d862a1c7457283bb2a8e18549dc8b8316b2583c27184050e8a18dc45a834320ca5634823561f893a2da2b0bc49d2bc32b945cb449d8ee22c3424e923098171dcc605449d95ca2a545728b0d2bc212743b983d915862ea45828bab03fa0c24a5b93472c2e22faadcd0652b9512763b8849ca0cf56e445a45f18bce1d9224ec3150e3a4a1c57283bb2a8e2e349dc84e316c6419c23684050be217ec24e858ca8ab0b24a2a561d8dc20b3c877463186120e143c2935f0c6223d419586350e9551ae33f868d14b52c36572946b2c3a551c5b495230c2a571cad88b97161a2a2c5bb8afb03fa13849d8561da8d62b94af095470ee2548c30a8b81152a13840fe95c7160a) (q (ReplayFast.packedGroup 6 0x1dfe4ee877f1a66046c65692fd0f8a2264bf1477f8e3a1c640228217039e114c22c877f0236349c6968d290bfa12e42ad91cd10b222423bfc54f0e021c6c382854912ce25ac5e185fd1a863534654803f07ce034c3bf8e90802f1c6438e8cc519aa32fc08d8045192e333c10b805301a6073c0ef8cc300ee114c6658459199200fcb9183e7002d5fde2a797f58eb6183abf9c7190e361c745e78a4303f62b2abf8d1632e3d5fbe30990a7a14e18dabf6d62b16e55fae16c82cb1a455fa60e897e7859608aabf2c08b05895f7e2a78ebd2fbe333abf1c55b0ee21572bf0c859109d5f7e2f985fd1ab55f76252842a93c31c6438b89e113d55f6e26684a52ad15f66bec9516a4a75c7c24b9252afb31d743ad81850e02167c5729666afaf5c7c1f283ef086212e46a955698eb61c643ae871b07de4f1c215859f2ad15f56625844b187d5f4e0cc9694afa31c5ca9257cf9a66112c69357cd8e0a176453c57cb822e151abe4d517018206acbc657c78e021c140d281a10a8d5f1638087050216151c0d2812a93c31c6438d89d70aae2782be1c7010e0a016c02f854893bb19ec38c871713ba5f0c5288a4d0d121ba452757c38cf61c6438b97c317ea1a2c3748bfeaf8719ec38c868f0d1a1ba45f949dd8cf61ba433d87190e061c0438b89dd14cd5c4e170876693bb110c3374969807e5c4a497c71b0e3a277456780e91785243e38d871d12d2243c074892eaf831c6c38e8b652f7f2ad407489bcaf7b0c2c139839eaf770a2414782148cbb1ca432e567da92a1baa880d1012cf95ee604382c4af6f1c6c1e09216af6b07ec1c1830926e95ece33c97af06d61c52bd8c2e7212e40bc1f157af85ce4ef2bd6c3fb0b361242bd5d5cd0f155ea614290388a4f1014293450f84165082211c5bb0846143aa7ad4f500591a6634c86e8af4f1cdc2f48768af4b133492156538356594abd1c7350ce15e86112830f06a55e7e38c91409b4f014402980571b4d5e7613386e52ed55e6e275873f021a1522bccc71b0b5e1d82acac0d3031a5652bcbc5ad0b72055abcac75f05815b0e02196c28f17138c30a84050c6e11b43c54527a0961384293579389d24d0a562cac5076552d614483b1075a1c4406f94590d813b9e31186bc95c752d457181651dcd5e4640c82eea93b13aca4e578d8eba1d6c0c054b582ce2b8a774c16702c238b274cc1dd06e20b9c11c4e95898e52d2748c52325f93a360c787ae9c8f16ec28b4cb19c8e32c40b38c529c8f05940b08c549c6b38d40b281611c8d38d671a81671dd139167228e089d17386c74681631d313a1674581631d29391674281631d21306e7098e091c2a131c0e883e721992b8e72281611c61299e530978d14ca29bc33e8a689407299450a81fd1405298e0fb81f915c5298660d8a6714c61a0c5304a678cfe1a245334c1b8d0e1a343478c1aaf1f0114ac3578daf1a30843428c1caf1b1a043458c24af1709347315789806a5dd2bc3c26700d55e16018807eaf07035c07d578183d60a42bbfc4cd0b3e4f1abbec1a90756487abbdc4cd278d5de62c48156aeef07ac828577584b201a2bb9c3eb097e10cabb8d18903755dbe06e8112a94f16d4a53576d83560552717c07700ea38ba84dc2cf21364b32bb5c2c905e95da642b87a2aecf01143248216ada7046c08996d3291d5d964d58985044a278abb1c1e505c608e2bb0c0cb05be0c0abafc4cb07ea111abaed26108665d6e007801520495d661f78fc4aeaf132436b57558cfe197aba9c3572e86014c3bf575188fe4962ba7c5ad0bae16922eac5d50c115d360749350a25344a40344219809a45ac10c574b896e1362ba4c5670ea15cd61db8342accb0e3c18996652e695d1e2be8512ae8b1c3c2d285a907fa3f12ba1c35306ae066407d5741899a1222b9fc7130e1a151ab9ec6230ce15cee13891baae73121c2d1573789ee1522b9ac38f253d59762f0965cae67196c32b8fc0ae630a341408320ae5f067c0aa50dda3a6437413b401790c6005ab96c05121955cae847823cae530844b4e9050a40f00cc06a8161240e04faa46d48d088e57ac015836704795c9e0cd851f2d295c9626291ccae4712e429191ccae430324307571f897e0fac218571d81aa062c09f41ed852a0a440f686baae3717ccb8cc19103715c5e06c94588f6700cc3d95715832603ea8d4c19b23515c4e1f397118a06102ab87c61d0d79362eb728d8aae1b15fc80c570bae0e43fab84d3512e0f4cec95e5705878a4ce2b76c2472dd95c0e0fd926cae0307eca4856ff81f200cc8a552898c4649c24b6c54f093a25b2933c70d0e16053494483bb24cd5bf63968962adf705341dd83aeadf3131c0e890cca21b04dc88656f78b7a21d2b7ac57d25555bce20e92a0ade319fc95f56ef86161e12b76c03526324752b75c3070f095ba696d8068a7f31aac9fc56e78e82362a937c3b924dd5b961c09366adc7165435d5581a4e20a24ac053158d424c52b70c41d26d95b7e10b82152dbb0ef4189838f067d4f7e25c93dea59b0b3c96644b1812612c2b6dc3bf0689585e2db9616ac8716ccb214d8b9b162532a34c3b928d1052e2d9814aad3b0edcb4e52b38b5e4aca9b1c73307224d8aa07c055281d4f160d193c4a69b01e49a6509f831e427a3fec0530ff9433632d90cd27a54bf60c6969491cb4f7c81888e50026) (ReplayFast.packedGroup 6 0x934753580381be0552770cee1049e363ac00ca052a2228ca94ac4a30b2a5dea745c38f2529141e27085530a0d39267248e8aa93b1074a4e57ff8b6a15d494c55f788da57dc2c656ab85a61e02770c25504ce3a8a747c72f0ea13a0e38687110cdd38ce7198e829c7f38fc77081651d1d59eeb3d88112d5539060b28e40affb381c31a8e12aff70f6448557f982c606e2bfbd0e308654f2e39a93ca84db09b419757e38ebe5f7e20d86a70966194487586f0afb300ac0148324aaff1cd4abf576d805213e492c976d0b45536621494d8a8d30a241dc94692faf0b0c0638096af9b17848c840178aaa005ab3fc77116ed454e3b8876f163929de8a9967f071229dcace8a2caf8f1dbc5bf57c18ee22beab3fca770e2e2e04acec3810e2e1c749cf8ca5821a3292948cd17089634628a9c71d156a29dc38b871d0eb6454ca91508b880a4e42652c57102592f0e4878cab25fa33425d6c4790d7529e6069819b01f5281e2028a0694ef1c5c53b8a7915bb59fc5c04a798e3a2ad253bc57112e71c0438b871d0e0e0e049cf908b00ba5f344b949dd994e25b691f8ca492d71c043b3490f8a9e005c56e890f12da25ac4b9c9732f8e0e0438b871d273e073408680c9025d25ce1c087010e0e1c5c38e8705038a4e7c0869291211629e42a482e7099e5f224b6c90f15ba27742a787010e0a1dfc5d6812f1a6629dc22985031a5a15245e1490f95ba153c38b87052f86243c4b68972975b1dfc00b854f0e021c145d6896b2f8e152421f97c0941f1c5c38d871d141d2eb656e87170e361c745d697d7141f283c5644bad8efe153c3808705175a25acabac43f0a9125ae56e896b0e2e2e0456e957492d71c5c38d896a975b005c3808bad034a55a60d18768975b5f5cace801702422eb401980650f1a1eecab4844b2fb155a601980650f1a1eec42c959d0efe1c6438b97df2ad2329c25c84350ca65f3aab4c7170e3a034cab457df8efe2b7400b8d4d19525c7c069944f2e2a354c6ad8cbb2fb7167c80f57d98efe2b7438b871b12d61c5c38e850301ce55a46524bc38e362f0a5d6c75b0e363114bec8c292fb630fc259850309362eb2bedcc4515ba005c38c875d0e3a17ec3e0892f1866545c109804d042e09fc16057d9988a1dfc6168add002e031492e82c72fb2112c62084b91b5a30bc0b88fd6afb3311456e871b187e140c5e1c5fb17855f5e38b87190a9e1dfc38287010a92110cace97cf8dda1ab2acec01702421dfc4ee87170e3a312c656803301a65672be0c0cd28795676032878d0f7655a607e94fd868e0e52a1ec7010e0e1c5c38e92d922a253f28a3c0d301f91dfe38d8add0e2e1dfc0868017022e045461d803300b62774032878d0f2e216444091470a0625aa8a3cd2d0e06349cbe797c11a521b64beb84b92e3e136c26c8d2b0bde124c69884cd1f8a5ab498486ec8eff005c08b8115187600cc4ee81a10e321c6c38e943d0226523c66f877f0a06349cbe7916f1a5234b424984b900ca1e343cb88591102451cbe0543da87a55a400b8117022a30ec01987170e3601943c988971e66156aab4c017022e045461d803313ba140cace8d271a5a01943c6879710b22204be086d909b612d4ab457c19a661c6438b86ad2f9e194c69484b9086955a626d84dd097612dc2498d312ad234aaacec1171a4e34b40838117022a30ec02d85ef00ca34c43c6853d10b234a4b8f8d2b099a5f6cbec543d802e045c08a8c3b0066277469981a115ba153c38c87010e2e1c140e680b1019a03146898c5f1a5a01943c6878f0f261e5c42c90a9112e2204a1e85032f9e34a42a1971f097234ac21a97170ca632d4356823f02ca1b6467b84db049a155c4c5543d802e045ca1e855b196a17bca7f8d310b3e14f4695971f1a512b7688c8adc99ab2f640fd8a4695bb005c0e397c09537129492b4a77825e349c22c8d32941f2b5c5674355941e2b740fc8a76802f153c00b81330e2e1c741aa839493fb27f454d81f714b12f460fd898a86ab153c00b812b021a0d5438b8bd10aae2e025e8c54f002e04ac0868bd106a91f063e08a4a97a35fdc38b957517dd2c2637d832a9043093474a43558a9e005c09581332fee0d5441087170e363cca410c0f307021c0c38b871b0e3a2f545e18acb2fe6043458483090e4a20841ab821d2a5a2f421aad7f70a9e005c09580f302660e0438087170e361c7466a97e3021a5f7c5ea8acb2fe62c243928309104256741aa4821904220b2bf1c71b2fbe2f0a66ad7f70a9e005c09587170e3614f44b5cbc90ee22f0a00bc54f0e2e1c7400b8381025a25ac66a810d273d335638b871b0e3a29045e48389159125ae28189dd12d6005c2a7875b0e2e1c743078cd50e2e1c7422c8bc51a8533566ae8bc58bfa595a00bc9dd0a9e1d6c3808705002e140c4b58bc51a66352408d8cad0c1e357497e818d0bfa435c3ee91b302be24bc2268548978b277400b850312d6153c3ad87010e3a1c1422984591a4e350c307811b0bfa32942a492fd031a2b3c86b80e90fba46ca4b5ccd508b2332200bc9dd0a9e1c0438280170efe25ac6628cd50236114c2a4496bafee005cbf985fd12d6046c696496bafe617f43bf89dd0a9e1c04382854908a635723bfc7190e361c745208bc503f62b2200bd7f713ba005c3bf8cdf0236326497e87c51132156c4b3c5fd19d1))) (q (ReplayFast.packedGroup 6 0xa6c36c932d18b6316462782d1006601943c687970ffe220413c890509b245ac3578c6d014e314c8138589240d45ae36c890509b231b487ac4b5035645626b3ccbf18ae23bc0b38c7893bb24bc38c871b0572338c02589dd19db0fbcbee49dd925e0ae46718cbf05ee1b6467389dd27d601924eec4b70f1a1e5c42c8881132e1364675849308921f046728455228633bc329865904763362497c2f705361b6401b892f13ba0ae467480650f221e5c43d8ced1ab6339a676c2b919d20ac436c8881120a33b42668d6721ea124c26c84bd19e143d638186bd0919359e2c4859f1966062c9038c7893bb0a6c17b892f006e10043ad86d9096627746348c57055a3d2c0328797110224146818c6c9ab71254ba54d038e0631c435e84bd1f8a136424a8c6693bb0a6c01b806511de1e3c0b3879b2446322a497c037197e333c8828c5525de488a48ecc73249231423e0c7190e3600748b5440385b209540334145839a17b4b768d2c820724bc030871d0e32523c06887070e2e1c1420181890206038c0cf8129072a0d1c0a28c79193200ccbe24145925e00d420187070e0a040c071871d0e2e24bc030819f02520e541a3818901a2051403290ad1951137633486e8828b0bdc01384030e0e1c1408180e303521c0438e8717125e01840cf8129072a0dfc11d81ab0eba1d6c0a282f90db21a8426e44038f8224bc38e8719291e009c38b82f70806041408c811f01b24e7c11c8cc5196a34b466f8c8119ee05840c5860121e9100e068871d0e32523c49787c10042456425a802900361c6c36c840319d231e464c8033300e0194672878d0f2e1eec440944f09b233b424984cd0856339c24a8ce288071f0401091591ab624bc01a84b500c20344014801b004e1c6438d82f705361b64c0380650f1a1e3c3cb87bb217e220426c849308561184350823b080632bc6538c9b0cb62772201c40319f633e4a2784951a06133467e44038fce00d4028871b048e07441008d671a7e1014201891d0ef1359ea2793d31a96359c24a84cd1aad356e497803501a21f0417b802122b2009c65498050f1a1eecc038d4d289e356c37484cd0d42354c11d807907d64c6467f5807889e1ba2c02d1d9125d1f063e0892f00c21c7438c948f01a233ac01a8bf1068e04140978cab2aea5f168a590daaaeb0d1c0528199240a34ec1b08d0097e31c5c38e8395273e34ba3e0c92f00c2008438087050a9e1f04be281072aea45623e0c92f05f20bdc36c854f0e3a1c64a4780210eb60a6c3e085ed0c1e182498484cf099a12d45f881172df231e464580352dd95be6019890f2dda35342918ca8addb136c899806497e3153c030871d0e32523c06880270e2e04bc08280d9273e08e465a8cdf1a5234ac67b807507d65bb23e0c0610f821c7438c948f0e0e1c5c3828bf101c6041408b939f2ce3337c5e18c8097e33f5c0af817111de313c62b8bc3991e243a3e0c54f0e3a1c64a4787170f82323c6748cbf0bfa595cb388cde925f1c7438c948f0042009c3ad871705ee2f0c37484530d42116c22c823b2df2456425a980517e2041c082811501b24e7c3f78cc52f1a34b466f8d2f190217f4647892eb00b1c7438c948f01a21d6c38087170e0a0e54090811b068e1fbc2a48cd51a9e32ac6b28d0119a2196c16c818d12ae1e0266ac7c1191e32642918ce4991f1c5c38d871d19aa323c2a885551599323e66a87170e3a323cbf94cd58e321c5c66a97f30aa630440fd8a5e99ab1c6438b871b0aa2155466a47c18e32243c5078c79191631dc2fe87c0adf31c7438c948f0e021c1c38b870502062fc41ca980506fd2fc638087050a921c6438387170e3a0df49cf8cdf1a4e34d46978ca11a5233dc1f385230cb65be456981fb17e13af638b871d1ab234bc75e9656b00b06a40714bc3988a5e2c0828c2d17861ba422584551882311cbe4c523121e30aa5e1cbc305ee1ba4bc58105185a008401387010e0e1a8411d837f06fa4b64092845f188e30ac267890f0a3e3122bc5c7170e3a0e549cf8c3a978730c438e8719291e30cc17c801b0052008438d82f70db22f0c62684bd2f1621e426c8493085630fc24a849b188630a426697c9012d5e2e6268c2b0052008438187070e0a0a6c874879b249230a415886bd186e0b540e982790d62310c26690270182167ca59c10301c52f0e6158c310eb6182c62489050bee21ec43e90d70fbe1c5c38e9657032203440dc8161178632d461d80d9194204b4a2784511a512f0e38e8719291e1c5c1ca8347020a03e464c8c2d2fe6049c0748bc31956323e2a98ade89bb1c7438c948f09ba00d49f544dd8e3a1c64a47801b0536323c032878f0f2e1e6c44094b319a6492463680970926180426e54b3897600a400d87190e36241426c8493012e10ac62a849b1991323e6488c7918ee323c13094b2a7e7441c26c4ccd892e059c66653eb806631e299bd32726460b0a974c4c9120d3ebe08e837c9e9700ac00f93369e570b54974415182a252226f7d0d50ffa370e0098430849309247b38f95048e37ba124cf2b04aa09246e14f2b9e7e09846e74dd99bb23d2c1348dbe9bb3097412f8dd89dc340e40d483ac9cdf070c3064d839b0639bc6bb824f1ae539be12a82671cad360e737978b1b0537a66f496511f5d3a9e0d5859702b136f679593f31b79366e9f58ee11b36) (q (ReplayFast.packedGroup 6 0x18422f41bf8e3a1c5c9cf80610e021c1c1bd837d037e4f143b241bf8e3a1c5c9cf834704ba00d40b886e90d4208ec03481cf0f1a1e3c3dd87e703fe31cc8608c74828b02e403182b10f821c1c17c82f70536342c0e98c81028a057c0b881c7037e40e465a8bc301aa34bc08c81d71a4a09dc3e691d283af328465a8d0b0e021c1c36c83e3068e0df486091510f8612d43b288af1a6a13347958d2a828b018c3e0803505f20bdc36c81d722da068425a814483af02e403182b11a161f0417c8ca100c204bc0e9807700a20a6c69681d7039a3f5c0c481a5034632d46988d2509760b4c400827683af01443038d3109762774698819b00ee22cc16a8d3480c71d6c3f78063198a1f0405c82b11a16074c02881d7048e33dc02e8d2d1a6a12f449789dd8f1a4762497c2d500ee0a6c3ff88b304f206240c886b122b234c42668d2a83af018c3e080b90562342c0e98035053601a43c787e7040200d403487971102018438b871b026620d469381d7080a3cccbf9483588aa1ba20ebc6d91a5a44b469a406381720ac43e0803500c21c6438187170e361c7417c829b0db24e7c12e8063025204ccace805b0212456425a8069300e1e3c3cb87e71102075426c849324ae118433d86bd146628145158a2d146e0ca420284e12be5018e38e8717273e1f0405c82b100c20a6c0af812904ba00d4034878d0f1e42fc85487e700c631f40ff8011238d018e1a3825d006a074c8ae81ff18f631dc1b880631905075668690a5191503c638b8c8f15ba283a05cc7c1006a07c4081875b0eba1c5c38e82f905862774032878d0f7602e407881d518be09740eb8c6b12fe20d462a860f178920d60e38c8f14ed075e12e803500ca1e5c440878f2152160c6c581d718aa04646278c5101a6471a0ebc6d9120a018c6368c6103624b9c37484b5099a115426c8c67092a318a0eac7170e3a0e541a38c4f03aa049408f8c5501f231420eacc4f0eb631ac4878c8f0c1e071c0ea40f1817227743e0803500ca1e5c440878d0f761d740f882c302061c5c38e82f90db2057c0788395068e313c0ea8cb118aa241407c8c6d18a2516408f8c6718d612dc4cb41d58e3a1c5c1ca8347022e24bc62890c118a503c605c87c1006a01943c787e721521d6c14d8c5f04ba075420084b3189e1c6438e81ff065200445088a0701e1075638b871d189e07fc1948a770022075c0ea80f1142a1384391855326bd02e64ee87c1006a01943c988350f1e1e6c3ae81f10586018408187170e3a0a6c99688ef2446124c24b8c5b01724e7c12e8347192a0ca41c54c5b85f20a6c47789dd0f8200d4032878f0f36488c996878d0eba07c416180510206316c64ac29b13ba1f0401a80650f1e1e6c911878d217e1d7464286e91926112c3508c87266e31ec123943298b7057c039816702ca316c6668cb128b24c2c6698cc70976067445982db19ad316e0928117125e32dc65e8c95121e1ba4291844b197124be985819f1fae24bc0ab40b982be1d6c38d871d0e0a349c69583ef01720a243748c8108aa0594099972f19692776645875d0f8207c4161810305f20a6c4ee4a098a46243a4eec7170e361c7463488ef02be059c0b28ccf19764c2c0cf81571fae24bc696832914ee097450a8a090b06154c6ac492f8eb61c0438387170e3a0e54092811706fe17548a847c199661f044ee82ad1e9624bc17b86d91992316c6818c63224e1e5c44084d9096a12ec25c8c6d288e4c22681c7c113ba0ab47a58cb31992316c38c871d0db2013410b81dd18b231c437484bd08961364632887b0cb6438c3c88ce3a29e238a62dc7190e36124c62d8cdb809a10aa62dc49300a21b646318495224e319c3c687971102216462d80770e061af46388d0325a212f416a8c6d18ca136c45983e70b8e10c2664ccb30f8227741568f4b0e3a040c3ad87030e361c1414d8cc909664cb424b849b1a8223bc0af86bd0171332638c871b009a3322659c7c113ba0ab47a587190e360a6c659804d0856124c9968c6899671f04634810313ba1f041568f4b053632cc996849319b6350c24c8d5299b71d6c38d871d0e0a02e40af88ee99670ab438186bc8173122c7e2848f017a02e40aa85a493bb33a43e08c57006201943cb8881053623bc0af932d125e0be436c849b19c6277467284b918f2136c0b285ed1fae32ca4eec44b0dd11f063e089dd05720ac436c927d01261ba42258cdaa4fb1f044ee82b905621b6493e80910096336e6718cdb0e061af467892d1097a339c1f4916aa4fb1f0402f89dd05720ac466d8077125e01443ad82f905ee1b6404b8493296e33bc2258cf1095612f416a84cb227e062492e47c193ba0ae467284b90562336c49782f905ee1b643748cf124fa33b467386b107d61f042498d6709b11f063e092570d4205c411d8cb318f2336401980d500ca510c3c74ced80961c6438d8ceca4fb0ae41588cdb19e2277467284b9125e0bdc36c8ce307ce45ac673927d00ba5a1c66c527da4fa1334984516b892a356c3588d6790f2219c23849dd857233a2497c92f0e321c6c17b829b13ba33a46a19105055a01346348f4b1993506499649dd925e0a6c4ee8d6722d6332463188ef02ce32128b5c2ad1e961d6c38c871b053601342158493095e45ac9968c54a2d71c6438e804d042e07740e780230e360ab47a5842b0926) (ReplayFast.packedGroup 6 0x317c924879f0fbe059c031978b036a1d6c38c875d0db234b40988ca1023a2fc4307877f2ce246cc28c81892da504c692487a311021e7c3ef81670e3a1c5c9cf8395031a46cc5f8845108ae34a469384b923d103e638e871701720d1c9cf83951902018cbc581b50eb60ae466f87ef17861f9c5f840b9836a018c14d80b900ba075c098978b188a30b40c6812918560d8492580d301f230f461487bd05620ae48748c371866074c0ff8277096a12ec617915903563122098c1310fcf116c37447cd808a06fa0ebc1310172018c08e978b06e225aa0a2c525149904c60da875b0c1e051409880b900ba1f340eb8bf106e21f9a0ebc7170e3a01bc0df9671273e04340eb47e7836a1d6c30781310db22fc469d8d591d7a04240c79159096a133c37484cd1a9e11646b28d5500ae351416d8079092a44fa3e6c1b5028a04b20ebc7170e3a595c0788966826306d43e68130828b02e40da87170e3a0e541b2812b01721c7438b839506ca075c639818d06c2320c646805d036a040c380870505f2322c3f385190a8e152407f84cf0f7a435c8ac90e90f921f740d591b318ea058c06b8c4f0562010c0a28c7d039e43720ebc71d0e2e02e41ca836106ca01740da829b0db2242465581d71a76063406980f905620ae43de87c51a1e33ac874888103a609dc65e8d59120a07fc87a8d6092131c7438b839506ca243c28c87e78eb6183c03781bf0f8233520dfc7190e3a077410b40b9836a018c05c8c35037e34043f3811b18f6326c48785230f8233ea3f3c063186a06fc68087170e3a33dcbfa8c7b002f005cb2b41bf8e021c1c38b871d024e33dc7d7939e817306d4031875b0172016c0df978b021245643e6811f18761fbc3ad87170e3a595cc038c45188217dc62486e9099a1a8422a84ab1886313461f84950cb62d723e6c05b00c65e2c0849159096a06d414d86d9188e5fd462285fd09b621e43cd8c2b24922f0c61482b9186506fe05c81b50e2e1c7408e811b2fea06fc6468c812cae17f464541bf836a02e408e97f50236016c03187170e3a0bdc0df939f2cae04248ac80170ee21d6c38c87030e021c5c38d87651aca1ba426684cf08b212ac6a794231a8a196c9df8c1c802f1c5c38d890f002e15445b941bf9a5e06d43ad875d05d20a6c5e18cdf220a0ab40c38c5f1a16059c924803922f627843ce90f722ba4ea43409493268d02e614d80b90f9a06fc3f38127123a492c484491d8e021c1c38b871d06fa4e7c65049098e021c1c38b871d024e0df49cf8c808fcf1c0438387170e3a049c1be939f18bd06fe3f380b905361b640eb81bf12123194653924b190d24263f5887b10f2435c3cd891d1003063429180fe8f9b02e4031829b0f991fae25c89968fcf02e4031829b0f821f366168c29249630aa3e0c4530dd1075e6358cab249632320dfcc691916492c654414580be1d6c021844d005a5e341fa84ab132902e637481b5028a0ac405c82b900c6075c22980b9036a1d6c38087050fde075c22d854919aa06fa0ebcc2d186e3114615818d00ee12f40698780837f01546878d4f1ab232ac03b88f30972063485041458572018c3ad87010e0a3134229845b0fde152466a8d6481730b4416c8d1080c70514031871d0e2e0e540df836306c20d1c05c82b10f8247643c687bb217e075c90282d9048e457468841d7993603e463d414580c61c7438b8395037e0d840a2834701720ac43e080351986330412391c8837f0514031871d0e2e06fc08f81d7192e31dc0698cc703321f341ca8347199e335c25e81fe83af1f3403b8063037e047c3e0803500a2075c651818f05a632a48f68cae83af1f043e681d301720a6c0c681d719060b4c03b80511916324c25e87a721ce43a43c88279224e1ac46428ced1911075e3e0871d0e2e018c1ca8347006a075a3e6c71d0e2e018c1ca81bf023e05141a380b905621f0401a8c9d18fa330c0ebd14b01f106fe0a2871d0e2e018c1ca80b905621f0403081bf02560d1c1b28c7d190631ec1699204837f051438e871700c60e541a380b905621f04030875b02560d940df860f178506fe6878d0105a248120a2c71d0e2e018c1ca834701720ac43e081030eb61c0438382f905361b640928117028a17b40e181c7037e075c1bf9151096a182426796f9195655d469d80d31a1e07fe03b96aa83af17b4380871b0e3a0d840eb890928ee4b620ebc0350db2091c67f8d0703ab12f4b7641bf8eb61c1c3ae8c8d18fa31cc0df8c752e5e055c1d685d506c250f463d805f2f86091c6438523123d06fe0e9834721821ef43e190e9214609dc0ea414580c61c7438b8117024a0e541a380b905621f0417c829b028a323463e8c73191e074c0df815f02e231d486091230f860e6485181d599060d8490c8c7a837f53147eb8189034631d407f8c830f7a43a413b414580c61c7438b8117024a0e541a380b905621f0401a805105f20a6c5e18d0f195601dc0e980d32aea436c3de90e90ef20514a628fd7034632f413b8d3a828b0f9415887190e061c6c0468093085635141f383e91a9e355435e92d080c71c7405c806305621f0438b82f905ee0a6c0a2939f04ba06fc08c916d034204340ea815f02e2071c0788d0f191a32f40e981ff24021edc3f541d5896a097401a875b039a17b430484cf03ae495c2498069279e1e3c3f381d483af))))) (q (q (q (ReplayFast.packedGroup 6 0x317e8608e0298b70fac1f48e15089a384a62ac0772861314e1a38c519c164b147014c49845e405c85f800123a930be70c891385b2196c26386e1104235ac489824b1c1e049c0908e1b1c0a1fac43d887f21c622bc21984350da20f941f589970a3a1abc70b8e1d099a278424549138dc20b6432d84c7122630ae32d84c721c643dc219801527a5208616c8820983b064414a4bf1897238625e2c1151c010dd61ba8e0b21be1fe442586d10d5e1ac470b8aaf8b3e40f21bac4cf0362016462782e525ce0eac064923b1c0a0634700853d213a48dc965859706ea2424bc046cf8cae093c86f87f910961b3c3588aaf1c2d001636e8657049e0b2c02a81cf001a005400281d91c160b94149829905360eac1788e031032438c3c892cf00d238546b58bc51c3a13240cb8ae2978b017c26781b125ce386406484bd2c3a062c70246cf8dba195c16586ce852b1b7432b824f05962b8c03b8075001a382c701903b04560eac172829b0ff20a5442586af0da12b8e1658055204a1eb4a1590ef039e07644578e070536382c36890412582414435783a72085100e32b8a1108052abe1278a4d8dba195c0538189059638641798e1500be132c1fa8aaf15c6384452692e71c16437c3fc888110964594368849317871abc2454ae3833a065470e859f1c052abe1fa84cb0dba152c24884930d5e13648e18a77915e21fa526ce1905e63854265805f05d219ec37786dd05962934701818b0326065c7028e011c3a14f4baf81170232072c3ab8e1b25562fb45374a4d8cae029c2cf8e1d033606447008e0501b229349858e0b21be246c3fc4a4d8162545a508c001001a42aa507c079096e019a504c06b1ad5281e8a68e0093c306240da818d0316380470180d90b3e5c5c0ae83bb28c5205e25c89e111b621948718877086645941f2801507ce124c40b8e1293c30b3c37084b90da9205e26682f31c3e0b3c37084b92ef63f142cf859b0d5e380c91481950316064c7038e111c0a380440b8e090cb6090c36891cb0455205e02d81890dc20b9c1b880c111e603247078d6b04c6205c4eed7631c15265e00782cf0dc212e402b87af227e220442584db0da6124c1f58e1707ca1abc7e285f51c390bce16786e10972015c4cb92cd04ce0994127825b1ad6383c7048e070242431c7028e11031e0bcc96783e5001e0fac3d7900d227e385c42585f7092648cc70e86af1f890bce4cb92cd04b6381c1338d6b04ca383c0908e05049e38248638e11031e1b8416782f3053612e402b886121c622bc873923300ee1abc8278e0a932f195416786e10972205443286d492e721dc08e8e1b0fd61b64a3f48f392d6062c0c8818f1c06387470892cb0a6e14fc62788f32f5e3822479d2cb0a7a478c7058e15023635ac28c8e2111e64c5c0038e7c91e7131c32d81d900ee0b6402d8055189e4334219824710c2438c4318e0721461e5c479834721ce045c91f80651c0a384c017818b0322063c7018e1d1c220364965853f0a6e40a497183f3005925ae08b8e04837b06f470f825312d506f62298e1500ee0b6432d84c7022a381422c8e1307ce015422d8e191c3610cc2fe885f21c61f7c43d90e7037a473c0c8818b02be02e470e97171c0525ae08d8e0e91bb1b5479a88ab11b9259e36d8e18925f4a4c87e491f87420f04828491d897a098c37091f100d524261e08087030d1f9e78e85fd1ea91f36ab98b9e8f832e3c2ab8b6a8a632b8c744452b8a6214ac38a477f8a6a14ec84745d58c265d52194c3b91dc104c65b989cb01d22b0a081ca851516155c54a40f98a821c52078cb6716a65e4c5b240b980c63adc24c8e1880c7126c24a8e16807b43846ad401780c602e400b8c31007a049408b8c2b188e30b448785230a3e3104624805f01f100f603180172f160d1c05c8c310e021c1c61d803d01e20df461a805b0342456425a8c4d05b2040c26784cd1882310c32d83eb086621848519487275230cc1568c3682073114623875b0e2e1c743048c490bde595a078c03d0172018c00b8c3102060be417b80f109ba04c2078cc4718765e2c3ad87030e0e1d7438e9327264630dc619812f185625cc0788329034245b41b88609038e175461e83ad099a055c62686bd188630bc3588399155d04c600b803d0d42118a01ec01700c630ec05c8c312f161c0438382f702320df41bd805d0346456453b9807188200f461988d5264500f661d8c2b065200f461680d300a6149462493c5099a1ba40af8c430d4203b403c83eb04761ec40e78774802f02e438b871d002e0e549cf8cc50262048c5f841318e3a1c5c00b939f072a02e466281151942320402c890f0a46147c6948d3101f3069407c401780b202e43808707002e0484093811b18ee334464b8909121e148c28f837f1996334c0d880f8802f02e400b8cc50262048c6974131802e320405c8cc500b2243c08a80b9198a1c043838ca106f6148c28f81a31a5234c407cc4cf22b1005e05c87170e3a1f9c07c81152fea31dc00b8cd081f31f9c3e087010e0e1c14096837d06f615243e681d700b2068c8ac83470eba0be437484590d424cdc07c813083af33ac64c8ce5141231e207cc1c701e2323407c8caa82631d6c4ca81cd2ac6133425540f981a60ca401e815f02e2071c07680f10f62461465e40b98e3a1c5c05c8347273e0e54640829b01f2) (q (ReplayFast.packedGroup 6 0x1dec3d780d11a4a044a348c0630db6532c70983e718d90f4622c8e1307ce0d1c1738bf10196018c702818d00b21b1c70b843310be40c407f90db0a4a4b84bb082fb1c3a06ac2669158871738641c583cd84be0e3622d8e1e8717015c0318e05031a12e41a5838d0d221f0c86b8845106e1f74169838b036e0f3403a83d08d2f0fac21943cd82da1f3c41c926b07991a460318e05031a015c86d800b07a332f4055438d80c638140c687df0c0206ea031c38d1c2a018c70f8c751c310e36090838d022a1a5c34880631c3e0164707825f04ca381c706804526464254336837b087a59ba1c6c1150d2e1a4470880631c3e38044568e1d0246133c70d83d10242383c1a5838c87a31a5c02c80c9034a030416386911c22320c419903703320d2c1e848ad9c02237432986970d2238442e181990246386c28f88c7132e22b446549978d2e4c9c7058e210992018c70f88af132e132c70c8e170db63caa4cbc8af108a1a5c9938e0b00ee388426486911c220b6c0cc805300c6387c06487e522a208f470683470dba4ed436982732c3a386246ece2109921a5c3488e1105b638040cc80631c3e048c70d851f1c321b6c46e48cb9e6a3862463c6970d2202ec05e87e5047619b43b647498dca356a34bce091c42018c70f865705b2048c08a81211c36380470782530e920d3411787f91196195c4b386948d231a4470f806388a6018c70a46918246386c0908e0f0d2e38543488e188d2f016406481a305ce030470c8e210db6133c70e84b5190a383413289970e9217bc26d887b118e1a5c910865326361134bfe4c858cf6321275ec6571c413a2632982e31c160b7c7068e2100a60b1c98e82d3115e438c36a86dd1c3e19a421a8e149cfb0b8c705807705be38347108053058e12f4370934a9b170664029834f1ac2439c87990f7002208c26b0c00b001a46ba489c2e712263822695cd2b00ee0b1c6aac5190ca6110c70a8057226134c6370913e9a57388426384431c2934960c6818f1a2338041b88e109a1f112470d4d03819635ac0668e051c3202c46818e091a1e342c11d4d0f819a38140658d6b031a01dc02891d90f1a22cc686c2d51c41342e62784b7097212ec70b8e151c3a1dfcbaf4d0380ee0b441238c89120d335e164829d2306442a66ac6530869334e25d913499a312f470c4ccf875606c49614ccd90f621dc86b96969997114c3638e149993016406580c0998f5c5c2cf924107764272661ce0519660d1c028806102660d941b18e091c220b5c0c788b3240a01dc0008e071c165bb41568cc18db20bf265ec2db1c410f2603a80a10002380c1e4918b072e057c0aa4cbb815a01ac8ec806504a2381c0178e0903ba5a6263bc061019a0e040948cb3021a04cc70c8cb9089238541f59143196e218c70f879700d6476403282511c0e00bc704864718ed32e670c80cd1c0a02cc0578e1325fe449c3c68797109a2204a2484d70b1217b42fb85eb1c3932de134843322c601aa169c07705a6439a65acbf11c2932ce6448e18996309741238e0f06ca3822657c3f325a932a602e8c4f2f1201a4703802f03ba00dc01683f31c25328e3708e208d8f0fac25b845925fe1b1c0c7818d031638447008e03023a386c8e78e2110f6438cb8f84330a32196c96586cb86e23822363c45925fe384c1f58057096e01e4365843310b6438c433887b21ce11c46ad86c71c411b2e22c92ff0d96327622d8e1a8d970fac02b84b700f2473c43c887710ce22cc23886cb1c41326e7048c978cb6388264ac11d1c35324e7068259059e1b8499382f1053a382a40bc81709b532364598c89897a3882643c1e503ba0afc2298c858dd25d823f2c1dd1c0e2f140f284531c3e07a4226864d2ffa27fc8a88e130082114470581cf190a0a6c10087e50ffe321c0d1819f1c2209dc7014c879c32386c70285fd14b2177c3064c8583ba07947038bc508a6387c0f4844d0c9a5ff499289ff9c16381c70682bf053a27fa5e2c1e903ca382c0f880cb1c1a0afc14e8453089a387c32697fd13ff096c4ff49f9859e3882031ce21178a04547008c851c1a04847078c2f1c12048c26380c900b2116470991cd10be438c818887b00c60d1c1a597631c22382c0d182e7212e030470382bf04ae0a74afd89f880c7016407f81890332066c7088e1d05ce030470c84cd00c64592642cbc5098e116470991cd10be21848719031214621ec0908e0f190a382416c865b069a08c400880fc990b383c22c8e13190a0d1c1a594951c221a8c0d197b1273d321606480ff0312066c8a88e1d099a5d8470b8e190db2356a5e2cbc50a46265a63ac9970d231a4463a4c838242383a63ac42d0a9e19ec22e4691808e12e471086550d2231d421a469185e638340908e0f0db61954348801310be218481888c92442094c12f81151c12381c70090950a4631f61a380fc8d2338841798655259e1b6c70688610242232470792210e92094c12f86911c12381c317909518ef0774b6f4c758a462f12639c6e509b5265e0918e1a903b244c70481dd10ca21dc425881d11b6438c45784c700ae136c40b8653264e4c6c70582e7263a38440cc8e01132e08f41b28e0e932f098cbb54817898e238c8a18435132e385c2e388171c3931b632a97fd259e55543494c6ba94a381a633c2d504f24bdc3684c63abd63852630c4cd2f59) (ReplayFast.packedGroup 6 0x385412f8e01028a049c70d8523132e06c40d58e111c060ed41cc8a230bb617fc512499783665d8c05d823903ce02f43f28e1504be380411f94a5028a049c70d852300c63814a4c8a19079a38820a2ce011c0e018c70794cb025a0e2c2b8845b1c22387cae881b12ffa051470e425f9c1606b40d381af021604747088e03076a387470d83990a3a288a0d9c1890176265c70081af0342387470281b3190e08fca528e07023604747078e1b04be17cc7108e1f099211643348e13214a3852643c997021238024cbcc87132e06ca65bc7c510c610d2643d7631c1601dc05d8239047e014c05781b300c63814643845308a232dc70f8e211c36386470882d5097a1b6c2fe91ef1d1940ee0d58768990f385405d823903665d8c705807703d208fc0c48e21098e0b54acc845b2142386a4cbcc870ca6265c3348e211c2a32c622c8e13068e018c70284c707ce405c2198e1110be06a40d8903125c246a470e4997846a0d1c07980631c0a387c26e8e0d04ca096c7078e07008a5b7c093838f0c36386cbb3844d1c2a38643728996990f018c70280af01764c6c11d823f1c0e0d1c4838e1f04be096c7078e0d024e5d8417d8e1b0db2321c70a89971c31241e0318e0508b611642298e1b1c26385470c880120665c8a0d9c189017635ac0d9931b04764c9c11f8e071c160d1c658825d1c4201dc16a8e011c1e0d8481d8e191c0a342c0cf92e10f0106ce0d98e1f1ad601440c480af0176194c33486671c42385426389071c0206b40d38e111c060b6c03a923f0f4e1eb470990e9115e1b5436c90ab04725d8c0e78e0b04ee0a6c17682ff1c1942ae05a8c4f046a32c41b7810f195e381a483c1b31c3e38843348e15098e43344838e1d0362069485550cd8366387c6b580af017608e4bb181dd1c0e096412e8e0d1c1e0c0c17d869f05860ef41ca50aba0763812483ce150a4a194c0c4834701fe1f144318906836735ac05d90ab04c209a41338e1d1c0e383c70694a506ca0d841a38e011c2206cc702819f20c6380c15690c11c161f0c1cc8845276a3882855c1af0362069470081b31c09429628e89ffa41e5c92483c52508690f361a380af017608e4bb1823f03ba382c703807705aa241c4ff83cd1ad5241e1a397631c160b5403b80bb04720774703823f031202f4708834b1c1e241c3f281271c2a386c26390a18a4637ba483cd6b0366241c70f84c70cd2385281dc1b31c3e35ac70881890176014481d8347294a5d8c11f8e071c1619a470a8e21098e0b4c3c891d8a07706cc70f8d6b1c2202f405d8c4f1e5a381c12e8e0f1c420b6c80b8e150cd208ec993948d1c1614643bf80771c3a132486c501783120b6c26390090a4a38740d58e0325c2403603a8780a0131ff486c80771faf003c70584370ca64c9a796c1b31c3e35ac05d81dd294a3cb498d8e150ca63884263923f1c26013432396de836738840d98e0303561daa7d7d76300ee382a3bec2ad05fd06ce7d781891ad601d40d98e150caa131c3be80d704c2077470341b3836a03cc09a81b300ea3ebc05e8d6b189e3f5c01581e903ba07943bf8e07088e09843368907211e130c7708e169faf3ebc6b58cd101af035c03a818901761ea27d7c0bb1ad60b5416d82cf1c16384470681e5035a06a47008e031e56381c01a8261226e3d2e1a382389e5742541eb93048d9f017c06092e705ce0b847058e091c1a01dc0ec8ebd0d9e4f6a6aac2d9096a1b5207cc027035a313c17381e903ce07741b891fb1c0e320c25a803504c214646aa8e15274e03e26aac655249e10d265bc235189e19a43368e21079a387c8478d6b196e38040d693a6996f0774703803504c2079470582d500ee0b9c01189ff018212d42678e1d03365cb24ffc1a3036238149748e1c879b07940ee82e70c4e0f3470a8669089a387c32697fd190e0bec4ff43cd80c638140f28e0b1c420b5403b823503ba0b9c31380270ca6313c21684c7079a10d465b8e01023606b4a368c830cce423c8048e1d0322355265bc0631c0a06343fe43cd804e14646418e01079a14940d88e1c81eb0794705807703ba381c7008cb705ce149470e81b1039e194c6278e21079a3cac70b80f51c313cae05981e503ce189cabf8ee18d7a5eb21e6ce071c02148c70d85251c3a073c01180c1099a386470b80f51ad6049c707845b079a1a4470f40f587d6015c01a91430f06216c07a8778996f0794642cd0d1c15320e0d6811298eb0d8465b8e0e98db148c86d8e1b031a04947024c1b899a3872312c19905a5137670080631c0a349416f834700ba08ec329873d00de137409694cb08a2384c70c8e1507ce12e4219885f2062436c068862489bb032c16f823b068e049c1818e1b0db2018c7028e19132e137470a499790021fac44087c48c4b00b4312866e91bb0ef484048cb85be4c8c11f8cb11c0d231e066916c8d2712e401a80690f2e22043ca88c90f1a219442c8e210db6195496784d90d26450c1f384a110da233436686d505aa49921f9c05d06de1c541f980dd1fe613f2456c4b707d211c241bc3f500be313c36d86e11c3e38343349467264e5254baf939325c920ce2298e1e8083018c702842d08b6116470d8e13183601043f586d90dc25d84706404180820f9c25c805710f622048719723239a10cc70085190a3a194c70e9327035e382c03b81d305aa))) (q (ReplayFast.packedGroup 6 0x382a12fc1cf0ca6189c51283470e7a08d43388e0908a60b641188d6b217e1e3412f4a25804e004422181128d97014c02a86cb1c01288e0cc8053144601943c687910f76436c0058a189447066402980010006436c86b8a199c42281e25e82db21cd265e128806a92d7015470580771c221e3485f88b3120e383c128834922b9241e70881991c02063c4b548cb84ba381a3fec5f70322385425c88cb0caa1ff2465c5f7032238541f384b90866438c43d89050db61ff670f845b214a386a027ce131c2a0f9c25c80570022133471087fd1c0a013c02c80cb199245448ad82e11c12382c708865b031e5fdc169404f899a388470a8e130022313c6b584611196194c32d8e0926460b7c8a894671c0e013c99394950476382c0138d031dc251bc70048cb897248fa3fece150972384c0088063019a35ac8a896871c1107560ea8e1519461faa0eace130bfa1ff42298d6b1c4200dc37081d48ffb17f470f8c8918e51e9670b80b9096e135a1c6c4c7071a06740cd81911c22380470282e10f4a194c3fe47a585c2131c3d287fd819a0c0c08c86d91c3614742f7900f08691e9632d8e0906e252521c6c4c700ae0b5403b80ab11661ebc818878d10c60e343d2865b1c124c8ca4a8e07068e00d403488cb1c0214946e191a88f4b01dc16a84c700ae1e921c6c0570f5e218c459878d0ca6338a1c5c6b10dad067e993823b1c16073c0c4c2d52d21043e3fe8430821312f408440d780220b1c16780d68213063402985fd0db6333426d40d799923832008ce19191238640c4819f1c0a004470881ad035206c470092e11c3a17dc06b8e1b0a3e03ec3e28881113224143b7855e81af0e2c6b5810f08a23852008ce1902120e2c6b5838d033e381406b8e0900aa062416b80ab0fbe004470081af1c3a17dc0dd401181ae382402a838d03120b5c87390f7069e08c40088780871b043c70a80d71c1201d40508e03034e06a40d58e011c2238746c5851f08a2386a1c5c0d71c120e2c03a80010016380c0d381a91c0238448a5922a8717067c7028e1901ae38240c4838d1c3e09541c58e1d0bee01ac3c988f98fbe06ea1c6c38d1c41211687388438f22449a1c6c10f1c2a035c704805503120b64873879104bf449c0d9c44b1c25067e06b8e09031206840cf81a3071a3802084c10f1c2a035c70481091ad6114c75e8e1e821306cc06b8e0905ae089c1118e11108a04220d9c653021e385406b8e090366386c47c8e130896387c12a88430002097a47cc0d71c1201540c48037224e097c3c682250f7622cc03a800b1c06436c0d38e008367043c70a80d71c12062422784491c3e384c12a80372e5a01e403a8e171c065d7c0d497a6821f388470c81b31ad6035c7048055021e380425c81a71c0601d40c481ad1c220b5c873879121c6196c400c065000e10ca0d9ce190972043c70081a71c0601d40c480d71c1201540d68e1105ae02ac45590e721c606bc70e81b31c36147479a410f9c3212e406b8e090312043c2928e1d036206ac1c6ce111c064b8416b834f201906ce22d84571c3e465c709410f871a38640d98e05021e38440d88e1d0bee12e40c4920f08690e3606b8c9a821f38640d98e05097223946b5810f1c36035c70482d71b1619641c641b39c3212e406b8e09033e06940d18e031c3a384429288f8821f386425c80d71c12148c0878e05033e068c70188f91c21043e70c81890bfa043c86b87dd0375043e06b8e091002043c0d9484381ae382412a838b1c3a01ac3c687910f764c3c70881ad03523804701851f25c25c52201c4031c41097e06b8e0900aa062486580751c06069c0d4825e8807095416c84028d2307ac14c438b81ae38240c481af03623804a0f8e1084bf281c70841b3869e38420a2c29909220e5c8ed410f831206b40d481b11c024b84a268e1c821306b40d48c5f1c01035e06b810f1ad604240a2410f821e035c02881af1c3a06b470881b3031201a43c8825f2ec6382c16984c91c41097e08480d6821f035c05d80b5189e00d401b8e071c26077411d82390e7a0dbc0878cae81af035c483838b04be38521c5ce1f028a0d1c0318e051c4238040d98189017a1f9426e8e0d059e1b74348838b01fe0bd440d87c28d2338841678347036606241b08e111206210c40a425f920e387c0a2834700c638147108e010312131c12f84dd1c1a0b3c80b90091c220d841c5425f9c4206cc0ee825f024e1a4470c4907828a0d1c4838e00879b19a411d40d79c0235ac1e680d6908b40c43c9806a8bb712ecb9640d79c0a068c70881a51c3a067c70185db1c42132416d80d68bb738140d18e11033e380c0d981e703ca382c1da839914410f367108d6b0366062466883cd0bb6000400180350f02381c16782d51e5a38347958e0a8bb706cc1e681890bb601a400590ac8bb701440d98189079a44dc8658e0305b606a4708438b836a03cc096814501e6383c05d84511c2a149470e81b11c225afc1c58e072636116caa9425f828a06cc05e825f0fca114c7108e1f09ba383436e86ef1471097e031812d1c3638040a283471c0a06cc70a852310021f0c422825f1c3a15142f98e6f1495097e70a814506ce0d841a380bb0356097c0f2932727b2194c3118e21196219ba12fc1ab1c0638448bc8e0a828b018c70281b3017a02ec11f82392ec652940f387e51c16) (q (ReplayFast.packedGroup 6 0x1d44558ae2828b388466880d91c06062c45580051c2e388425184730cda382402a807507a20344014802701561eb486288af18aa1b5c70586af028922ae4248e15000a385c710866d1c120364701807501b60f4432986572ebe387c81f844b08a638747098e190a5635aa424ce21094619b470480d91c060f4432d84c71091001671084a30cda382406c8e0307a2130c0028e150cb621262e88e0503165d722e8c0630b573a546b540059c42130c251847304ee38443368e0900aa036470180dd01b60f440148c4f0b56111c32987350e2a188c3308e1f12ce4d3436a818b11b6381487b88c70456001470645ab9c42130c3368e0900aa0364701807501b60f4428c903f1c3a065c2c580ab11561742251c02108e609dc708866d1c12015406c8e0300ea0f444008e1f0946385422584531c2638646b58037049a383496c8e0503160194646878c89470084008847304ee38443368e0900aa0364701807507a203440148e210cb630bc2638e0d19924b646b58e051c3209440c58e0f01561eb43c191e5218a22bc70b83970286162436b86af092111ce13b8e110cda382406c80db0166128c23985ab1c2a38847058c2f1c1a06f46b582511c1e479481c82fa8b5711cc3368e090946382c0ec84b504ee384402a80d91c0601d41e880d1099e132c70e8e171c42065c2c586b10f5e212443583972986316c6b58251049a383c8f28e0c88e719b470484a31c16036470180dd1e56385426784cb1c3a16ac70b8e21032e162c358847314a93cae3368e090946382c71081d9096a036470183d127a6196c3fc8c5510c6065c7958e1d07d623ce2668e16894712d413b8e110cda382406c8e0307a2128c0cb818b1c3a381426780631c4238546b5865b0eee0944707880586c623ca251c4b5016609dc708866d1c12015406c8e0300ea0f4462780ab0f5a439c86288af21c6388440284cb1c2a196c79583e71c2630bc70684a30d5e42bc36844a381a200a40138299072e0e840a18589091e128c3b04f2b896a10ca402c0d91c0601d41e884b50cda382402a80ab218a388487390e301a2009c70b847305320e5c9db880488e7385c71084b500ea0f4402a87af10d6439c3c890e30d5e11cc2c588059c3a133c70a865b0d2d11ce25a847307d60fa470a8e13089a112c6b58e1f04aa01aa400c011049e09547068cc91ad509de7108805020e0364701807507a206543368e0900aa359c3d7886b0f5a22bc4008e1d04ee196c32b8e151c3e5d7c70b844b1c32162ca248e1284ef0f44bab86af04ed20063368e0900aa0364701807507a206546b390e721c61eb4851802923fe385432d88011c1e0d248e28230900319b4704865b00aa0364701807507a20654873879121c6046c4008d6a9acf036c06c84c9098e130c70e8e151c2e40fcbaf48058e6a3cb213bc0d91c0606541e2866d1c12015403a80db07a2034401480271e56382c0ec83991ace20141a4827704fa383c14d86b10236385c6b58cd101563154862824d028638342c4956709213cb671080d91c0606541e2866d1c12015403a80dd01b60f440688029004e313c38a86231e56382c0ec8399100a09f43588e1719a202ac86281430b12409c3b6480580ea0f44068880521d243143d38143098e130c2c48e15207a385a795c29927ae0a4a6b3d3a90fea211c8bc466d820a3caa335c66b0cda1c521e8c3d11c4120de013823a87a3359c66982c7004e3cb466982c7004e08e46b382d51c161ae41678e0d05b6384441b8e1519a602a405282c701a2009c1a3837106e6380411d86530cde40246b583d11c31402691f90db1c2640c4a3d879323b2381a41bce2105b638441638cd3004e08e470c90091c2e359c16a8e0b0d72334c05480a501a2006c6278347063e0dc41b987151c0213ec86d854b0f8a20dc2499646a013359c66982c7004e119c796d24304753cae01382389acf334c16380270472334c71082d51c16533416d83d91c21355618f80d906e2338e9eb904f0769334e7048cb185b2388262fc765181b1c2435d491d833a23cc1b18e108b9335ac2f784bb123a38342e48e1f0896384c89387a50f1a1e5c45388810b96135c2c484930a9517262e491d900d6381c12a93231c11172625d85c8923b35ac2f784bb123a384c2258e1f2f0e44cc639491d981a35aa3d2c05f0bde066c0c8819d1c02381470891270f2e22043d284cb25b224747064c0d8bde12ec89385c98f1a1e5c453888109ae124c2a585890b91247608b8e21123a383a295c051097621120f3ce130a9e385422f80570a3a018c8e68e0521c6064487340f981f2313c3bf8e1d03ce07a42958e1b0bde38840f28e0b05aa01dc25e844b08a6384c6b580510c9a4b94279908f0a8238040cd88448c9b12f470b80b90f4a1ac41f48d6681f300ac223975f016612d42678e171c42387403c8c5f1c1207940f48e0b0d861ac407c844f0896386c70992ff0bde0fa46b384d681f3079470582d503ba381c0f48e1d1c3e19346b58261006a176c0cd819d1c0203e4708464d9c3e3874031844d08a23814306864d2ffa303262fc079099e387425a81cf00aa0b6462f8e1f0db6321c6b580631c0a326e0c88cd2990f195c16c825504561fe44258d5498bf113c229844b1c3635ac70992ff0bde0fa401b84d7279e21e412388671c0e11c40ef8a258d62) (ReplayFast.packedGroup 6 0x380c1e88011028a01dc6b08e0b1b160d1c70883ab07c508be0338e15000a380406882dd05c2382c708834f08e646a20eace2100ce30bc70a4145800a38041e8819b00ce385429280d121a90406930975b086d03ee0938d6a815738840558e0900ce38540a280fb015638240028e0105c238441a7810081f7019c70a80ab1c1203ec0a2cc2f1c1903ee0028e0101563824080834f1c22019c70a84c703260f4403a80530f5e218c3d688af0f4e1f2407d865b01a200a400883e3072e1b5436b81430db21abc2c4947f1ad60c0c0598e190922450c70b410180ce075470a40fb80ce385426380051c02064c03a83d101a20d1c3c040ab81f6040401380ab028904060338cb481f7019c70a802701f60b9c11c8347045d03ee3298e1101f6387c331810100ce3854117ce2103ab131c0a2c0051c0201d40c980d107a21e02080c0671c2a388426380051c02064c03a805307a203440148027068e08e4bb187a70f5a02fc70587c9115e0e640a185890d7a12441c58e1681f704d403380050cf65b14741866f0e1e038a033c1451ad603ec3298101068e001470083d100420754704834f1c22019c0cd818d032638747028e03099e4b1496c8e0b1c1a076412690d30455019e0028e0102020754704834f1c2205146b58cb301f6194c1a3805307a200a400d80210022313c11784a31c1a0f8c39a95a100ce09541238e1f1c0e198438a8e2101c2380c03a87ad115e1b5436b86d90d5e0bf41dc947c80cf00147008101069e38441e880fb0ca632cc0a28d6b068e315470592c51c0601d403344a3828a35ac65980fb0ca60f441268a1100cd08be17082e51c1a382c1268c5483ab05146b58cb301f604041a380051c02014c013866922065d8c11c8e211c3e383470582e70dba099c7088199263a206cbb5414581f6194c0808347000a380401380631c0a06340ea81451c2107560028e0100c638140c68cb301f60084008844108a601c470f80c105c20b9c7108e0d052a38220a2c34f1c1208e473e8e188213454470440fb9c3205140808347000a380401081d51c3a04246b580fb014e06340cc81931c0a384470192d91c1a333c705822f0896384c89387971102328c26c8493275602e213bc037007a136470b8493275508be6b58e1f2f0e1e5440d979c81f704246b58c8901f504260148145088e075470e852d1c3614640028e0107a2018c2298e051c3e042471041d58052051422384f70a320014700805307a203442e1819b097603ec6b5806308a611447028e1f1c36151c30690d5199a24142f9873112ae1a0c4bb40fb805205142238519000a38041e880d101f609dc86a4145800a38041e880d1096a133c2658e1d1c2e066c03c90d5000a380402984b5099e38740cd83d10996385c03c88b30f1a147c70d844908a2384c8938d6a820304042678e1d000a380425a819b01a20f442658e1700f21e02080c14520621e4c0ea8d6b020238340d9d1272f0e06ca080ccb3020107560a287c51102018c22684511c0a386470d81d51c1a32240804145800a38042518e110cda029c0c681011c0a38340318d6b028a382412686cf045e3862367c0051c02034428c80fc845f040470683d10052111c329822f1c421fe4370891a828b0b9c0a2466d800a380406890da8947001470080d10332436a1e7c255189104060028e0100a60f440688029079e0b7c17082dd1c123844705819900ee04048734473a1624ea21e7c0051c020f4406880210022030466480cd1ad638140c690db0f0209de8188001228905160108011018200147008027189e066c0c681931c3a3814701924d01be19ac11d4101a1ae43dc080919d2751037687980ab868e08f2002ce2104ee001406c8e0300ea037406d83d1189e02ac70682dd05be382c70481450fe20f3c32990df037a35ac12a8e1f08e6199470a44739c12015426387a6879f051400280ab1c1a0b7c704805501b2380c13b807507a2359c3d3414581b2380c00280ab1c1a0b8470882dd1c160e6416f8e0903b209dc05f83d101a200a487487c904fa050c35786b10b12124470b40ab800a02fc06e80db0052009c62781451c1202ac70a866b088e044411e40ab81b2380c00281451c120b9c70882e31c160e6413b807507a211cc6b58051098e02ac42383ce88e703647018005028a38241738e1105c6382c1cc80db076a01d401380631c0a28842398e15020a046c02b84c7047a383c84f838704ca2cec3518e1e88e7114c70f811b04ca383a0a2c145049a30bc1278d6b106638520a2c277000a0364701807507a2051470e84c908e635ac6178e150946195c41944a3985e385402a87ad1036315470582e51c22240c36e883288e709dc02a80d91c0601d41e890c8836706cc70f414599a2015413b800501b2380c03a80dd01b60f4401487ad1036428c0a28e1112061b8470c4145817e02c41728e0b03b24f4c0a28e1484ef001405f80b101b2380c06e80db07a200a401080a7032e062c0ca8e1d1c0a384403192d905ce38846b58e0d1c1209340a28e951c2905160088c4f0d9e14f470f8665088d001606c8e0301ba036c0148c4f0cda382423984a31c42001470b88491c2a051470288c71c1a09dc0cb8e1d0a7a111c52686651c3d09de010801108e603040a28e0506b238844638e0d0dc212f425182771c2219b470480d91c06)))) (q (q (ReplayFast.packedGroup 6 0x38740278e16808338640f380631c0a00140088c4f008206440c7818b1c3a3844701853d0a7e38543638e17099a27842cf848902ba0ea49d7404183ce01047068459086e0d3470e853d009d10de0318e051996385a1a6c45309761164709834d03ce14644ff8e1483cf018c7028cb3023a386c2298e151c320d343638e1707f6010470684591c260f9c21b8e1d0c1a14744b8843110b2079c1638972886f386403184531c2a38143638e1707f601047068459009d0fee70280110322062c70e8e03099a331c2cf85ea808301041e8c4531c290d360318e050bfa3252020c04108b2384a020c11d00c6381470d85fd0236383c02081bb1c121f741258c2b1c4101064fc80631c0a386c3638e1707ce12e41e68e01069a381c12b80411c410f360c68523021d0d360028059008a077401683fb00c638140088c4f1d3251bc7089251294a5d8c089818f1a56382a0d9c4b92329051670686e50996388470b823b03ba07947038e0b04b64bea080c0ff1c3a12ec9918e07006a04042658e211c2e03e470f82610db601a401e87971c26220426d85ef1a1d03e607c83cc820303ec008939a81ff00442678101099e313c7068145088e146429e877f1c0206cc3c687bb01fd087e17382e31c22382c710819900ee281a07fc23d04760d1c17380ff033238420a2c3e507da0fd47098e17096e4c9c7058e210dc245aa080d15101f752549918e07006a03347028e1900a202c469280fb1c1e0974034879104764c9c6858e0b05a6340c68840fb868e0d941b08e011446384207bc0b12636381c3ca881b0f1a1ffc07b8e11020238041b280fa82031e343ff80f71c2202c498d8e070f2a206c3dd80b3189e066407d834706ce0d7407f85190a46318a07dcff12212382a07bc0b12636381c008836104823fc40e78cd71c150376126917e8173131c16780b91c1601dc07d8e1b218e494470883651c02148c0cc8dee81734c9c07d40ab8c3a193a033c2df00ce385411d86531c42334491f406785be08e41b88e0106c2383c1b5823b0e7a0d1c329805d000a313c1e692130cd6388470f84dd19a2259c6b5802d04d238640178065226e1e543cb8e031192220491084d91c36124c2248e130172132c2d0848880430644989400580ce38545f88e21028a387407b80ab00ce38540028e0107a20344008821f1c1a0084702818d11ca35ac66484cd1c2e01e486a4021820203dc0a28e1d0042087c70680ab01ba38241e880671c2a196c0319309019a35ac266956706064c5c1238e170db2218470388af055a2894368410180ce385406e8e090cb602ac0028e0107a204040c685d11c09087e0338e1501ba03ee6178e0881ef02ac06e8e0900ce38540028e0107a2388432d8d8b1c220b8470689131c3102ae0338e15000a38042918e1b0a32037470481451c3a02ac70183d101a203ec0c680f71c0a018c3038d6b0732388470b865b07d63864471885f1d2a40c41288c6d1c1d03ee06e8e0900ce38542398e1101f60b8470681d5985e388207dc0fb03aa388207dc0051c0203747048437069a383c1a384731c22019c70a85231c3602ac701805307a200443d787a7109643a464b84a3043e03ec7068e21258a0f8c705839722161b5414d8cc081f7093407d44a381ba38240558e0307a231549628e0a88e7001470080dd1c120d3c21bce21000a38041e880d10f0207560338e1501ba382432d81451c3a02ac701802900ee01e44ab8e0b1c2e13342cf84910d72508a06ec1451c3a019c70a80051c02014c1e8801103aa02fc17182e71c163844710807703321ebc4358473086e381406e85190a4617ac3038e1a81bb03740028e0103aa0b9c70881991d1110de0ea81451c3a0b8c7058e2100ee0f440028e0100a60b9c70881990f5e21ac23988b30fb202fc06880110946435206ec1451c3a07541718e0b1c4201dc1e880051c02014c1738e1103321ebc435847311661f6405f80d1004e004421b8e0501ba128e0cc85190f5617aa239c0ab1c06019c70a85890b3e217470b443783aa0b8c705807707a20014700805305ce38440cc87af10d6388405f81451c3a02ac70180671c2a10dc28c85231c36181c1cc901f1c2e162442e443783aa001470082e71c2206641718e0b00ee0f44068802701b907560ea80671c2a001470080d1004e20dc329843510be40c463e823883ab38640ea8d6b1c4202ac70180e100ce38540028029003600840138c4f047208ec9f286631c3e13741798e0c83ab019c70a80051c02148c70d85191c32051470e80ab1c060f44068802703aa1ea40c681991c0a384430383991c2e051470e80ab1c06038406f8027189e1d8c38a823b00ce38541f580270ca6198c70f8c7504710e6626697da83ab051470e80ab1c0600a400880790002385c03284cd0b3e12243cb85eb092622049764145804e051470481d505ce3d2c0a28e0903aa0b9c0028e010336019c70a85250156380c07080df07a203440138c4f23521f1443190f300ee01e40078e0b1c2e10dc1d58653299a090435c83730e290e2e329823a83ab0754708422f8e720dea0eac0671c2a03440028e0103aa46a43e2886321ae0514704819b0a4a014c1e890f305a63f5a0eac1451c120d1c0028e010336019c70a8525004e08f47448238828b075470680671c2a388432d822f000a38040cd85250156) (q (ReplayFast.packedGroup 6 0x4e402880bf096a133c2658e1d1c2e388417f891d0336380217fc6b100ee1ebc3d6884b100e1b440c486d905360bfa16cc0411ad609a41238e07066e3832134ce0d0212017c09c801104d2383c1ae915b069212d426784cb1c0e387470b8e2103a201e49ea82d921460dd4812435d84d2383c70c8e0d0212017c09c80411ad601440088e0b00ee0b4486f90f721460d7406084b5099e1eb470e8375923a4ecc700435d9c1601dc0208d6b00a20b847108e11120e281a134c2691c0e0d247058e0d0272437c85f878d0082265c6b543499c323834084805f00c6387c0208d6b0022456c1ba947b09961b647098e17007b00dc01e42699c1a04e4134878d217e4f547104269808244ac6b5410984d2385409c80631c3e01046b580111c3212e41ae8e172286438c43d81091c16454470483cd0db2136471092ff05b20d24a3d82471c0d04261ae8e171c2a38641348011021204e40208d6b22862184851885b21d2076416890df0f0609447078e21120e06241709124879b0b74181438d85a643dc9d4437585ba1df21aec269002245447048e15008235ac0318e1f1c42386416c834904a2383c1238e07189e0cdc705838d1c3a0d743b082b70676084c849970f0c8e12cc7e2435d808235ac16c8349048e381c19b8e0b071a387425c8139252a48fc709433785ba4fba134ce150272018c70f80bf066e1d7cab383031c42386436c82691c121a8499b4269853612d40208d6b05b20d241238e07055a382c1c681d904d10d2602085aa866f3854ab3829b027212d405f80411ad6313c1818e211c321b643b082af056e382c70381d3071a09a66338e1d0d6223ca09cc1391c12388432d8e15027238240318e1f1c420b642258e191c2609a4008805f22b601046b580371c3204e470484bd01820b844b5806484d3133c2658e1d1c2e01e4118c44b1c26113c70d80411ad61e94295419f848e074401a806904021fb43ca41399c32194c9938e0b0022388416a807705be4e6c1348e15008235ac9918e07006a08ec0e784b500a200141c68e1d099a385c1f5956705364cdc0cf83b90782200c40490e902aa1dec43587a71c0604e442e406380c6194c1188e0904d2385432a8e2084d30b7c02083371ad508c675e8063808235ac031805d1c120954490806300be017433d867280c701046b580050022313c031825504c209a47048e071c1e454484a81dd06ce431c25a835d195e384c118923f1c2908c6267876c80c738840208d6b002208c4704806322b6382c132d0d321bd08c6118867b002245442208e151d0638640208d6b000a313c1328e07212a077439e8caf1c2606cc01b924e846301046b582311c120b7c9918e0704ca385419bc1011c310a56847823a84cb01046b586931c3108c6710801100c6456c70590df217e1e340f3c0411411018e16c80411ad612d43bb8e15099e132c70c8e1d1c2e1b6c5078c87032e06740ec8e031c22382c1d5930503a2381a020c0411c41013e01683ed07ea079c70940418082387c02c8005009e194c32b86551c1238549938e0b1c3212f436d80631c0e01140ee802d07ca0fb41fa8e1322d6385a031c0411c3e013c32a8e150cae3824329806301622f1411d40638082387c02786530caa385470c86db097a195c70493271c160b540318e05002211342288e131c3617f426d864d10fe132c40d91511c1a096c0dec29d05e1013e0278e1881af0b3c873404f81ae386c0de8e150082387c1798e0d0db6018c70284571c2606cc3fe90e31c3a21ec02781e681af08c44ab81bd1c2a010470f86db098e015c0318e050fd621ec44090e3086610d41f585190a3a148c70b8e1d1c020fec26680d70f5d08c60de8e150082387c1798e0d01961b6c26380631c0a004433991510462384c22b8e1b0fd621ec8718433086a0fac28e8c1b1c2d08c60de8e15008219cc70f801105e6383406591510db6018c70281b30ffa438c70e887b099a079e6ad8e16837b06f422081bd0082387c70c86db00c638142678e1d0bee079c60984510c19079e02086e8837b010470f8059000a313c0f381bd1c1a093c12d82651c12381c707804503ba00b41f683f707f25d9c19b866b0e2a08f439f948c837b079c06b80631c0a016400880cb22b633248a88e0b05c2382403b81d9037a384402a8e01031e0d3c70c823121ee281a0f3c01103ce382414a8e0d0196454214ac1e71c121f940318e05052a38440c78e19097a010470f86dd05d2386437789251246426a14ac0411c3e1b7417480631c0a0b9c11c8e190dde349436584bd124a426a0f3c0411c3e035c0318e0503ce38740c882951c220dd470686dd0692240a1bac1e71c3a018c70281910992035c02c80110196456c62a8e0a852b13240208e1f00c638140088c1d1c1a0b8466441e78082387c06b80631c0a079c053818f03163844701896706e9079e0208e1f01ae079c70686dd0692240c7088cd105290d2602a8059000a206440a90f724be08ac9ea8e17039e381c1fa80450059079e06b80590022032c8ad8cc91c160b8470881e706920d3c707811b1c01079e86f87f5108e1fc4433800500221fcc1e98e03072e05742c4859f1c2e130c62d890080830f440f38e0d13f201047008e1900c6381464e834d8972063429183cd001e37ba0f3ce2108b2384c70c80631c0a114c70a87fd0d8e) (ReplayFast.packedGroup 6 0x3de02080651ad503760108e01008235ac0288e110332075470680f71c120d3ca0f8255240a387c06e8e0681ef075470680f71c2201046b590951c0e00d40108e0103320144bb18e0b230e0b4a0eac0f7008235ac0ea8259049a087c70381dd1c1107560208d6b00423804708819903aa507c70441d581ee01046b581d5006a381c0ecc1dd009e02c411c41d5804238047088199008235ac02890cb01ee38440108e01009e02c403b8001001a382c0ea8e0703be087c0ec878d217e088ca528e0884470d3c114421f809e02c40208d6b049a08e470441d9808201a46b541d581ee00847008e11008235ac12c81d51c120d3c48a41d59f5e03de07b8e108213181c1cc40f781ee386207dc1dd195d03de0208d6b004238041a38a2281bb018c45987810f1a47aa031c0211c0201046b580770016382c86d947b2062384c3c991268043018c08680dd00c6013c0208d6b0042382407d873b0211008602780dd019a381403181d51c2a14f470e81911c3212ec2998e1b0bfa01046b5948301ee0144010844314b62c6c4ab82211165008602780dd019a381470c806303aa38542998e1b0bfa14f4a418e1d01ee14640208d6b00a2194c2e48e170042088c1138a1a83ab03dc42c80630a324c5c710410981ee216402780dd00c6146405880411ad6313c07d8653277a14e40ec8e1481ef018c02780411ad6037407b8e0901f61cec3c680ad000a313c8ec91271c0e384c84a81dd06de32ba07bc78d01ba38640318519008235ac0f38255048e094470f8e071c1e449c709947b1c16112c1688e150972455c402890681bb018c0848e150a7a38742998e1b008235ac70680f71c12037443d8e19097617bc65184da8213383408480f780c6013c0588c4f021a03dc70a85390a824ef207bc063021a383402780b1008235ac07b878d2f1231aa07bc063021a383428c804f016201046b5885903aa047ca528e1b1c0e0964bc480f70ca607665f8843483ab2164031810d0a32075470e804f01620764329823e83b3131442c843483ab018c28c804f016201040028c4f0a6e14fc913908f06b2090425c8cd480c7013c05880ad008235ac0028011189e044c65980631c2a075470681d91c120dc41b2837706de384470782cd04c632a43c68795206e206c177821f1c0e07746578e13247e194c98d421f85360b341a3804f01620a7470581e505220e5c1e541d980c6385464b81d51c1a0b2c0208d6b049a018c70a8cb30eed07560318e15000a00440898cb3068e01046b581d51c220dc41b18e091c1e0944035878d217e325c11641d580c638540028011022632cc1a381d51c12325c02780411ad60b5c9028e07019a38140c78051247e0f3c7098e1f28f60e3470541d5809e0334702818f00c638540208d6b1c320014008811319660d1c028836501f6383c329923f18ee384c70b8cbb0f1a1e4471090370792281a031c0050022044c6598347009e01046b5805100c604642248e051c263864067912719721e343c88e17206e0fec0ea8e11079228620eac0050022018c0208d6b022632cc02784490232033c65c8e17089e387c1fd837108063822031ce1900c638820a2c5550aae2d92031c14500c638320a2c0411ad6386c00280110226013c05980ad189e033470281330bfa0da41af8cc32bd6484c3c6825f005a00bc0324063808235ac02782e9019e045c7078263028a01aa027c0411ad6018c0278e09049a388470c8145008235ac031804f1c12093403541bd806e01a209cc18d1c0904260ea8e0881f3208471040b980a24322027c0f91c42018c70c86e1097a0b8c705807705ce3844163805d008235ac002801103b2381c0ee8109017238540278e1d01fe194c2218237022638040cc8e7c809f01046b58051000a06742ed88b3005e21dc02740b9808235ac1798e1f0272194c05c8069028b1e5440d92cc817349440ee805d008235ac002802f006e00b4709841308aa45a410b80b911b904e61798e1f0dc204e40de4109808235ac03180f9058e0b8c70581d91c0e077470c807700ba0014627826704c6387c70782311c2a087c0a28667021108c60208d6b0cd208c407f8e1c843f384c0208d6b00c6098c70780f9058e0b8c70582e703b2381c70c842d07ce117c10f925106ce1d9a10fc0411ad6014432988e3023e438c10f8e0083b300d412c829d00d21e5440d82ee828b01740208d6b000a313c12c82631c0e383c0ee925106ce04260268647236232ba07cce1900ba018c174801101f2387c06081d9028a042470a41d99c3e07642208e1483b3018c084c2f31c4103e603180411ad603e470a84b90212194c71082cf0dc204e40de82591c0e207436a41bd808235ac034802f000e00dc01a88e31c26381c430864703ba206c10a829b05e104e637084b9008235ac3c6879710b2220440b410980c60ba40208d6b2636381c01a825900d21e5440d8c931c41040616481bc81f319a407c4063808235ac70680631c3e042470c81391c120b7c3348100827338646448e0d02720b6470582d11c3201046b5805105fe01dc87390f727520d1c3d788b103b209a41288e0f0212017c002801101820b84708834f1c02044c08f85190a7a386c79a8e1c85ff07640208d6b04d209447078e0d0212017c00892df120d076616c8e0b03b20b440208d6b04d209447078e0d0212))) (q (ReplayFast.packedGroup 6 0x41fa397c72f29c92486029896e923f0ba4988491d8b6e1fba48dc3852b7524562f294369227084c10b81df2f29241e062925692070314a3042378b3e08da480c1932f0523ce2db860e91cb0a7cbc247ad80a606643d643f387760f04b514377821a0ddc1f948dd8b3e409a465c19d269522ae2da85770c1121ae2db918e90bb0b9c11f47f38c2619fc2a987f2909715f494c48498bc216bca2892d12501211e30985db0cfa54241ac48378e625d22419c7292f41208635386f08fe71fcc825481d80e2021c067481988ca467c231481789da5bda40ac41f0a2520269b18112900f16d42bb9363100b5dbc28848018c2619723fbc7f703861d943b586ed0e021ce417083e30fee16dc93f882f242212bc02580c527751ff620287f329611fe638d92ba8fef16dc30547f587be4f023f9d33511111fc6276816f23591fb607481688fcb18e49a986d68fb72ea4aa28abe8f932b04581838517551eae39d85488f53179462f47a783524e223d2c0c10bc6317a3c0c5e30ec91dfe311862705311df620d92a08ef75f6490947778d0a57fa36bc30b06611b3e1dd814d20851b2e2dc860e852b0dec1be82e705291ace23693b10d651b1e30983588d2707ecaf4466f8bc22a3a336c7fb04d519ae086909305b259bcb5842f3878a0bca333c30f11d1198e25c84d8807700ec2059769010119860fe88b72106193658486388c770e4499445db8aa252c22e8c2132242085a1e5cfb71ee6090c7cf424984920f2a1a7cf3f1eba0d3c76345c9831a06e22d5c711063e0c74aa145a1861650b229fc73528ed14ee20d86508a7319fca01452b82aa056c0d585a28a1737cc24b8df089bb0b9c8eb44a3818a026a248c4b30b62124425644738d4e522a19bc0cb066d10de064938a88471cd43b44421835a0b9c1f14419a3661f6c8d2440381aa1eca0c2c04903090fee20295f287f34a0c105864e87a707ec3468990843f1d7c10f92ad06850f4627d84f92015094e2b89166849309241298dd8879f56c456f43cb8492376412882451b950a5e0158987052d0f260fd82ef06650e6623f86be871b0e341cc8dbb048e3c9a1ccc259048636e21c6cf1d1b6e093478d438b875648ea1bac027003608521b9c1b126d50dbe14483b905850da610780f686bf1014b81435d877a59b21acc4050c6d0d2630d869d08410bfe31186792ec61af2179c27107350bc61e0818085df4d4c31d42d9808a04ba16bc1fb26e90b4e1de92a2859712cc25783ef092109de10480f684d3072c916425f899a4c1a11bc1ab2bf108c60d5815c845b51dc82f4229861607f4bde827329520594198422789d6108a111c0e927d2142a10fc417085259b20f3c3bd06324a8a0ecc5b103ab1c74b6a41398832391a080c41d0a261c3c95040ff877e0d0a07dc7b501dd03e6147937f23cd03d62a994b081bb11fc36040ad84120d0a033c3bb00c71c6c90b404f897606744594041894a49e2010c04b2d3100463838760800b12949904003800a0d1c06e8e09000634344ee40058006019c0018c8501f2384406e8e0900c6008470080411ad602b402780050022079407a8e03226e00bc01a8e07218e0ab4b9440f9997a000a07ac3ab26164b040ae85b312110376658800281530e543a7812a80c7000c669800300c632f47084063800602a40208d6b01ea0d8403188cb1c1d02b6001804f019a019e4fc8e0c800732cc0014063809e02c40ee823b0e7a02b40208d6b000a313c1b0836b1c1e32bc1318e1300ce3832001c04f015a01046b58005189e03740318e09000603d41b0836b06e6383c131825d1c1a381c0ee80fb00ce384a07ac0211c02013c05880411ad608e411f90971c0e09641308e0d1c3e03343348e051c2a03d447240f7862a5cd2001c0211c02000c09c800303ce1e5440d878d10b2008470081931c0603740318e0901ee0754706804f000a0d6407c836b06e603fc70a81d91c0e040470581e526164b0448f82c48203328c08041d9809e0d6405880ad000a313c0ee80fb1c260e2c0d940ff809e0d640108e01033638740c98e03008235ac62780ff249a19aa07cc04f0006079c3c687ff004238040c98e0301ba018c70480f703aa38340588011258a382c07c90971c0d03e60e98cd6800703740318e0901ee008470080411ad601448658003006a1e04703834703b103de0108e01009e02c40208d6b002201dc03a809f0002002c7058e0300d20eac3c687bb2342436a031c0411ad6004407b8e0703a2013c05880dd00c603e43c690bf04520d1c3ff821f1c1a335c705822b0042380411192c5281e064c70140f980c6079a07bc21f1c1a018c06e80411ad6088c07b81e70f1a1e5c85f8881044e03e470a4227809e0084700818d1c0a0d640cd8e1d0326380c03180b3015a01046b58005189e49341138e13194609da113c04d07da00b40e79029045614ec329919e81ef018c07b4223804238040208d6b00ee01d404f8e0b1c06514c3fb421f80c603740108e01009e01046b580cd1c0a06343fb834703aa01dc03a8c5083ab0084700804f019a38140c680f7808202e46b5406381ba0084700804f016602c40208d6b00a2093440082471c1a387c70380cd1c3238140c680631166439c3c690e3224e03dc709800700061e0411288e308963852031c0211c02013c0668e05031a01dc03a8c5300c5) (q (ReplayFast.packedGroup 6 0x3f9c7e78fe90a465f4c2638cb681fb115c226804503ba01641a380fd1d7e3f9c7ee8523228e5b7c3e284130836218cb8f8fe32d32324ca40970f297208ea07ec34708ae11340ee804500b232e4993823b2d1602fcb6f841308365c3c9bf848b01a203f47f08fa51f9612f40cc81fe81fb0d3407e90db0a4606647e8434d8972014c3e290d710c60b9c291971f1f4e18947e642e780a63eac3128fd0800b115c2268cc3000a0b9c65c932685cf113422b8cc3000a0b9c65c931a85cf113422b8cc3000a0d1c0c681b501e6011402c82c705ce0b7c65d8cc1069a034c7f28fdf1f563f4425f81fe800b063402981dd2ec6425411c909724a202c41638653197a0d347ef8fab1fa23fac25c80770dc2281c86890e305360a7c34b80051d010d360c680530bfa0d347d28fe100ee12f485a94269987063422b844d03ba3afc7f38fdd01a6148c661976304723ea4163807721aa131c7f44cc3889a3f7422b8fe70a463afc74887c510c65c7c7f181b501e6011402c8cc183ba5a6418f83ef037e5b7c096864508360d9c64987152e1e13ec93c4697886a1a5c2918fe4997b3ed47dd834d1f7932e665c81dd008a5b7a65dceb31d823afc75a8eaf059a0d3265cd481089a4db265ac1dd008a01641dc94972b5e085c014861f151d0c0606683009967183c0d286089963185c36295f699530e44399936e895312a492b4ca5817a1222651c1cb019d2fb65f68c1917fe15445f14ae392de5af45714c9d8c56325e14386bc992b01a48db80330005324ebb193270e7a59bc9ee94cd091e3554646c153191313ec0714c8780ea44ea642c1a90752600a63ed11f0e9531de38d919a98eb3f6c7d186b11fa9011e023842a98db1c2435e4c4f9f925ccc7ca45a9826a16a4627870f2e9d313e62782e50d7931ae2eb93968b5316a406481a30399313e06481a300b2030402c87a5890a1e922d4c1350b66313c2d485a50d871c3c35e45a9826a313c2d484870b361b0c388862b00b204d408a80e300de00b2629c4bd1a611b0e09a8c4f0d7916a62d985a90e1e1b0a627c5b3086e12142d4870f0d7530ae263923e961303cc0974ae3806601a252dc2fd1f59289603b82c921cd28463538ae32d764dfa4acc40512b20d624dfd23b1d4e14423f6d5ed1ff51f5e25790b909551ace27481370d651ceebd285ea8bf30f044e545f38d4e1ba22b9c3df26d50e762be813882db1cec1ce816d22320f041dc875f0ae62ccc4e08b97172258345b480e90be6576c5c745f38c2617e45184573af9a0f0439d839d02da0ee43af8573171a26fc5c38b312c1a2d9c07485f3170a28bc30985f983f61a043f245f38ae65f340b68b8d11be1a9462945738ae605b42f98c4f16e515ce3b9875f0be658345b8875f07720e74b06873b165a2db4515830b11be15cc35287d716d517ce39d839d02da0f041de83b905361dcc2f985f9138a272c4d789c90616237c2b986a512fe270c3ebc61303f64dca2fcc75f01d241cc441888d20ca1f5c2fc8a11203517e609b90890bf2572a2f9c7730e760f041dc854f0fda1cc49958751070228942f986ab1671289635589c88be704dc58496d70be656e440f47ed89fe1cec0b683c1077a0a6c80d89cb026204dc63590fd078a296c39f93392b96227c45288230fae28943f68381036a329252dc16d0536406c39d83c1139604dc27f83bd026231ac87e83c50e6e4ce4ae5889f10464e7c5124a118c7615cc50889af1856296c631d33b20e51cee88c83bd0e76539a624cab7133a04dc556473b8ade3122165c75f05950e7688c83bd2c160e74a91469f835605621ced11902da0f04be6960b0d3e1cec1de829b20362e345cb830b026e318c0988b7318d60e741e293392b96227c45288870fae41cc2ff87ec98d720f441f88870faa228c83987ed0be6572a631c16d2c160a6c80d869f2f9a2e3409b830b22321d7c27595250d324dac9cb8b9f078a170c87e906b147620f437c957a98a71dcc5c54c4f8ebe4a5a34fc3c1223205b44e589c111be1a7c5f8c773139105b63b88c632f9a44645c1875f293a2da42718c530782270409b8c4f17e21d04a9297e316b231ac87f881f104e41943ea888b24c64cc40b64c6ba2321d041de965698c74464ab9911918c6319e3a088d52a49318e88c8bf1189e314c62a8b910c261f9462dc1fb146131563a0867b0dd25492629d119077231463b88b32989f1d04624d119077a548a617c69d28410bce9e082f31dcd30ae4d78aad01d24a5c5964c1d883602aa60dc9c10aae26ea5f8d11907820ef45f8954b0e8203a4a914bf1a2321d7c3a092972a512b8e5718648978b04440714b1b87da25ca584c1372dae415c3f64ae3a50608343284a8fad76550a52dcaeb2e9a2ab252ac05f08c529364bf868f1391289609890ff1585288e18582d694370c2c9ba4a198e220c7caa145d38ba6558a508c3812655283e92b82be8d231c3438387130d21282606d8c828a5714ac2d449ff8ee62f024fcc18b2ff1094e39d825293c3062c90349dd88f65db24cbc3b92969175639085d4923f093448f48ad892a22b24c8c57d102910de02c8436884312e48e6437186e210824c3c2b520f902b61de80ac92ef188cbd149738ad25e6a4b8c51d2e4925be0b0971c92d7159494e45f18e6e17c24b3c0731c5d069e0d3909c924b16d4b46492380b2) (ReplayFast.packedGroup 6 0xc5c3b390510d790a6614c8def85ca1d9a6ecd0071baf005c3764dcb88ea03143eb8dcb0129374e2db95630c1e11d4062918d0fae372e00f90269b7b024c1614dbb803251dca874db985ca07b468897769b1716349d093409b070bec0c1c0c70305253635f894d0d7935e600c939726d606c439a862324863b9cbd2854b25ce5b2c17c86ec9ad742f41604d67861e1c9446c4d618c46490cbd2854b091200acab74d558e121d9a441c46d080a138c6aa867b2852153ca2e888320ca57742c64d55abba1e2a698c0272be934ae9e58d258a96490a688c70b1a1f2fec3b24d0d8a965eca685c359061e4ffa008c3b9002114569bd85149a0702749bd80490155335e1918107191933561cc83ab2ea1334e0fe949081bb16c423f80dd2efa169a668c01904725ce40164c4f8e1249ca52ac95f0e29258e0e792da92bf00648ba49558b621d824a8c2370d7525363149740928b0d84bb14941875605622a0c5410e7a111a1e6c0cd0799142e2858d78927b0c24197493389c2199a07fc0ff0e2655f21a9c243186908861878221078e0d4a1a7c34f068524ae74e8d8d049a3a7a493cea31b26091c74f49179b8e23067a28f8104b2374a2c0c6132bc90aae03e82aa8ad71a04a0044318d0250521a7c71329090cf62d792a48497091c76640b79b7a059c6c140b5a17e1e348af405f897210c202ec30926e501663519428804b0efcabe8713067d008e1258dc080330064a058962803300643b7895e8033006498a89548033334c02c805f00ba245c00c8023004a24ac1c4805b9ec23cfc32d8f68804b01648178a5500b202dc05a805d00b624cc1f18387069d008e00c85810d4e254448b8059016e02d4a0481f9205e249c1de9203067a0f8cae740198032008c2c086a7042a4f8410b924703e2334c0ea8025127a3ff4b7340258b021a9c4a8867b19a64afc45e888b004a25042da96e6804b160435389510926334c27f877101ea00944a6856b128916063298cd30e82596c02c88c11266334c2c08917071224ac52ac73927c524de20287f29183334c02c805d26ee245a2c0c05f00ba313a02cccd112be335402c89632dfa418202cd6e719aa0e04668895f262a255402c858114aa258c353891712a22304495839528124f9c29c830b126d23061c08cd112be4c544aa805919aa295435389510c26245c2c089630e4219ec02f845f080202d402e805b071e18dc49988b51176089441588c111f617543a59119128a154c28e851b0a4625043c28ed306a2529c18785d7078a071cb6789371fee522266accd50b06253266accd112be1dc4669c9632dfa5572668d40b0ede258a667c623284533362a9904a999709646eb458180b21aac2c08a54998f0edc7fe401180224a3a114c8b5117e20e440988290451330e2768ff694bb1dbc3b88a5c8d230b943484cc18ee62d4265ed327293d32ee7a6874f1ead15ee354857b0ea132e62de8516996f1c2494241018afa040265ac3e12f4d27f624b88e086ab27f41aa4c939c6638fc0b381611c55309e03e8002821f0f643b3400f9bde003c0874c0f80e601e471c4bfb8b361334b474bdf8ee2303a53bc0f314ee1b5625e82cf0dc21b52002c00524a20d9e0ee836694970ee41d64a079182197a3e2ca3f17821a2c5db47ab896e125c26b910701051d5e1f381fe8d2f575ca7a437795ee2e041c38a2c86d71dbc51c4005800a4daa0ffc057098e4392002c005008a431c84b836b03fd0d9eb4593c0869713a45b342e780525162171c715047313ec27c802c845f2bf45cf8387146507fe9b6834a800b1164002804503ba0164171823928ca4944b4586ef0ea6299c209966f03fe048411741ff83ba016422c8005047249443a994650dde299c9bf80452d160b8c22b81ff2d8a1d9a11cc459089a01141738238869b154c2ab8a4a85cf0774a4091692dba085a11cc459089a01140df80591fea3a0ca8684592ec6425c02282e722d232d40ee8239212a0b8c0228217077a113422c8e8301763fd422b80e3069a45bc16084a501760d348b7935903b205621a6d6f725560562173c44d08b20b9a171c459089a0774022805902360b8c9288e8305ce0d2e0ee9169042e0ef419f42e3adbe04149bf41ff837e0774b6f812d0c8a28649bf83672cbd03f65ce962f1755001622681dd008a016400280fd1db6046c0ff8f1901b24dfc8b48217077a420419f8e8324a107fe02281151e723a647e7818f1d7e06fc0ee816103fe1f1c8da41ff82c203540c791d3027e45dc7d48589072e0b8c99397630efe0dda07ec0fd03fe001422b8045037e077402c86ef069632e499396df0ea6191420e970f26fe59a40828edd1db23b5c76f8ed50d621b846138bfb0aa62f7a1a5d09726d64942173c6452b3107fe0ee804507de0b9cbb1823924a202fc0ff9169042e3b9c1de848b094a0b020ffc3ef03fd0b9e1f781dd008a32e4993823b017e5b7c0ffc41b2e1e122a07ed32319724252079c4bd0dc2136a002c457089a03cc00280fd2ec6425484b92511fea1eac1738fdd1e6e3ad47f08fa51f96048406984bd03323f041a581fe85cf1bbc3298053069a12e417386970a4610d487187571d5218947594757a28e5f4c7978fd31f66048437087571f7e2ffc1c38a4e8d2f3cec7608fd1024248bc7e342e789721f1486b886305ce148c21a434d9d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44862318465087a10aa774c5df0387070c9164ebd9d2a0ab4194414f877200a400d8edd1d7a0a040a780c09dc70ef410591090685151e39b80c123f617a42a34e458a8e11242a640f181e22dba720ce451dd23904771511f8c2e44462368fb697d310e42684bcf97d22f3a587c3dd2f4d24562d889148e431c8458751098e220c5c18c91079d664a8287bc4e3268541a62b89648a0af41a482b50f5a99e2afa646c32319193e7e2718f9e804b0efc012833f083e104476648cb877e3b3419f41ad836206b42a244c98992232a4d5c7711355110622085eaa1e72a140fe8b6a9c9f01f47274fb7861e3eda587c7230e4a2c3a4f1c77113c543be074933ca1cb081c73e50e1861e3eba642c5d7190939e62368e78990b32143b450df829e52ca86eca8d173609cc59a50db8e323ff27aed2731eb9436627b8e88a19b16b429550c5adae03a43d4c7a9104d4206a8e8aba90971d7c42542118422402420e857d210142f63fa87390b6a3d2c2bc822ca147409c3b2509d8e461c845bd50738ee22a2a760c5dd018128668ff8764882b1054324468787c244e216fc76f13910846a5b8683296e0844804867b0a1e0bf462a85731e9614fc06090bd041e540c9c68071039641ca111d32705bd0846a5b8683296e4334a5b867b20121c6434390c52782436462a861b07be0f8429f80c104225aec39c8a1907b23b04851909d0c9210043a2876f16722dc411189c884231ce410885d704d14366a5b8683218a402433d804d0c361922108d25b2126084427e9028a19b28143478ac0a19701240c350c5a96e431434150c9a8ee3e8a862d009217b19eca1050b99fd6549285ac97f144204dc51750b1883a1942343d4b721621a0e341868f0d0e2e8a84ac77d0836187c84a50b1a01219ec2219480a0371844a80468394721a0c51a42df84760b7c15e434d869a406a84ec3810b064272857c3bf2b7d42b673e96cea1570f0c3fc50a5a64e1af2851c67b1d663c6432450a1883a564284fc7712cad05160a28b770aa62da284ec10506fa0014097509baa6a275284ac4912ace1bba847d4d700925d7c25650899f8a20ba840c67b0c921c3c28942278ad2089a83fc0b3017a07327a5c73907c23d2a83ed37b2d861192839c09d019d41ae2d68760a0bf19ec82f50698cfe1a3451a505f9d2a1bc282bcb990d0e28ca827c02b003e08520f6c1ed0d7d40fe73e8714941b27ec50650378e361c52817c12b06c604ca804d4b72011409691d8714903b3b640608e9510392f3e98f8bcea03729042aa8a42a02f0f7c060501586f20df41ea91faa01f11b45aa500d857a3f1c160500b8b72070430750098e823fce7f0868901f93fae29f85731f45304e3b88c129f4b3e9487f4fa38b0632cc7d14fe98b5a183a7f1c31f2d8d3f863b78b9c8ceb160c70a4235846a19d25efc76f17bd1a5e76386969fbf110c4b94fdd877256027edc31504ee4a3c0a48e189faf20ac48d4fd589c6585487f4fd3890e1aea7e8d6790c153f3e2db81d49f9b0c3c1398fae9f97171482d4fc78092085a671c31b035e06ac671837e9e5f15fc7974db99b721d9a7c0d3971f024daa7e0c2e512993efe274856a92a348c43b3876b0e1a1c244a883ae9f7b1714274905a9f770c3c9574fb784e653b27dac4e91f4d3ece18485389f5f11b4274813720d2164a7d6c5b50af25b3c3858fab99662b94116473b878a41aa1b9d39706e61cea700c5dd1c013ea66e98ffc9f4f4ec49a04db99b7225327d2c1372b89233645a88cd2c093e8e82e80c09f3f04dc7fd4f818362565c1f14f73816240527b0c76b034626322f3c5e7018135fe2de92ab0a2213c4b334d7da052085a285c50b1afe125424d8d7c9ebb5a6c0ae8f4b8bbe1da26dec3c11b793cee15e82c3018e0c0a79cc5bd0af2563279bc4e11c0d3cd60ab837501ed38562dc8e149e5f0e4c80c4f2d8742253200cc01929a50b8e00c82e28473006411c469780321a5a508c01914212a3e00c8a8e9433006450c466b803219aa07cc01901f116ae00c85aa86bb00641ae43d180320f421fcc01907f1097e00c825e9e5700649c74f27803251ca10fc019043d08b600c822c804300640104caf803232ba78ec01927c93c6600c92829dbf0064a7b4edd803256ba76dc0192d653b6600c95169daf0064b1c4ed580325a62769c0192d053b3600c96729d8f0064b374ec180324e8a75fc0192b413af600c95a89d6b0064a3a4eb380324dfa757c01927153aa600c915a9d4f00649844ea380324b9a74cc01925b13a5600c91589d23006492e41c180320702744c0192015030600c80c0805b00640164e7d80323fca715c2891c5538fe1e292309c7349c414487110e121afc81c82370ec938ce2cc86be9c5f233c4614cc78e3a331a715c94d0ec938861ec91f69c3f006439b85f10bb247dc2b68ae507ba03040e5860c9c3b1cb48884e1b8c52445270cc95f24e1385e2eb928a9c2b0064b1d4e138d022b523d4c88b0a0d1e9600c847f0f4a38443d4950e9c2311fc1cc941d03da1c246f74e0f8136383606386ec8f4b006405f80b3017a1e92705c76b0eca1c2c38487390b4a4b1435e4e098bae49cc627876b0e161ce435e92c52e9d381e30987272981381690f85a69c0755b4b1b4e018032177ca874df38c2653ac95f4d6783be1af241ecd67107a0e7a6f8c70d0e22) (q (ReplayFast.packedGroup 6 0x452c65c882d118623dc3a58a2b11aa2db4112865f0a3a148c078905b06a2228459683c511a6556ca4b4cb9a2be0d2c30a8725060a22dc333934721422cb2595d2110b0640743c38cb8900b5d7c22f434bac5a0d2a318c43d0baa00942bc937d0e3a0d3c3188b7913862e147d68fa921ba2cd48708b5a8c6315e439285b50a22145c20084df060a4e448ae88b5061e41949be839d0af216d428884df24f6170c3188805201e1632402c6312f263eb459546319f5a2cc21a7c5b50a2213c4389870b0a2e1c741de834f040632ba21ec741273e201401286311576270c5b58faf01d2209c445843c8c630c142ea88050e4a44ec8c386311566154c3a58fff22b518c630a830926ea18c4879513b8ede1c94182913b156a2acc56085531c062ac43fbce010fed44ee30a830926ea07ec515863114593ebe55d89c32e9a2daa402c741273e00942ea85b50af21c941828805230e0e749be94850a2e137c200913b22ba270c5ad8b851f5a43747d78b34a2773eb489d48058ede16d42bc87250e82521428b84df080245448ae8b9d225a2014374839508b204ba8aec615214d45462da871b24fe44ea2ead18b0e821754527c5f32a4917563a09525149e1c9418287410ee255cc5bb86150baa0514a94874b09c223dc47a866720121fb61db8b328bab185439283052dea0e745c18b5909d211b48a888c311ee1d2c2ea8a8b1f6e2ccc1db831501ee411c8ae81350fda4d1a2eacb5908da13a430a8725077a23545c88a31044a175428e9793241a227c18388b92c31454630a8725116e199c9a38b33214307c407b4cb988be1a84baf4a4f8e82293c1c29522949f1d04a928025060a32e435381010e4a05143a588f70e82548c84181450e4a1d041849529149e5d344de501b83e24dd265cccb9060a428480d8ab90aaa2ad2850cb8f0aaa2de280dc7712f6a28c265cc725060a4542527c88509c2412c80d88e889631d2c2a997c6862f24945278203069d0096abb918b096200940a2877116d22ddc27083050e4a1d2c47b888511ea1d04825952508021a649508b910c222b9c3338ab916660c840f3c20b03ce0b4c38883171d66193a258c0250ee20c1439281450e9623dc46788b716d22ddc5c78e0309c218549c8934716b2199c20081f1166612c4b134025860a00942a7849d1972428426f84010e4a1dc4ab980670c2a2ccc18790a6a3170e1c8b54025860a1c943a0918b11ee1d2c3b88381004a5b028c5d5910802205c45b889d272257f48508b5b171e2de49ad8b84a3070c145458b77230647442de85af16b227045c1807d08da45fc35396f30be241f4a8a8e7aa30f2ad4543963516f114ee353853aa30b082c20e83f8a2770c2489d5183a93a2dda8bfc7410ede39e45bf517b83f62b828bcca17154e2bf40fd9347117e22ec41488fb0def0cac37b874aa2eb0bb4543516b8ee228c28b4d027105d459ea4a86eca2cb270c59a90dd061e0e6c1cf83c5026a04dc5c2974f0bae4e2284bd0972ec6525a8afc5ad03a9457654581f914612a0e8ae81f9150a380c541515d9456380c51451518e9623dc8419150a2b74d1c8acd511300207e453851518ee21d04a919573146207ecaac514f8ede2c0a8a6d0532a5d452e5a9846d16cd451e2718666a28b2cb41398a84a2770c3c55645e98e8254a22f3c5e90bcd437e1df903ea15f1c7485741ef9cfa0a140f743f9877a4e0c1fc864f0e2202b2212c713084942c619190de99c70f5c6714ee1899a3b82642c70d190932de35390b0928306a44a04c0f8d5232da180c2e1060127762d889dc882b187c20a4a0980ea303a348c3a70d210db61b68a08a27312dc8b5513780a25ba21e9c38907a5314e1678c52a26b077cb9447f18e361fc2877c19123f9439625c91ce8b571a9c2d54ed39da65b6a6dec76f173a1984b1844b19b7a58fc258509b8ede2b02843c305157e2c043928309210e1d2a2abd09b0aae15544e8503f91ee23d4804c61509c25bacb0d4ff9a23254927facffd2a4932163898c852e9d3e9e39a8f27207d39e62b1952498ab13a43334425884a3b325d3c3dd07b60302211c3dd2ca6108a1a5c34b16c9293e20f90ac943b09c481c443d96f2141c5b543058ede0c121fbc73505c50c1662a91190b060c1450e81c70d950c16a5b8741149e52dc3a080fd0e3a52dc33d86830c360d245d3873518d610f438a81c70b720efc1fb8ff881ff03fcabe820f21c90ae615c830487ef0fdc7fa4bd7973a19fc5d14ba78ede52dc50e8c5520120d2421e867b0a1e160ca81907d0c361c743a2963113922e9c5b087350a7e31ac03e87152d1e39e45c54a4597ae1a34522443d8cf610f21a4c20f06913a0e51c8387160510f6741843d1d992fce1db8b38943b1dbc50e94b7158129aeb2c8714943b1dbca5b8c55143a1d04527d7ff01f92936236920c943b3e9c3b78745149e0844a5b952b143a2dc4526830921de10049b64a4f842252dc5814a1d8ede1d14a5b8a1d06120844a958c550cf62fcc346898914d629148778615080218c4a778a4e97e70c245eb89e901d25d3499e88270802222ca77850717e518c62a984e10c613e9ea5b8682964304dc7d34acf8aae154c56747a981d21ea4ba64a1d84222c843468a1ca263458cbb94aef86122bba896c5df24f544ae2b2929a9d7b0c5475e5125883e145a891c5e92321) (ReplayFast.packedGroup 6 0x941138025020615542b681e7223217548e885e90ee2552c5458b330d320c3c1398b910c2e5f8c3e08e9a83cf009411381e70baa15b42aa802502060c541db871d1d361cdc2f88b0f0b622b94060853b208e3fdc0ab952f0052191432196850921175601291190ada1554012810323a21754ab997cd0e8218543b8954b2a522a2c5998b83061e09cc31847c18b622e0c318c4e3026e20f22eac1e70ada15540128103062a0edc38e8b0f0ec216c479a95de8ba723545c8456d83ce400c081435d84160d0c1ae87112b850d76105834306ba1c44a6d4555804a446446743518e9623dc30a835083cf00940f38227a232549a0f3c103044e079c1138103004a0c142aa85d50ada16dc47985d31b96558a2aac2270206009418286310ba9089e081802502da155438c8ffd0e8215549cf802502061f04113816d2d6e1a643a085e90ee2552ca918b8317225d3427192748f831554012816d020616c474d4555804a44643e081031bb21c943a088fb0aaa1dc4aa595292a4655cc5c180e906124d4430a84e3233123eebe680248f830094081816d18ed18c62b683488207009488c810289431c64adf421faa361512081c305004a18c446788fb0a9e1d0410f8c1b02061dc45b48b5900fa549425087c10d321a9c518967d172241f4437c2251cc512868458405117a21cc250846d12b9087e46788fb060a0094318854f0ee227045458b5900fa21242f88b83091a11b44dd9297253610049bd84a11cf621bc45c93912ae6191c10f49bb804a18c446783050ee2153c28c91830ba923ee31888cf0642009483b8725060a1d04081877116d22d64599830f04e623ec1df952513761f0435391090d3228c4b3e834317220894b4f8f7a937710148ae84e312bb5f345c148fb919e0c841828631004a41dc3b88b3316b22da43a081030e4a54942ea85f121f21a64b2e8b911706185c2719110919f00943a09525118b17c489187ed9d2a1bb23e4c907058918c60128725060a1d0431887c9119e23143b895250d322e4451883870e9623d441592312f9a0f142e088330fda3a6a462c8cf0c621c64012856909d64a5c94d84170852087c76686452a5d1f263e48631004a1c941828741064241dc46283bf22d60e1c3a588f70ee25494a948b330d323a6c5c885b30c2e451c5c148c5804a41dc3e486310e4a0c143a087712a4a548ca9496c10d3217c43a58b9121f223d430b8ae72cba23123e4c631004a05b43e488cf230a3a6cbe685c0919f18c40128725060a1d043b895252a465b0451886990e962e4447a8225105638fc48d47c9804a05b43188725060a1d0483b88cf04165b6c1a183810e221d2c32788f7080222143e487712d4254a2467c02520ee05b43188725060a1d043b895252a4654a4b6086991d361d2c5c885b311ea185c57388c589c62e0a3e4c16d0e324fb2348ce952f720302318c0250e4a0c143a087712ae62d6431895291c060e1c51846318e4a15a42758513080228c49c883872af117563a087712ae6548c54596c12c6915563a087712d8110be0e385b9077e4904217818087f3082c1fc43f78c360fda1fcc3f92095141e962876a89631c343488766887b16d42bc81c7077e061c0c08317085f5b0cb254349838e23ca188c5832a06106c435901d2ebe1e1c22f41e78d4e1df429d86212bce4252078cacf1592155456540e588b2145a012c43d004a0e1c1b540258e4a00942ea80f1087a18c4bff83050ede2dc45bf84b111ee23ec462876f16e22724442850701ca333401f84e10aa61c942c181e72c620c44a81869d069202745b0807d1d010c4651c895d139225843178ba30c2e089447486670cbe0c4459c842f0eea0edc1b480f7109e436c928840d013a01f472f4631887a009439283050e8218c43b787c915822dc44e484b1210a5d323e8c7350cbb321438a463181e25ffc2ea43f988020fe221ec5f301e310f40788741045d10f6078876f1d0603c41c38631087a175401287410cba1f441bb8747060a138456a956b08022a1451447d18c6203c41c38a2a8cbb1d1c38e8305077a457c1a58a2b15aa3ff451440f18c6210f42ea80250e4a0c140788b7913862dac2a9874b11ee1f4441d889d119e1dbc5ce865d151a45941db8315198e03dc5ad904700fa04d40b595c9036a5b345c2465d8e3a0ef48af8ffd170a2d6c46a846d2b922e6409a81370c2e2cd435b8315143903c6318843d0e4a0c1430a876f01e22dc45bf84b109c223dc47a866717e64022078c0250baa10f431880f10e3a1c9418289bb0c6e230c47b874b0a9e154c4de8a87145a19747f48b548cbb07e49a388bf102622f44398615080a01f425082a908da1ac45ba865d18d62dea31bc615116e18dc9a3835908022a0c542cb2b0dd12a0e5aa8553150526ee38e830513762a1465c88f70e96153c51581f9268e22f445f87d510263ebc03e8b531fd3558c2eb8fa89f5f2a144dd82a904e24514a4b83b7062a0f741d981351e6a05ac0da8fe899732a1445b934703f228aa078c76f0e4a0c141de80f116e22dfc81f84b081e30ef430a871d0e4a0c148af834b01e232e447b874b0aa62dd47fe8b5506b2101445a915d20ca0c1c18783430dda3fec597813528f932e68af834b077a18541828351916e23a49a383072c0d03c68af834b077a185438e8725060a26ec5b28b671ffa))) (q (ReplayFast.packedGroup 6 0x2d6ea928b5b1cae1ab47e98bab173e28ec54a8b05174a2e0459d834b03f2381a7e9d6cf0af216d438587650bba183c090881896b7549472b83811fa60e745ad4fd3804a395c1c08fcd16b72e6c5ad4fcdad9e3f0e3878d110d75395e72b9524816f049409380b69f5f27947d5c9d91e6f15444ef4e579e6e0cec7d58bab21b6557c92882fd14762a544e58b05174a2d8c176822500fa395a7d5d2510676436caaf871d25763e0e2c1876f2c62453c5cd8a3913922d845d1807d044a397a7bdc5830242117a79bc3432a4a0c4479b8dcb804a372a79bc75f0156522c22a831108261824ba0928c8e870dd43a14d8fae5e363a283c5072e1d3b364f9877313c927fe4ff8bb49d0b19ec8f383049c0b297c58f8c150df227925ddc71d1c0a0dd45dd86ed21d64c14259804d0e75381630e8e049acf5c3cba091350ed52eee5908bbb0e12359a702c6bd2d5a4c0a0a8c3dd02a13636773939726d60a0c6c64def982a3cdc5f746878e721a1a603c9ed17f2301c8868c148f4f41947f645a79c0a1e9c2d34bc19bde32e25decbf917ba2ef42ed8c149237246c5e04e07861e381a741c54f1cf71f3471f8c23984622f4a94888b20962e025f8cbf1138139ce5c78773173939c65fc8bdd0aa23052737c4f7229938d671a8e85000539962d99267029a0eccba2828505c5398e54a8b05174a2d8c59d834b171a2ea4394911e9c7f2d8c2029528984718f498086131845388e3098e1789c24d826f3c4052c25372e54a89cb160a2d8c5c08b3b171a3f345d44db98c0e1d926cdc6c50d65363e385974e9b1b177c1f1421b84361d9a60dcc1b152935c600f870917ee317c35e8ca50ed5333635e86bf0c521222665c159035240ea283c75f0a0e1692652d05105ca0f8c0158ca498372d8c4e58b0516762e3403e8c1a8907120c35d4cb98ece475c3b24c1b826e388a5fbd7410d752fce3a087712a521f345bb81e717b71fcc5c8429792be0a5c0164bd792be3f4c0164bbb96421bb438496a30d792ee6ba084892a0a1daa5d0cbbb17ee03d45ed4805900a12aa5cdc76f16e2154c5bf4b998ede453c5b08b8b16e22e8c18784e316eb1014bf74b5f8e6a4e5c26e876696b73f845ad8b398ede2ce25adc7210ede2c0c5c58ba317ae2dfc18784e90c265094a1a4b2b8e6e5f34590cdb90ec903762eb8c4f1c2e03749c44a578bae16b452b8cd095d702ec1498acf875a06a41d94acb8b061d7c82e43ff8e161c241ff4ac98c520a5e14b86c095231384bf74a85aca639ba541c4e3214d29febeb82bc94af16b4a9b49bb8ee62fbc5a48b1f1822300460a830f13752876223845e937713a470346c188fa1b024aec54b08b9246e2028be291fb484c2a44531adb60824465425184a214c247dc4970cb62ee2128cd7104a239023fbc7f71ae1233e38e952f222a436205bc0b71b3520f66c682431b1d1fde64982471c81196658f87731651195ebb1970e8cab195432b86591f8519567c586551f2d1f0631582148e8751e439dc95f0d791be61128e408c6f18dc6f38dc9049a3d5a31bcf8319963d22318c4ad0b810a8679f8e5905423dda305ce651ce21ac473945e9855a566a131c26304ba094479e45d5806600c400144918e26144a23aca3f08da295a21ec5d9242910be700860a87f30fe45b5422d8b6e3d2c39c87f504590fe62a98b7886a31ce4939434f88ea558a0f3cb59080a2da2012c025160200948a785f303ce0094182834f07f21c741a8874715fa2bd488c8af709c22b542c1957715e616dcab18ffd03aa175c6e9435187f20d3c0f38025060a453c57e8af52232567c57b855309c21d2c1a888f721be0ef431b43f98e824e7c1a781e7004a0c141fc914f15fa2a9c57a91190fee567c57b8a7f0aa61984b1b43f995e62bf457a91192b3e155457b434f83ce0fe4012839d0af216d4b67870b09be158c9be843d069e2bcc57e89a915f23eac53f8b2115d50fe6ada81e7004a0c1457e8aa707f229fcb01830b1f5a2baa1fcc57915fa185455385b50e3645e43a1927f22324aac5758af715f20c2c27490a70802249218bc6172ddd079ebe08025804a079c2f99644844f160c21741e783ce009439283050e822e6c113871d062e551cb22911920063ff45be83f916de154c2ea88f709211756953840115090fe62bc937d1ba50c5e01281e715221c94182874116be551c88c8b7d0bd215e42da937d1e7252147d68b89138e137c3858b370eca01f409b85c30c1e06d49cc4227804a079c5488725060a1d0487a8abf061257bc0fe86612a8e209429c88f711762e843a5941b28be153c2008b7d0aa62dbc2da851683cf0c5c1de871d044e3ff40f34317804a089c3b88b930fee5912113c025062e079c113918516de0fe488c8b7c87f31c94182855307f2222c47e84918baa1d2a113c1e7062e009455f8309044e43d44e396450d322e8451b822509222dbcba680e9103e421c4158553123658a45be44918ac6124218bc1e722320c5a2b6c6f90a110c5e0f3802516be2e6c392830516fa15b418b85e996de154c70185d5870e28da18bc3bd0af20c5a2b6c02516fa089c4e38725060a43d455f830909222dbc2aac5531c0512465be871b0af216d493f8b3725562e2427481372d9e1c2c3b285c30e761d9a113d57703cf0094954410382da1cdc2f88b0f15ca3a54bf280c0804b) (q (ReplayFast.packedGroup 6 0xb2c187846916e62d8c71f956d105a2e94187861310664d7c1bbc4e106ed11a65348a51148e0d347118a3e884b01bc16c82ad066a1e941a2871d077a41ac5f9439f8ece1dac38496e2868b082c23942d98e3a01bc1de82ad20d60cd42128a67068a0b2c1cf846908d614ac16c8b0a8a571c741de906b03b20c3c5f68bd30ee627fc60a8bef080a2a42235d4e117b111a61cf834505961c7403783bd055a41ac19a84250cb21c741de906b03b20c3c5e9846908d630945ff891b0b0111ae3b989ff182a388c5f7446998221dcc610439f8e3a01bc1de82ad20d614ac1a2c33500de0ab438e83bd20d6593403782ad0e3a0ef4835915300de0ab438e83bd20d61d0c1a2872100de0cd4156871d077a41ac2128a67073e07643a588f7110a1dbc5ef956d17422ebc3098932873f1c741de906b17a50d1638e806f077a0ab4835846a855b0cd403783bd08d20ab42128a67073e14ac5cf85a7068a0d343198f3713c918ce2d382d917da0b2c586866711861e243b98c1517de184c112905b0a3a197a16cc2d916250d1629585a7161a1f041c08ecd0cb20c3c3198c191bde07c41a247c19d9a199c41688c30cb20b2c53387890f8218ce319877317fd18ce1658789026e171482d958b0c2618cc4dd8c248f830c3c52f8c1517de0894309865f06ae149482d478998163002333c2cb113a301c309866716262c648868b1e8b4f0b2c5868bdd17aa27645858bc91f962f32295ccc116910e7e156833508d25934037833508d20ab42128a670a562f7c1cf85a68e870e1c52e45a78e421d2c47b8bd30b4e278c30986ff0cce26aa37fc4e309c2276a2d3c7210e9623dc44e876f17ca169c3338b1d162e443458845a78c26304a295c46908d71dbc3b88b4688d311ac234871d00de0ef47fe83350a560ab453385a6855b01bc28382ac8b4f2dcc5cf82cb161a2c141878b63080a429c3098ba48a572cec235c06f0a0e0ab42d3846b0e3a01bc1de8ffd066a1bfc29542ad855a01ba37fc7211731169e234806f055a299a295c46900de0ab47f0446b80de11ac283c7110e1a4e1465c446b80de2ce4156c3bd0dda0bdc65c87090d7a0ab41a1446980de109630e86bd050e082c05582d306323aca19ccb8d13960b2c19c433580de0ef4bcc806f230a1c741de92bb066a2e7c59d8b0513960b2c5cb8b8d06732e945c086131f790cd603783350e3a0ef495d97c122d61dc41c3872106722ccc1878b83172227045bb8613044a13a437f905b0f12147c1ab4339870e1a343a588f716662e0c5c88b770c26315219ac06f230a1c741de92bb0f990b2e1658b130e4e2c92165c7290e562fe20f9cbfd0e562c9a037c33900de11ac234802505960cd44ee842503e50cd61658fe92a490b2e234846b0e3a01bc3868319190a16dca3b8ffd1f520cd41658db90f0e3f42243c5b7219111ae19c806f0e1a121c234802508d61e040f983190e2616bca5d852a867301bc28385a70672436c52745a78e225342283c06f090e4424a92448780de3214235cdcb08d337c4037443797fa305c2a88be0873f29741c391528683081c81f433b883a02aa15dc025175104b630e877c80df01bc19f83410ebe04b415d833b2a4a0e7c01281f2873f0dd45dd8e0b0e8617940228113073e04a2203ca4714de28fc52f8a6914ca211c528433b873a5bd465242bb8be60aea16cc551163d0aee096952485171544585412d80de0cfc1a0812d06ea0a2c15d82d924e6363cb6642d98e3a35c47fd42bb80de0cfc1a0812d0516413c1ba875f0576175c70495610b4e433215dc06f067e0d040968fd305171d7c703828b06ea1d7c2c1891d159632cc30482bb0fae044c2ee82d90e864952145c75f1c0e372c356904f1f9a336c2c1846512ba01143e086ba825b17cc0378341067e0c4409697ff0ebe381c0128e62825b083c145833b06224a3430e92510ebe557c6b385830052120c659815b022604b4097970f086e306a19dc3112ffe4944aaf8f828517175c1e8850680df2d6c7ff904b00de384401296f503e754a454a87cd20762c145d28b8116760c3c39486132a924cca037d04b16b63ffc1c096f5080e01bc01289cb004a07ca037c38116b63ffc807904b2dea101c110839f090a121c0f48e0f06760d0c3af8e0b0bca08dc235806f08d2155c7d58e0480df046c038806f1912030439d828b005911ae707954d0fee049c724433b8e3a0cec3a18761003a16543b5876520a231b2234c3430fee1d7c2cf8e0a83d308f4bb181e90d79101e203834d869a297c5288551148d101e51d87210ee2296451e8a4328d6380a1cfcf730553418c37642218d7e1aec3848bc083e72dcc54a8b05174a2e0459d8b63172e2ea4139830f0e52089430b84e10aa201f47db86ff26be11ac23488130f12210420382a904420d5c1cf81f31241412e2f9900ea07f3c64883503b804a28ea807cb5b1ffe54925d8c551176140262d685d72d9a04943044fff8b5a381e2eb916096b72d6c7038fe89f97184c7e54fe98dda559c85985eb0ed60b844c64ca58e3a372c148cb210e121af435d8ca50ed61334ba085eb005602ec1484e079c0e2d6c38e8d711fd23fee2c18fa89fd32d6c7038fd39b9635c66b88d558b6e1bb4ab3891d1f46482c6aa96a49ae31c7459087091ae21af4a3c83432d5a1bb456582fa9caf044c0954e078be6) (ReplayFast.packedGroup 6 0x39f422e8315076e15f4ba3841108b200b485886ed298a51f4a7f812a8c8701bc19b8fad016e117401280f7062a0b4c1db845d161a07c4376947d026a2d8c5d48b8d16e6379c5cf445d851231b47154337aa4a0cdc0378315016e0b4c356969d076e190c2c1845d0f8200a421c962100e22e9c54294fa8f83160c23291ff024248b222ec58308b9190e18a82d3076e45bc31983ed0c8654ca341c32902ad190e2c1969d062a0edc1408463024201c45428ec124590cde03780b7054f03dc1018277215a549205bc0b700de03dc928955f054e190c19b96a913962d8c5d28b05152a1d0c03e82251cb50cde03780b701ee190c153955f24a20edc19b868312a20eac4e58b63174a2c1454a8b81171a2e5c03e82250b8a39047308789a0fe407a1a2c3b706891bfe5758f34866f01bc376956701ee0cdc341464380de03dc05b83b70e3a00943b086830c8617043769567066f0cdc374947b0be6413c22386f98b06117a321c06f004a02dc34180f7076e3eb44a886e907ba1bb4ab3947b0bd61d943859746854f28ec037969d070202dc01287210c861bb4174868304e225fc5168a2913ea28ac374807d0aa619ec1538f410e951a0eb8783768c870edc7d6895107ba1bb4ab385eb0eca317c38593c72e8d0dde18a83b707662b3c79a433595ca432205bd52500de1c741db92bb066a03dcaaf9251016e28ec28383771749141e4e58b63174a2c1454a807d10dd02de07b955f24a25a74341836b05fa1dbc5b08b7f13922dc4549807d0aa602dc740433580de03dc18a83b70e3a1ab43218207066a1c542838aeb1fee411a283c06f076e0c54356836901ee081c38e8643066a1c5437f969d0c8e141ca92466793962e9437c8b048a0f160c283866702551bfe965951b075d0cd6a92806f2d3a03dc3568647062a0edc37f80251756009451d8ba517522c1419a874396c62ea42368b8c8dff160c283866702564b2c1d787632459199e2c18071150a48b42ee970f051a0302283cf7b0a964a32258d02924350efeaa38e3f18e90a46350952480df0a4403783bf0b660d1638e87608633291c5ec868b17c50c3e46783428573012415c429180de1bfc80184b105225edc187802511aa2e945c68b3b160a28ec5b18b9f16e61a0430984e31a150c3e148806f2f6e1c74a3884b120060efc3a18507068607c4187831917022e945c68a3b16c62e7c5cb8b730d021544af443198e6e0d14918430f80de0a44801874309625edc38e947120ae31443e695c10ee254a45c88afb1706079c309830f15050a46258806f20060a4401286670e6a4e5c18c85c31f0241dc3e68b8d16762d8c5b98a951752138c2368d8a8ccf01bc1488025200612c433387c10f9a2e945c68b3b160a2d8c5b98a951752184c3c447c180de400c14880250cce12c483b8ba5171a2cec5828b63173e2e5c5d48b810c2611b47dd4291896201bc37f90030e3a0a446f88d7089631bfc03783bf0f820b4c105870d0a0e12c415e82f719711f0603786ff077e3a6c2de871d2b7e1a648018291004a2e945c68b3b160a2d8c5b98a951752185c3c4c4e308da1ca47db429196560a423a1c6230e850c661df871d0b72071c92081811eba0c641a1911306e91d0e39a8b5f2486152c33c46ffaa4a199eabb806e868b32e47e0876480df0d140378737197248c432cc2e10dd90a660f582988c67336c1a145a788da0cd2295c2ed15290d161a29524877b09c423391c0868b4464037c06f068a0ef49cb936b036211a61f182f70dd910965868c0917ce30045e6842517650ef6a92806f18d601bc1a28fcf077a11a429586330b4e199a319c6330a5601bc1a28fcf077a11a439a86ff0b4f169c32c46ff969e2d045a28b3d2f562d2a333ca2716a21a2c5a5465980de0d14234852b173d18ce1a2852b230a2e7c59d83451f9e1c740378633077a169e2d38b048c6713b462787d08b4f0c3c5b189cb17022ea45c6872b0c2a04dc27495d28a575494037839f0689143e37f89d109d2274a234c69d0a1d0ef67e783bd0e6a1c743119397248641ac9b58bfb1a190e7e6c6802486bb5c3c34e97632e790d16037834526d64e5c0d883e305c21a843774345aa4a01bc39a92730672009439a821b19962eac0128a95004a28ec17e82ed13962cec5d48345171904e62ba8138868b09cc09b8efc86734e5c2ef936b07c60b947734335a70238bc3bb42ad89c62922037c2ad00de0b2e0128b0480df01bc1568335068a0b2c81d8025073e07645cb835d173e0ce459d435d80de0ab419a8345059640ec1cf83bd06b90e7e0128ee3173e2dcc5b18b97174a2e041cf8ba888631384212c55115a90e7e27085511c250b2e0128fcf22be2dcc586903b05763b8c5cf82cb164a2bc44d68b0716321a0409b906721150b2e1658b63084a0e7c5d24425880a18545a68b43168a0894340843115aa1e2c45a851d140d0e7e187861711b2227c5c68f9f13950d16a928335055a01bc7e78fff004a0b2c586903b05762e9430b834516262bc44d68b29160e366c58c434596760c3c1a283778d0a2eaa1a2c2250c2e44f416cc6c517550ab603783bd0e3a0cd4156906b05b207543d28345073e0f142128b3b160a0b2c18787cd08d22dcc2958581080a39c43098431116a20ac419868106ee429a2c0cbb1176914ae165830f08d214ac3408ba48a57)))) (q (q (ReplayFast.packedGroup 6 0x518c2f884890d7d054e2b880b681ef02dc036806f062a4b1c1db83430e6e1c740ef815304ee0ad476d84f50ae223f408b80f682a701b403780b7062a4b1c9d29731076e0d0c0ef87370e3a054c190870f09ea082476f8987008a07641058537022e0752105c12b2bf63b620ecc7370a5204940eac17d07561da20a9c315258e1cdc38e871522325cc4190861d130e03dc0e281250bce5f2a07bc17d07561d9a036c0b700de01b40a9827701ee080c2f084f30e6e0c5438e969d19ae00b49099451023e15320a9c06d03b202dc0378315076e054c1d983ad065253fc1ed81570036082c2f881d51d2a0304160808b052215a42e0415380de01b4142828903b202dc39b83150e3a03dc16982b50be20754a7c8153195e13dc08382531cdd054e895863080db1c740378315016e1cdc10f84f30e2a0edc03683b302a6178410a80f7044e413c9cb84b0844f0da478c421f80de01b40ec8a4f06ed0856037806d016e5f3418a83b704120dda036c06f016e1cdc572806d24d203da036c06f016e082c587873715ca17c406081d9062a0edc38e828f01ee08241ba8215195e01b439b87650dda53142b8812b0a7a117a105c1d92a49082630e830e840f087c2a141d980de387c05b41858936125472841519efe37441218de0816f01bc18a83b70e3a02dc0a88343029a16cc93383b32092061417182392c861ae49dc8e650d9d054605b815103b2081cb4e806e840f01bc0a8835d03aa089c1048203016e0c541db820704160ecc0a992cb0b2e1664016829105822fa475e4291932a240c095420b82a20d74a9f8226840f01bc0a8835d03aa089c1048203016e0c541db811f191a00b4a9f83b30b2e16643748765089e11541ff41f393962d8c5b98b9f080a38d20a8c0b700de0edc38e895502a21cd4103820b004a089c0f8840700de02dc1db8315086e1094827863306ea411caaf90970e3a4dac82287cd05224e5c2e18fc50b3a19cc491842d08ca153c1df81f316c638fc285860b04aa3e6c24b8f9883e707cc5df8bfd0a4e2f820a8c20704160094113840700de02dc21b815106ea044caaf909707a25a7421b83b7209e0c54319815107020bfcab384470846566c1d683db19921182211d04f2ace111c17481f1084a19ec2118e7a85ff1bbc0f88437076e413c18a86330cf611041d68e8305fe04ac2298071174e178c2688b9f08ce54a4aa38b631c7e4d1c61188bd1d2e21cc54e954f13c90bfe83f812105fd11060f8926928f23dcc0228e83025510961a68424886f4024b4e442594da28fc5328a4726ba2942203d6f5016d0fde1ed83ac85ff0c541db86331439082e10380b700de0c54105928f02a603dc10482fe841702dc03783b70e3a255410543d194ce1ab42838406841701bc05b8207044e557c84b8315076e1c74835820b06ba1d844a883db11aa1bb48318bf314760f4471983b287a30eac333435d8e3a02dc03783b720d6549217fc06f2f761cea105c3b72f31081e0378315016e089c10783b70416081c8238153068254941038227041601bc05b83b7062a411c0a98e8907a2175c2d685a309020bfc1d683db0b5a3e8a17fd0450ed5081e03783b7062a1c7405b822707a2187438a970f041e081c52b83f705fe25445eb928d07561214b4e96c5023e046c353881885ff089c037820f040e02dc52b9524844f03dc03741478a562eaa05bc06f062a0edc1a1814706ba54fc05b814706ba5edc0ea871d00de4ee41db83150686089c220820304ee0bfc84b81f1076604d40a48177005a0b0475e84251e4e1114a114425804a2c3437484390cf61bfc332866d086e11ac2c08de708491bfe586846709a2170c37f84250b1e227c45c8887257e2ef237fcbb7180a11b460f466d804a2c343328b9f084a57a45b1466597c22f645e693472bda164a220cfdb00dd051e17f822700de0edc18a80b70686413c1ae8321062a051c38e93b90dda559c2f5848918bd0d76a9282ff80de0edc05b871d2b7d089e03783b7062a02dc1a1871d0416089c9dc8e9b0b725b644a8970f07b60eac1db831506861bb415c82a7a0c605f2113c06f016e5624a92806f016e0edc18a83430416089a05bc0b711aa0a9a05bc06f2d3a03dc0f88381016e0c541db82a7198e0bfc1ae8e39004a28ec37486ed0cf60ba45d28ba9160a2e7cb0d82250cd9108e2a7843708d6117c9a3806129250d7605b806f076e0a9c63b82ff198e5a7407b909703e20e0418a871d06ee0dd4827827103be261ca3c84fd0dfe013402289510dd20a341d5867b095a1bb4233975f0d720ba4831845f0e2a153c38f835d0cce28ea1aec74b11ee203444e82a515110bfe2f982a780de02dc1db871d1fe902de05b88d500de02dc17f831505a603dc1049097054e0d74a928735062a0edc29f842315ca03042c1807122410d7607b8203041239f418a871d1f4e42c4856867308824e5a153c06f016e0bfc18a82d301ee082439a83b70e3a0a9c1ae86652a491f0646693468ccb1cd429f858308462b9406081cb00e204ac22f976f0cc90d7618a83b70e3a45bc31983f11d690bfe05b806f01ee01bc1ae837703be0bfc37fc315076e1bfc82142ff8e6a349417f435d80de1cd418a83b70e3a186c103871506ba410c5758ff68c871d8c6dd43378bba3a5205bc0b7066e190c374806f01ee080c13b81d50b82) (q (ReplayFast.packedGroup 6 0x1d0403782f32b8e0cd2179c351066a0d0c17982110ee20f242308b330616316c9ba4461a17a0cd21e4c741217a551a1a8c34305e60cd4108874107920c2c1a8937503f625fc2309391117e20a4b6b8a2a88c310145154351aa8e2dbc4e38351080a03a47ea8b8887932cdc4d78b2d0c2a101407483c914410d0e1798abf066a1d0439c834315661184538876f2a4612045604461955a1d04a91856308c22ad455b8c491f690d0e55f821121161dc445a8ab920ca0d441a144618e3613b4627865c86f3188c78e42f3866a1d0423083790ee21dbc25081fb08ca0c2c87d8539103e20e426482f31745132639c876711aa1d941f086431721119639c877116721204599437988c20cd4108874107860de438d84650ede13240fd90fb0b42209420088bb0c721bcc63e854f25661ce459044c98e7213221bcc335042211843a087390ede13240fd83790616168429c840516da2354b154379965a10141bc44c9933a29c4a918ac103f201f47048b211c1e315a230c33508c21dc43b78a390e721d9c1f08dbb14611286a918ac109071ce4240cf4b1b75118619a83c308c21ce4239c71b2f322c82232c7710ff22cca230ca2b066a08440aa840506f22814c0085a086f32ab45408379135d0cd63a0833500da56d2223c5890a950cd619a844715e61d040378ab103f60c2429c8b5d0ede23545b04339a512363219ac4610e4a111c346802502aa1d04232832703f60c2421d83950ee23d9c29c8825105222ec47f86390c7e1d2c3088401080a153c23995250d5a58ac39a85b5066a0ce2239c6a10d762e445b68d11257111962308725088e1a34012874100de0e543b795231582382488c8ab50aaa2acc3fc88d5157a07a437682251e7e07e493d8a71055e2532230c4470d1a00943b8914f15f6382488c959f15ee155457a927b294e17744a686ed05ba3a9a223c461088e56d2230ca2908c21a240aa80fd8e82415c46a80fc88c31d042308327072a00940aa8a170e4a1dc43b78a311472382488c8a2d0aaa28ac3fc8465043e1bb417b82af02a7054c35e446592fe60044fa8e0f1c9d11863a0806d1409111e3a0806c888b0c24584835688831a04400442f8b6e10ba21dc38322f510de38d95a6884b18a424144238e1e3b82203c6290d810ffe607857a87a30b6c26443bf87d244e21d6d53d16c50e3e144899729550cf62a98250843f0a24a34821f00360cf493887110d064a3a14ac71b09d61cfc086897313220a5421d8ec686fb07ec53d437981d250ba1bbd35328350dd60fd853886e307ec7d9436980e2328a0aacc2f02a90cee39c85831c2a0f7c3b3415582aa1d045274317862e2e8a0aad57702a9088e84e874a840f081c11141f3946a0e2455e415586d2549c0aa833b06a207cc39c820306d2571c3b79645273a2ce43b2917f16c22b045d18b8b0616170c274861714990cee19d81f286d332dc0f943678ee22d621aec73907720f6465e958286872ac462495c9156d0d06b5a929e86531384b7741f3840607cc18a85f306520cfe3b7832d95820e241b5432997361dbc16f8b7104a22b0218ac7410be63fe2189c203061f1d0484f42ff97f61aea171c6bb17f61db2169cf7f02a23712154c64f08b2192a148c5bd0036599a143c4550c1d09de1e084a084a303a437a832d0e9508ce2ec922c842b1164104c4550265067e07496152e99055601280ab2916112c0cf854f02aa187438c970f050e3acc10484f704290826012861d1e62067c1048b9a844f1d7c162419f804a05541018741033d087ea34804b06dd067e14d948b015618bc22a8459072a4e7c32b8f651f22067c6f642158e6e29aa0aac02529161a9c0aa420b826604bc0d0811282ab080cada802504061d041ca865702aa0daa104c33b0049081e99382331e75080e3a0806e83e719eca45830482ab522c055847308b20bf46ef406f80de4e340aa4147828e28ea0aac06f071e5a7410388d500de0554b328e8a82ab081c46a806f2dba05520ecc0711031055603787390626055410381d9071e1fd43c08687018201c4154813282ab01bc10381d90412082c39c8313071e1fd498d837d06a21fc4827871d0f0257ac08e833f02aa12c426f883503e619ec23041f38ebe153c10195292a8e1f34ab581f31c7d080e3af8bf303e712cc23090eb2f9d0556037838f06261ce410387f504164c6c1be820903b21fc41ba8351023204743438155209e080caaf8cdb03e645ac128954a83b3081c104820b042a01bc39c87f503b10856827837500de0c4c39c871d0b0608b459084b1217a13f20ecc1d90ec9083e8b58a3a841301bc103820b0e720e3c3fa931b041e3f8c1a042079ff201bc1048215040e0014037838f0e724f043b28371025e04a43038788842b01bc1c7821524061d7c85c421580de081c1b3820b9d1601ba104c3512a49081e037838f06260cfc39c837907be54943af87392191080e3d28fe883b3515c0eac0af2b45054e3148bb90d7d03de251860e816f0484307406f8e3a01bc1db8315016e1cdc03692c7068603dc1d683db02a609dc16982031db641bc27a92130ae223f410381170236179c04389092f2a0be4356906882a701bc07b80b700da4e9419086c302a601bc1db8315016e01b496393a506421c7470d80f7075a0f6c1d9814906864a1c39b87151246257c1058049022e) (ReplayFast.packedGroup 6 0xba6152815b26c62e7a152d6e5213e5b940ad8381054a2e7c2b8866b06fa16aca9d8340854b5b9454a815b173e0df420a83ad0ad2272c0808b732a462b741c4869914762e9427087db064207dc39386171676208413996ef05d2202c152456980fa056c5cf810116e6595ca918add01d228ec95e81f7111220840bf9368882b1a9c38c9503083614ec3be841524b61c3c3848f191246423a251c787094604ca1c4c7190e721d9cb878765251a0f841ec9777099a166c2f5437394660e2455d416f89da1c6c0b7958686bb1aa43a9415b84ba01bc1c0815b0e723d2c2c194770fea030419ec1cb00e204ca14aca670d5a3d6a0f9c3b92b09056e0ad829504ba07cc34594b717550a5612e81f3147508564c5868113d9056e12e952302b60974b2b837d03e60e043fa8295042a5edc6ec83ad067a2b742f88cb510390cf67998e3f1476176c0fd95e2852b58cc1ae421584ba0e041be815b042a1f6c30a833d04ba07cc51d8b3b03f61f9414a8130867b09741c0837d02b608543ed86152cae07cc4e58add067a2e3451d8b3b03f61f94b7a8130867b28ec59d81fb221a57b49a342158e721d9c1f08215054f17c43f642158e721d9c1f082150f021fb210ac7390ece0f8464e87650fea0dcc0ea85eb0dda08ec0e68425099a005c7f186e90d7e1aec81582af05621c3c4c88761042a18c20adc25d2a460df412e965702b6571c12e81f314761fd439c8a952c7a2cec2b495470ece07b43b283c508ce170c1538f330af65f345c684e30b1a227c45288b9108218e48dd8611067915ee59d830b2c7a2b7446a84e11be62e92153d077054d15a69a48273116a11ce41c949b23750a9e3fa87390eca07b43768237222e0a9a0adc1f304ba272cb1e8739021e2a541e18b3b02b6551c3b383c508e604c436b87e5103e184441c973b0d7911ce63b847286fb0974a92426381d2291a12ec3810e664d9212bc25706fa280212bc1f903fa284a122ca0d13f607e453a4023848a098c0118dbe848b095c122825d1b99155609b90fc8a9b4eb4247415b83fa056a2a1cadf15ae2b32295c1eb14fd14a618d83d924dd149e39c810f1641121e2898fd908bd07ce3a0806f03e61d043b896570fea121a283c62f22b107ce3a0806f0a0e0c4c3a0957703e60eb2283c74100de0c4c283862f1e72084c10f45078406141a285c4f7178913d627a802c8a0f0cfc28386e88a135644b7b841f0e1e325c73e4291811a0a42283c74100de141c350833e8a0f0c4c317874109061ab2243c739090d0d2628383491bb201b206ec70b0e1e0372283c06d2aee01b401283490b7e1bb485995670a0e0eec9dc94f112a21c0c90586bd15ca4b146c145079c224bd4ad243498a0e549c1a4806c8a0f160ca93414982920eca10ec5bf0776550410e44078b66052c668439f8cf2113c338438faa0e057210ec47f2c8503f6015951e80db01b43a0806f2b6903765e086bc80db1d0403680250e8218bc06e86890cfe0e3c84d952517460ce410e81fd2c610376283840706120e3c07e80250e82037416f876f2a4a16dc285871b18ee49fcb1881fd0a722e8c77383a126d50376283840706121c941c7802501fa1d04284876f2a4a03745c5850b22fe31dc27483c3073e15e45d18613214e1004723450b8e8254943b78b7104a244645cd4509871e0b7a203c38f21350dbe1dc828906de024404584071dba2e9c23c86be8a0f0e3c8a743c984e23b9a1c7c0fd004a0f2428383b905120e3c35f83dd08f21fb2283c0fd004a13441e4850708d20dcc28487710e4200945768b3315f627045c18b9116ee04dc30984e911ce416c45185c30b26119c62f450981fa0f24283952088d348c489184688a0f10bc700876b1f0a1bb21e4c3c911aa41cc3a095230ee207f457d8fb3172113463d2941d0e1e1c2466a8766879303f46aa8024867b09c435e40fd8c5e1d0403780fc845300a40ab415b84524d1a07ec15b0d1203f210ec3050cf61ba45818a6115c225dc9b5881f043a0f147eb415bab6a0f2410f81f10e82056c3b8833d15f65494264c3090a72174a19ec02504260ce40f89119193a3f0c10b804d26ae1324184853916da0cf45bd44c995ea0cf457b415b804a087c3a08aa70ede548c5608e090426523c1ca8a0511aa117455e92511892056c74944a186162bba1e4c99d07920e141c4897c8793267410f81f113520c2429c89c52a96009419c821285e7222c07a421f8e8201bc17981552ae60bcc0aa8abb043e0cd410883c902aa0bcc4e190bd0991087e0aa82f313862aec1e48b79004a42042508a8d0672415c264821f218a3f345b544a182aa0bcc25094b71fc112860aa82f307922de44e18abb21020a6c2508fad09932dac1fc8250894342044e18abb166a0f0c86287f916d5087e10f8b3487930554179830e866b0e24519430f8ee244645c7429587020a52179c203061e54f4179430f8e8201bc19a830f05e50a567ef8294866b0cd485e83c888cb1ce4230d0c901620d421e4c2f3066a1d0403781f38e8e08443a095b3067e1ce47a587f528ee03040e596cd04660f241a581f315aa4dac3ed83d91af10f2620286130fe65efc4ac43519e961ce43b293c10bba405a1a1c4050a110bce179836708c20bcc19a82110e820d9c4dc8b530fea01bc39c8f4b156251dc12880c10aa62d542ec826885e7))) (q (ReplayFast.packedGroup 6 0x396406180c71b9e37a47be92450dca1e5401e88c91f1a5d7c329869512ee0c12052c44f1f2a11247c48f8f093602947be80cb1b9e175c175cf97097a1a82052c4491f123e3c24d844f08a2373c1758069897a3e5a027cf8f016602bc0588f930976013c2fb85ef1e523e440648e91019a373c72c8f7d00d23e2c052844f05d73e3c7ca87ed0dca4bc2052c04f00d23e2c05780b101663e3c7c985f71e523a4472c85ef1f22126c2248f8880d302bc05880b31f1e3e4c2fb8f291d2239640648dcf006203347be85ef1f2201a47c680a50926135424d8f891f2e0fbc9e382cf09160bac8948455123d0bae7c7849b1f123df414d82a3053e01f479f8f77009a077ca3c84070c8e37a43778988814b02bc05880b31f1e17dc7948e911cb203347be84bb014a0a6c151829f1e7e3ddc9348f970d5e0b3c370912f234621fa052c0af016202cc7c785f71e523a4472c80c91b9e00c402880cd1efa17bc7c884bb11c21e743d190e30f2222043f691b709b20bac3df85c7084211547c440699f1e17dc79480cd1efa02bc05880b31d2239640648dcf09760fac24b806913fa1e743cc90e3109a5c7c2e2846e80d33e3c24b80b105360a8c14f8f3f1eee49a4357847110d221343c88877236e0bb426c404f9f26013c7c58069014a3962166c4591f2902967c784bb1f2e02947be80cb1b9e0b347c684970bae135a166cf97014a3df40658dcf019a3ca402b8f8f059a172c48285d78dea21ea2e5c0a51efa033479481910196373c7c784bb01661b242eb8f890dea21ec45484d70b9a124c2c5c589278d0b366e78f2900e63e3c877878d23bd029603980571f1e0b3c37080f3193621ec794879101921f42034cf93018e3df47c78069018a3ca40618dcf1f1e0b342e5404f809e029472c82cd818e0b32052cf93009e02946e780cb059b3df41678f96814b0b347c680a51f1e12ec8ef878d0f2e229c44084d70926152c2c485cc859b3e3c25d87af10f621e43c8885310ce1e6c1668f7d018e032c3e88e58859b3e3c16682cf05923e1c7bb87c11cb2162c7c4844b0fda1fce2268dce8b1751248dc85890b16057c4a08ef68fdb247c8db47c18186373c3e097871f291f067c7867b08963e2401b8495037a0fa4456840d04b21f023d7cf8f09ae125c24a8e591f12031c3fb8f7c809f3e4c0278e590186031c0628f7d0106373c7948f8f0b97014443d88770f2243bc000806481073e3c034c0f31f2d013e7c78f93097601cc0278ecf00a6066c45987af10ee22c426b84930936125c7c48f8d0a9616242e5851f08923e42027c0731f1e3e4c25d80b301621fb479480c9118e373c7be805100621fcc643804f1dee3e1c0418069279e1e5c24d88811f121fde63987f188963e52041c0d91b9e00c47be8f8f123e477c3c7879b0fe2020a3f9c0311f1e1e3443b806909ae247c3f8c49b08963e223f6c0731f1e3e4c25d87f10fda43ba3f8cf8f0f1a21dc26b849b1f1211343e847ed80a201c46e7411d823a3b3a3f2d4451d491f6ea3c8f768fa3477c6e740838106020414f815f26163dda3e4c72d27f6475c3b347a58ba63a8a3c4cc910ec11df60fe86390edb4d4c87d42d9829a004215dc2d905751da675187668e8f535457443bdadae207c832883924c60ef493547258e2225441d386bc8adb18f4445856c8dff3e847dc824d1bf91bd63c891de8d9f26b40748b0a82a3054431b46c38b3e5d02071c70f0e22038a360c07723b91a8636d84d88d37280c34d8a632c7a29f234dca6514c62a8234cc68505da089488094f28d0f48d4a89466b85da19aa336c1fb2b7a203c41188b92b1e1bec9a2466b83ee59ea333cb9d14660bb4546453f8a7e3d2c2b980c08ccb5dec304465f841a0814016465d8baa0192325c15b2b6918ce0ad939e8aaf155c7d74631a60a1baa314c05700f212fc873462189361e8c440879d10a6438c1f381b30cc6103432986d90c5e1ab2283c50730022aec0fb8a8c8c231a6c32540238046377a305c14d27da1c1c81c40ff883a03fa2f1c6810c26197a2ebc49b202206ca2e9c0b1015e0f8a2d5c4b7092a135a1d4c3a925b913163dd88590a4a13146e1944e849734c48144151849616ac2e9824302a2148c6d045d39b8a148c6cf45ab9efe09641268ec28b47068c0d294c88b3b02ec2ce433da4262862125c33d0a463b141258da48b3b02bc18145998a4636a22c9ca2d22ea2dfa2c0d06d09ba4fea2bdc0bf229115a6112899887135d8ca4a82be86f74eb4244435d85c241b219ec1511ea10a9642e906c84bb0c7c82c415b82b60974037415b82b6160c1c0833d06a107661c482a526ad056e0ad835d0d32056c1c0835d0d4e0764508802900365aec39c837a8a175a045c0435d86ba056a251d6af17190d761ae9524865b0cb45d5441591d61f221bdcec706f50eb68f0812886f700b40828fe32d160dea1c4c621040a193a152c70f29b239f20adc15b07020a941b993f9173d0df6814852a867f3f845cf42e98e2e401a152c15b1ce50766152911902b607641b982e902aa496c84982a50e320e0439c8f4b0fea51dc85e80c103965b3427e978f0677160c09942e985d2056c0ec841506e50ba619f81d9854a0cec1529119054a3d2c39c82e906fa1a643fa94770182160c35381d886fb0a9417482fd07020c442c184a306d20d421a0c31f0a15) (q (ReplayFast.packedGroup 6 0x34c08e403ba3721e743da80390076004c0774545a3721e743da8503234a004c01d40fb9f1e3a9401c85451f221fcc7c48503237200ec3ce801301f51fce36c8f8f1d4a00e43f98f8d092e12dc2eb47f3901a15147c886d91f1e3a9401c88191f2617bc25d96ed0fe5206640685451f223e3c40c8f290bfa0f8c3f94819901a0fb43f988139d4a00e48ef91f30926152c36183c78b120f1c77b480d8a8a3e4436c8f8f1d4a00e403d8f8b0972175c24984971f1a0fbc3478f29101a4a543618bfb2ef63bdc28885891026373c1e3865c90270fbc2f98046901b3e3c7c584b91f221b647c985ef2dda136c6e78877098a0454767468f89723a9401c85d7092e3e3424985fd0fd621f43ef81b913f2064477b86c31f25197e25c868e8a8b151432f80c28d43048c794465f8db23e3c75280390972197c7c4868f8936175a32fc4570a8b1b647c78ea50072373c8fa8f8923be47cc3c687970926125c3e388811f1a1a542248f8b0972136c2f685331f2608dcbbd8ef70b1225bc1e38f288a67241426285cd1e5114c675285190a6629e476744f39b9e3cfc7be80232c81010602084490d410106252803d24ae50fc01e8f8f1f22129492b815f07de4c84298804b0a3210ac279817b0b664a5479480411f261a3c30e970f1b9e447415444f3807a012c25283ef0856495c990880d09e601042a58545193a041c01044f389e6052c2d2865f1e3205c41548132901b12941f786c3256a5dea350cf8b0a323a9422b84551b9e3e3c7ca8033097201943c688590d411a5628c844908ae11547c58dcf1f1e3e548ef84b90d2a1e32405cea502ce17dc1f147bd80e63a9401e80d303364354b4a82c70f7a00643cd94451e510f1e752816501aa1e343c787c70f3604fc7528165007a065c0ca8f931f0e13347578e99078d173e06985ce8fdb25c4aea91a48a4b1474292811d1f210c6618c844d06323e3c6e78ea500661fb2400cea5035e06940d58ecf1e523bdc0b085c88fef048c6e743198b060c622d5d127226616aa346d75f155e113c4bb43198d1a04bc7c48f8f1f223a9428184531f2a1d6418c8305296e1b8c5f143199f2a3e3c8f386e906322914365c6db1f2d1a36346811509173e247c785ed007a373c8938797110216ac7c683f509965d7c8b68f97097a03cc26b8f7d09260b74773848a8d1b1b2c3068f291f123e44752850302661fdc2298f950eb2260c4ec868d060a479c4eb47f7835e3a9401e816702c2396477b8043012e48f4b8b84aa8d2b216434a47f1ae82124c26b47ed8bda01a4b768f970db61fc2124c4a51f1a12dc226844b1b9e3e5406b887b10ee1e44459806b058e0924b2847e599ee444a2e5d1890371035e24984a501ae135a1f1d1df0b961e4c7c987df2e310f1e7bb88e51ef904f60c987bb0f8e22cc860813d058e0f1c1a3839707c63e1a2a1c1c71e5103c607885428b9700c48ef878f0f261e6c3ef808125f227e424985ca8d1f17bc0c8971b237a1f743f087df112a22049ef855f120a3e2c34787f08fa3064447c887c8193133c11b81ab1f1a03242f54249a20a0922003cf95085a373c871879100ca001c32a88e28f8312e4872887b21c61e448aa47bf8bfa17bc7948f93099e407a3d7c97720791e7e01b86f5a24e12541f493fd0f1d1bbebf891de8d9336b476746a19f161a5632a84348baf4fcc04045cd82323b3a01dc49b0075171e8879222880f126cb0791b882c7229c2e640c98b125122061c4511f15020e24b83ef1f19013e2fe9770807b00f4041804f1cb20314099404f819202cc02780b101863ca47538f7d0106373c7c791df0f2e22048978f9681af12dc7c640c98166013c05880c31e523a9c7be80831b9e3e3c249849709363e347c497590d5e3e5c25e82cf0dc2477c979878c8187020c6e78031007a3e440278f8f0bfa01943c787930f361f7c4fc8ef701863e243f28493092e171a061c0831b9e00c4032878f0f363e3c24d87e48107030c0648e591e52020c0b38ea48107030c72c8f8f01063e2424d803d1f22032479485fd23721e7c3d187df1102135c05391b28107020c052c44d1f15020e0618e5901923ca401e8f91009e3e3c0528f890106124c24b8f8d07de5dec36185891dee058c0c580d712de3a9206bc5fd0f8e42da041cf8f01923ca40618e59007a3e4404190e4814b032479480c31cb23e3c24d90e510f6214c4b48ea4807b029472c803d01ae3e247c7849b01923ca40658f7d1f2e020c89740d788ae00f2041c8790f361f9201ec0a51cb200f47c58dcf01063e3c25c91df28261e5a041c0b3009e02c401e8f8b014a035c7948ea71efa373c72c8f8f09363e24041879108aa1fb2041c04f014a39647c7849b1f1202cc058803d1f16035c7948ea71efa21ec04184d50dda11546f493710ee229ba06bce591b9e3e3c25c86f50fba21ec06b8f89080e135c4fc8493092e172e77b85c7aefe3e32203c6011f1d035e25c849b2821029601e804f0186031c6e78f7d014a3e24203978701ad101e7c7804f007a02947c480c71efa1e3443284551f2a3e5c32a86d481af11547ca40a5818e3df40618dcf1f1e3e2c01b80650f1a1e5c3c88881014a1b847cb40a59f1e21642108519018a3ca40638f7d0972015c6ad84db1f1a17b411b8ef700ea062c06b8f96807b013c7c784490a5a3e242278f95014a) (ReplayFast.packedGroup 6 0x396401e8cf726424a548029256802300ec0528e591f223a9401e80d90b2a037c05385030021037e06c85950076029472c8ea5007a00fc008cf89094a4c840089758814f0e5c752803b1dee03540528e59007a037c79480a70f961e443da814101de3e240af8a9a828300f412f80d91d4a00ec77b80d5014a39647c891a502be05048938dce8283010c3c38995050211ec75f9038814f069401e825f01b216241cb8ea500763bdc06a81430282029c0c9819502be3b3c7c382e11f2e3df408a81cd1f1e373c2f686e12dd903661cb84cd00763bdc0528e591f223a9401e93c91f1200fc28180df1e52097c06c903d091a3e2c7c7849312d2213c42b88590f2e5c8c8938ecf01f704546e740df81aa0584a1d917681b31abc7528f91014a396426693c91f12140c01f969d072e00ec77b80d5058e0a347bb80d901de1ec43ff80fb04f6073c0e9829b1e7e5c3ca5e40d9814a396401e815f01b2025c00f974081b33a9401d80a51cb20a347bb8f91099a4f247c485031c8e11f406c87111d7e5a94021809100923df479f8023053a27da06cc28d07b60ed201dc0a51cb200f401d8f93099a167c0d580c101b2057ca2c8159004e006c01480df2d3a025446e926f05020ee41709387201903667c78f91014a396401d8f93099a167c9e48f891d4a140c01f81ab007a030406c8ecf01a646943d887b90ffe216442b97231f16152c55784930816005407d869f02e23ca42fe959481f71abc1638397051a09f47bb40d980763e4c0528e592e2e5a240528e5900763e4cb8b81711e52167c0d380d9099a4f247c481ab007a03047c78f91008603ec249819d11ba0a3439d419d9d4a140c01f83e507ea102c7c5819b90a621ec87240fb814a3964021803b1f26167c0d380d9099a5b0c70c848c80773e3c0528e591f2217bc07d819b02e23ca40c881b90fc2220401d8904833703ec0528e591f1e011c7c885ef0b863a944ca84a5094e3e2472385030c12275207dc0a51cb23e3c02380431f2217bc25d8ea5007a057c4ca8493094a3e2401f850309ae21ec87190d710a622544b897270816103c2b08f8b1d9e0f9403684cb246e1504763901481db05749388098814b3a9405280811e51029675280a51dee059400940a5814a011c7c9859f1f2203ec7c581a5099a3e3c009815f1fee5c5c81a80ed1d9d03ee05280471f26373c07d8ef70026057cb8b812e81f70fd4752816510250296052844d1f12132c03d8f911d4a00f47c780130936057c0b28ef7022a006476780fb1f264eac2cf901d205a2b9434f40fb8976147c3de40a59f163e447528f8f0026057c0b28ef7022a3b3c07680fb1f2617bc05240fb8b3e133491a903481db148c25c8ea5007a33dc2f680a51f26167c12f86050d3e0b1c00781990ec20e8c7c340a58972066c2e740839d4a02060b38012808f3e447528dcf00663e3c2f784bb2dda00ee36f8f9680273e3c07d803b002601340408dcf008e3df40418f951bd21b948c0898905360a7c9128f7708263b4c88d4083808e3df40408dcf0076004c026864711de0a6c14f87da808f0204052829b1b9e00ec009804d1d4a011c06a8ef70012034407d8f8f007247cc8ef8493092e1e447c683ef1daa1b0c0ef8f931eee12ec4058f2906023e5c7c3819d0d81020601d8f8f08b23e543658f8f0076011c75280d31d9e11347c584b908ae3e4408a8f2900721a3c04185d6802703ec03d803d1e7e004c14d82a10546408c7be40139f1e3a9401c807f0f3a438c0768f95007602040238013089a3e2c25c811d8caa10ca076c08108b200ea040c0fb010202964778dce808f00ec07d8ea5007204740238dcf23e6477c47784930f1e0a6c85480ef01da13fc19380a5010208643238462814b3a9401c803b014a011c6e791df0f1e42a4076832701de13fc477829b23e6124c07d92d10102013410c864503ea3df414f911b1eed07d601e96c881030a6c03d803d09e6408c1504047807611347c7803b023a3e440528ea500723e2c0408493008e03bc3d887b90f8e22640fa8f930a3a17bc2ad41f587de3a94361977b1f8a3bdc2c4896f27863ca40ca85a91f0d011e04084931f1e3e2c01d811d1f2202941f7803d09fe011c22c8f9503ea14742918f931d9e13347e281af0c3a0304b528f7d0dca1a3c1e3c1151e5107d67c7811d014a00ec1f78f8b0972020422c81f51f2a1b2c7c78f8b097204747c884db10f622543a2855e83eb124c7c8803d0bfa17bc2a88f291f26097c36182c71dee045436440819f1e3e2c25c803b023a3e44752803901021e743d190e30f6a220407784d70aa210d422c86551f29029608e8f8f1d4a00e47c6849701021e743da80ef00763a9401c8f8f1f223e3424b91f31b9e02043d18881096e135c2a89253014904767c78ea5007204746e781f51f1a125c8f941f5823a373c01d8f8f1d4a00e403d84491f1619748f9878d0f2e1eec44081f51e520f8c1e38f93289e17321e3c07b0d2a11247c5865d0f2e220425c83ef0c0e1fc411b83c687c7124c2248f8b07de135429984551f261dc47ca8fc5199e4dc432a8ba483eb3e3c01d860107c5047622b803b9f1e3e248dc879d0f6a47d46e78ea5007215147c8803b0a02047407680c323721e7442990e30f32126c03980570cbe0f9c21081b3081a1dd439381f50cfa0c34876411d9d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x20c2fe8e591f2e00846e780330b560194b768f890f1a1e5c370804b0ffe22047be80d701324c3415c829b1eee3cfc0e98188804300647c88f8f1f2600447c68ea500423e2c01d8f89092a066c021403b80323e447c78f931f2e00847c580111f1a0fac01d82cc808712544b4403b8db64b3c871887b0fd5008601e8f97036200447c684cf01823a8c1708f771efa1b841df803a80333e4c01080111f1a00647c583eb097e3a9422b84551b9e3e5401980650f1a216408e40219f1200447c680191f160fac25f8f8f092a008422d8dcf224e48fc3c68797109a2204238866300831b147cb40219f1200447c68f8f092a3e2c7ca86cb0cc621ec8718655036500660088f8d00f23a94224852d1f1200fc1f48f8f096e1254228844f1b9e3e542d59127282e17b43c687970c6a1f1c42688811e7e11c40648d5b0e921abc77b868b1efa17a406a818b22ee5cb489b82751eed004675280191e5200440408e58802300847c780191e5200447c985f70976124c021401180823e2c00c8f2900223a94296804708a2113cbaf8ef71b9e27842c487ae808f14b434640419d4a006479480491dee05840c58075008e01040108f8f092600f404a82c7018206c40348f86812b12e402b913f0ee6469a024c021094e33dcb3a8041007a011c0d580c10b3e516434f801b012a0f6c0a7404780423e3c25c80191e52124c7c985f700871f4426b404180423e3c25c80191e52124c75284cd08ee3e4c02081910bee06e426b815f02c221dc77b84c529fe3b3a010c0191e5200847c48ea5007a3e3c02180bd096a13347c98041032217dc0dc815f02c2265404b8ef71b9e006c89381570f1a16240b140439f1e006479480211f120044752804700861464296852f1f163b3c25c91cd20664bf2021c04700323ca40088ea500863e2c2a593ab0b12114477b89e11b9d010e023801119ee01246e789952d860f0402186030ec1010e0248dcf2d860a6c4ca815f00863e3c25c8057008e00647948ea5046e3bdc178807501aa062c2d985eb03623e1c85d8f77261a3e5c7be82db0dc24342024cf8f097200847c483e700ae011c2e180191e523a9401f8467224e48fc3c688590f8e108439380490bda08dc77b807501aa062c0b088f1027e45dc3ba8fed09d20c2c30c888e80933e3c0108f89224e1e4c3ef84b900ae011c00c8f291d4a00f440080c1058e012477b859f0d861234014801f07fa03b2024c075031605848d3404780323ca47c78f93032217dc0dd804180423e2400887dd0f22449c6e780c300423e243ee8791224e373c8718f930a4a108200cc0211f1200f47c780471b9e0144893878d00823e2c26580490182097c00c81a31f263bdc7c384bb190e01a616d8f96809300447c7804700823e2c265844f1f2a046476780211f12373c893879510361e4402882c700923df46f486e505e9012605d803d00d20b847548f870c4a3dda020c0110b9a12e40088041009200847c480471b9e449c3c687bb0f22014401e944f1f26181c11b825f1dee0b1c03a819321cd012675280d30b99011e0918010808300847c4801100821e3489387f6808314640108f89002221643dd84211f1614b42988f928043004475280211cb21a542248f8b0026059c0b28f291dee048c6e7865d0f1a046476784c502123e4a010c3ef0022129402580210afa10aa010c01108aa012c01e84a5012e4c84b5d802100824f242d980468083004422a8f8f008211247c5800711b612e47ca804b007a129404b84cd02963e5c32a92790db61abc3664047807a1294990804b01b2025a020c4570023011c0208011007711347c440118092057c023803b1dee00447c981971d4a03547c891a50f621eecb938ecf1f1e10641e340498082029472c8047008600447c9803b1dee3e44752803d012e12947238f8f1f1217bc28180490ab6158428c851f0e820c647678557022a058479440499d4a0354449889121521eec8d2972702c2029a020c0a51cb2011c02180111f263e44752803d1f1614740208097092612947c78f8908425f844b4404180223e4c7c88f8b0a3a011c752803b1dee03540528e5902be1fb47c480411f1e17bc22c8f950caa19ccb318bea808f00440238f9280233a9401d8ef701aa029472c8f91007a026c24984a51f12012404980111b9e449c3c787b310a205844b48f291f16097c097853d09163dca008c09b014a39642528f891f1e124c7c88ea500223e2c4b4884f10a6216443d972321ca029e1e38ece8023026c0528e591d4a3e442528f890a0600fc249801100763bdc06a80a71e7e037c8d287b908a6215c7ca8635081d037e2298ea51e7e3e447c485031c8e3e5432887590c6a2f6459f8305026e41345e540a78136029472c8049094e1f92024cea5014a396404d84a51f12391c249803b1dee035401e8cf7009202540af80df22823ca2024cea51f22140c01f80430092373c79f91270f1e2144854840f27e207f4b11409b9d4a00ec77b80a51cb23e4401e80a71f12050404d96c302be100c6e741419d4a029c7c484cd00763bdc0528e59007a0a6c0a0801f008601242448fc51b9e3cfc2c486af13c23ca412f82c705063ddc0e982791086200a0a0c0a71f12029472c803d012e057c06f8f2902f6036206fcea51f2200ec77b80d5031610647c740d9878233dc3b040a7814a) (q (ReplayFast.packedGroup 6 0x262a04ed0790729026e06091f9280a2b92042c09500320e6401985b1068a20bc23d88dd0dda031c8fc95cf0769013e34d8cde806700641cc8095006616c42578e0d0fad00ce0a696d90eba1c1c1d94019803211fc2d8804f006617942d880850eba006423f804f00663184374809508ee026c16e86ec81370a4c01381eb018216c43768ea71992031c2598455256a1ce472b4085803211fc2d8804f068a02548d587612b0a18cc1ca850719bd00ce01985a4809f0e942cf87610e3a20ba019c82f0e0a4fd200cd44b0b62025401996110fae00ccb0885b10ec20e9492c84ed076e13ec04a878709f24cbc2c480c7018a0214378802d09561aac0f28455050e141c00c834d1de63a847928ae31b91006631b8019071a155c0b0892a8067512c382964324b202543c383ab0b621f5c25580c7018a1c7437884550a0e338463c8cbf186633a46758033031e013a04ac5b1012902662d980959bae49fa041c2e70d85020660e815480d310047424061883a3a1202bc74100da08ba029d01900de4e7a025d5290e665572024c5b305b1011e29b976e8087282c0fc8a7280773d442918ec4804300843b780211fc20084a928213007a00ec2328394807b16dc2dc821e807700843b886330076095c10982fd1ece3d3435686531ec629dc7b4403b9fe6008617e814704261a6c14a86331e9a0e54010867b2a4a160c2b9853f1fd619d41b485b720f9008617e86330426051c34d8f4d072a0a54a928b9f004215cc7f586750b6a1d1c74f4021828e0bf454a86331e9a0e5451d8ac3068e194c33080210ff642fc13785730a7e3fac3c680610cea072c06785b700ca00bc04e40218cc219b43fd93a904d500666d78eed049a3bba009c23f0e6a4ef2008c7f50181002637488df1ff1001e0038f290042124c00c8f8900123e3c0088f8d092e396448383ed0096004c6e78ea5006601943c790a902be240c77b80d501de13fcbcf842a8043004c6e78ea50066002400c8f891f1e01943cb888100223e3425b844b1f2a1b2c26c401980323e4475280131b9e00cc0088f8d0a061bd47c740198026373c00480111f1a113c2248f8f1f2a3e2489384950f2e22041754013801211340098f911f1e00240088f8d1d4a3e2401f83e9092a140c20593cd109e21542c4884d112e22b435784531f2a0c142b0855d0bda14643df4013800e1a82004c0111f1a004c7c5971f10c61e5c0038f2900123a9496b80fa8027001c7948009034200f400981cd1f16004c0038f29001200447c684bf0bda3e3c07d80071e5200447c68ea5006616ac0328f890f2e220426b8493092e241c72c4013800e3ca400481190042373c0af803b1f16004c72c8f8f009600647c4403b8a3200847c5803b02be001c79480090342010cbb78113093a00a406888cb1f22146c2908dcf1d4a00cc28c80111f1a0fac02b8079203203c4032878d0f1e21643ba90a92ee6186418680ef11d215442a9882d088a2c7a021c0071e5200240108f8b0076373c752803302be00447c683eb00ae01e40828043002639640b88ef701aa117c1f8806512c600b2021c15f0086004c72c4043893a4b240038f29001204147c58f910a3614840108dcf1d4a00cc0af851900223e341f584bf00ae01e40b88ef701aa40647c7845f08c603c433d80650f1a1e3c3cb88590eea42a44409773039e186418680ef1d661e142a88553116a135c1ac8c108077001c2a14021800e3ca408a80099f16001c7948ecf0042002429181231f2100260048ecf00223e347c5803b2e3d01061d5969280773a9406980111f1a0fac25f8cf710b6217c433903108e2513c48097d30d5e3e4c77b8f8726f20e2c1d58763053100866e780091d4a00cc0088f8d1f160fac25f8f8f00ca1e343cb8859109a2204bb984710082136200cc0111f1a12fc893878d0f2e48fc4268881115a01046ad40099d9e3e3c24980111f1a001c794803d092e125472c8f890096241c990890302be3bdc0c98f8b00223e3400490d70c523e5c16782d51efa0ac47bb400983263a9406980111f1a3e2c25f8057000e3ca403c9695289e148c7c98f91034a048c6e7803300ca04f43c6400780123e3c2fb80111f1a130475280071f1600647c4803f07d212542d584d71b9e21ec22888532e223e4200cc0071f16020c72c80091f1e17dc0c880111f1a01e4752803d089a373c02880190492010a003c0831cb200247c785f7032200447c6803d07d600847c480071f22147402f885f21c61f7c43d803b236500860088f8d07d600247c785f7098212542d584d71b9e21ec01090e300bd001e0418e5900123e3c2fb8191007a115c22a80070fba21ec01d81b88087057c92b40218a4a002200cc0330b9500260088f8d0012130c7cb40099f2e00240418e58801300847c382db031e00447c680791d4a00246e7805100664262004c0091f1200847c382db00323e442268f8b00ae3e3c0c780111f1a01e401e85fd1d1a469c440803b82be035c92b400980323e440088f8d1d4a140c01d805300123b3c02184951f1d010e0088f8d07d23a9401f840b109e215442687b708de03bc2c4815f02c253fc77b403b80323e440108f8700223e3403c818f05b600ec6e783e91d4a140c01f90e724be214c3ec840b0926126472c899502be06da01dc0511089008600c8f9100223e34752803d1f1e) (ReplayFast.packedGroup 6 0x255a020d601000201cc03c814f00ee399c142828914120104836414f829e0a2404c95ac829f02640008967029e3f74ad6414f829e56ac38b872d06f5059e73a823b1cb502661e0871727d900061e0871727da00040f297b70127250c4a4807500f2498c49688a510820036a56893880030ae4046809307820a6c38b800d0002028403a807900ee561416a96112b5a3c1415a82b101323bc40b38f0d0c5e3fc477c824304021fa4bc840998e2e0ae4b0880991ce6023416a80932f6e0b3216ad28f06463862166c93f1292250c441895a8133024c03a807900ee026422e95ad1e0a0ac437642b982ee0f048d5429f83fa41d20c7c70f09e213b42778c9d24e2063c016418986921d040c4829f0ee254a4a9281e711aa2f6a14fc06d020a5edc8394189acfe0d240128189045f17c4be692312246333422e87a4831341cc082c771007f1d04a9281e5157207f43a09657007e132457d403f83ca2ae40fe87412cae062439c954b007e1d9cae383c5166643ec185881f0a7220e45c883c9073500fe4a5894f03ca2ae414d832117262ccc01f810483130a6c317874102be01b40ad82110ee2079455c83550426198410f88f70532153c0108a3103122e4c117861507a603a44188b688313079455c873902b61d9cae38189078a2ccc8788b82853308440ad874b0dee1bcc9aa416982d2226c82a4273800a001a07dc1e501f508a676e82290761081e7f28e81092e3f9a0d6d12b09d6264483b8565021a10440d682070b6a16bc64e8273053e0a6415c907f206a112ca148e788573159409594cb08b220dc06c429f820e00b214cc56520425cfc21b4273882206b464e84eb13221594016810704e604ac22c86e884e747440d682070b5e16d483b810d20fe3334144846883c7085c0f18c96835b48c420e84eb13221c6c0f287371afa41dc8e885651092104420e84eb1322043438d81ad087e110c13985d324ae151c17082e5057d09ce39b83dd04e6055c14c41ada0ee47442b288490e6e104427589910a92041ca7f81ad053300b475f97a8835b1cdc2758565035a41dc8e8810d0e360a642e992f5141d0446148802c821b044483b91d112e644ac1f684eb021a094c38d873f053e25ac0b693950c5a12c400e852a85430cac0b0429fa256107c18e831f163600b2088c111083e44aa088c111063a0c7c0168b1b2255081e0b6871b0ec1044639f84eb0e3644ac83b8111083e2952088c571022213dc1a0873f1c8a081c08789be840f044427b82a10036009c39f973708960b34722916f2dbe044427b934f0682006c39f8027053e06ac18f8e8b2cd61d4c374802102da081ca208e9905710b3622684572e6d0a8600d802700521c64150869685730b14806808b1d450a8e55c90fb1665002615186a700110a8eaed952485431904004429f887e5cdc27a8548853b32043b042958c42488a149c1dd1f8d0a460f081df0d064122146c641206d0a0638b872d067909f626791ff0d4623b213dc4df08024f4213ac3772bdd08d60fd8405065e209441388bb0ad9010e11a804315a108d60fd823484e7009c00d90531dbd09be1628045122509ae1128383000d097e1c1893c84af3a643b342498ede058211fc1cb294d08b6116822f217a0092116c2490aa62dbc11f8025045e09242a98305045a1fd47ff87391e9655dc5b3914b28ee087c06081f104d24d1c2e187a7116908b6012822f0a9e08b211fc23f07f109263a0806f047e08bc182802516fa0fe455a8fff0a9e2d941a5822d2aee2d544de80e907f508fe2f98b9a845f051401295c7045e080c3b88ab916660c2c10187711572056c18287412a8e5494080839d0f9a406c10f422f82b65edc117423583ee2a62117c203060a1d043b895472a4a548c8398b3302020c2cb0187cc843b02c4a3b900b04331ba43768455018e4072104c5df2ad25b420fcc0c10cb21d9a0fac63705a605442ac889110b25c7c48b41eb924e20f412c824d1d390796037839326cd0766bb1897683a701348d641bb878255c20dccabf060a4d1a008c5f1196a00420dbc613087607ec3409354835f1dcc5b441a58ee628e20d0c30919a506760f8815481a30344844405782b6015a0cdc3830d31065e36c833e832b49441c44191883a07620c7c3c10521062e59c8b3a83130064708417b86ce2d8a0b8c6270469059e30d861082c7056cadb4161a1362ba2023c1af008d053e0d483a882971c2c17141438bbe190a0a0c70917ed04fe1e08690827b03a427181371f4a5c14497412f8afe4aaa042c0852915048eb2a8b1e823b0f8474a411988264db2084d167000d00fe0fe8615061609cc87d907524da209440f803f02fe234c41c94a90d6a1adc8dd816509320b6c2618195219d0416139815b21fe11cc40f40fbafb2386a076ceb10e9e3aea06fd2eb19290366037839481af01b47f040d586661b5c0ad8af081a300648b440cf8c3a5bca064c5b724fd030e0748eaa817701bc31940a78d9e2aaa029c15b00a5027630f864e81370a341e14095826e0ef2042c6312e1d00ce01c87a08033006404a85b1068a00ccbef8212806716c40a683bb043a1d843839046803314ec2d88019073200cc1a2882f08f62374bfd85b1010a12cc00c839900660d14417847b11ba245423b80950dda1ba422c809b019a027410440a5934e27c44f589ad2f6a))) (q (ReplayFast.packedGroup 6 0x79455c830b04662ddc391874b028a08b406788d5171e28c41ba8b90844708cc108815b0be644640f282450e96088c391936b272e2de455a814304862a1a122c73928ee07942f9854f09061d9c3768e99042600f4307423384221d040ad9525286a44643a082332a49090e0fe8298846742f45cd40418e721dc45998f4b0422056c12194770fea03040e58233165e1c8c0204243a17a2cb20e9c71b03a6144a000c0010ead07fe00081fe847b00041e8423b80021eb205cc001017108de0008c52846b0004ba9423180021de2114c001116505760ae8d2e843b4b44a40421b8bba1da2100c40503f6014c11a86fb0dfa18f4a84834283b317d4af8416381d2318c198405383b20e1c0b1838103ca014c2c38ac283d3320c09441d983ca058c0ad83810c962aac2c3805282c75b940b141ab83b23b9a0d4c5f30491069e0d481ab2991065639685a30bbe18343a7962480bb01745c5805d02d641e45c6418196ae176a0bbc1770be62e120bbc1e5156e2cc418581e5156e1d04251817682d705ac0f2818117162adc598874103ca128c1858b8502ef23545c3853903f628ba0bac7f50e723d2ca3b821d018105ae0ba8181171605dc0b5417f8b6e3e8a0bbc74103ca2354ae381e9069203640bb417582ea05fc0c0c5f3171505feae38b8b004a1d040f284a311aa084c06c81e9043e05dc122818919be5a9a0bbcad9162a300c1358a5282eb571c22e802482e7020404281550e12187c851886a82d7571c0124167a91e055a02ec05d0ede2e3202ec1e5156e28bc2c394a1203201645c28391170e07ec309805d15f102b60568e7c82bb243c640414f8146262a009c12f0e6a1cb45d2868507061ce438487010e1607941ca826b2ec606549288013047a1af4058801d012e053c15d8fc8829f5344356412f8e5a2eaa07dc9ad1316266c0cd89f281c729444c58a4701d25c2c95e8af129ba223206acae1014e0352051c2631429028625082a0813f2e945918a1f15562bc40fd876d00e50266b838332811f05043b54085a9a2055203cc1e520da18ca03bc6a7010901d60ac8157003608a2039c6812a6101062a9874a801b07ec51c4001800200343b78960801b01e4006890d008216e42f9895303ca24b403a893500e624a46eb900480e701cc03b94a9102257ba03ac1e5125a01e402085f312a601d403b95c7090624e414f892880f300040ad8935070e2462020c0790001003603a807703ca24b4020808f001a079449685f312a607ec48c408f82be000403685f312a501e63b8894e808300040ad83851269003683a95c71271000648c81e5125a003449a8001125201cc03b94f303ee45ca006c00d013e32a44b2400d92ca4d8c4a78391011e1f4c44381e52e1a24b431d894329d2251a000c041129207940008965013206b44968079129e251c7f7889f114222944118871108200342bf8ca9077250a449a8c77123224fc21d849f12a61a944b0400192ca1cb40f280410e2e000403a807900e602642da927f0eca170c05188a50b222444498893b295a20fc3ea80a08147079404c89650e2e16d493f8841001902860b581b5294d02664b2807500f2027c3e79065013201044a4409f83ca000403a8073121a24b493b8942813357742c8400d801a24b2020c04103ca24b2020c04100ea01cc047809912720ee4bcc894324ee03a43e9882326a20e0c48c4099808224e44b28717077249fc49a8093ab0a165ca89408f80022432020c965000201d4039890d03ca24b4a56883f0faa49dc0978942800300044b2400b9bb21172000d5e100161c5c0009611129100060208935000224a400581e500ea01e449680671286498c44f882329e62462020c94f000224a400583210722023c4a4907b0081023e18d815b077601d403c80730b665bec0a683d707aa3c4471884851d220602020c92d00ea01e4039807700ce250c93188a102fe52a44a992b70ee62582005d3fb20da024c00080410132259cad5872d03ca1c5c0d8800b011e1784ad694f9204e022480b97d8811f01d403b80930002010404c896700163c1c78581b12b561cb438b85eb0b66023cba28089018245040fc82e11dca3bf4370860112e9023e211871700ea01dc38a808f02b60d6c77f408f80ee01d478584dd1dea1cbc4ab975f0cb63c0a005c0410002024c04c807700ea3c2c00586bd00ea01dc311862b12ae5d7c781865b2d163bd2005c09912ce56ac38b815f0016027c03a80770bc24f2478091410d7a3334772862b011e0a5c78380e31d0e10642978f08813356ac396871700ea01cc800821b0d7241b40d897771d462fec2cd80890bd638b471e85352a5a52fc71b40938e5a000438b809327f641b41c597768127010404c95ab0e5a1c5c0af80a3014201cc03b93fb0b3e08dc0d581a725ba0e3c1bd85191c4e1abc2df8761000605cc7348e4325fa1f0c86b88af0fba1b4c3b985c88083000438b8041012641b4000872d00ea01e403b8f0504360b940f640998e2e024e0ba81770ec10106836872d00e601e403b8e6714121c5cbbb82e503520e2c4c64001a7f600040d8906c80030264396804100021c5c03a807305d2024c26695d92e8217ac01493ad01f608c40ad8e3106b641b2049c72d0e2e28240ae92dd2476009c38a814f0bd606b40f28092829f01cc03c80771cce02fc267877f02ce) (q (ReplayFast.packedGroup 6 0x1cd439b871f00d2026c2a9805d16f6138c1fc867f15ee2d541848b74813701a4011804b01321ce439a87370e020294a38821f03e2026a052c0690046012c04c87390e6a1cdc0f285070137023c04d8af315ee24dc57f409b870a0c24aac8539104e2d741798b7a811f3ffc5c28afd0612058c03cd577138501a6011804b01323ffc0f2872d0e721cdc38f87010be605540f8808f2d4e026c3b78b3900f22f94196850500d231f204dc0230be61cdc5cd408f804602642f9804b1ffe079439687390e6e020e16f876f1736453c074832d267e2e2a03cc88d105255648a740238026026c39c8657014a02642f9872d0e6e3ffc586804b0e12079403c80ab29160aa420084132e1e11540a0860d0c1216e41ca8633079a008c50f819f131501e604c8fff00ba0294009809b011e02643808013013656fc0f8872d03ca5c3c946827100f21dac1e2863303e21cb439a8ba50e721c7c0f280c30106207c06a4083905620e48dd80828187026c2f9872d0e6a2e94009804b0e720794b2780fb072a0bf40a380c28107289c0a58af080f3119c04c87012b7e029402587390e5a1c340f285c30ec6020c9048079075e227c41180d4811f3ffc0f2970f05664104849808e814b026c00980990e12079420d94d1203a447435e409b80260264384809b0d76029423c96ad02fd0296009809b0e121aec04c80e307de0292071c09b0026026439b87350e121aecbaf86f90dda032c37687090d7a02942128ee91d51029638496ad0d763ffc0a084890ed6070caa880a71319026e3968739160a012c04c8fff0e5a1cdc5868735174a004c38f87090e02079405285b71ffa160c6598acb2aee2eb404d40a586122d8c5cf8b750cfa2eaa009c739004a004c04c8fff0e5a1cdc58687350096079438f870101c62b0c0cb8025174a027c7ff867d05960c2457390a721da207c20281fd152a029408c8bbe814b00940f290070149038e3968739004a1cd45d2801301323ffc39b8b0d01c62e7c582856b1475038e01281e502c22e941ca8633035e0422052c6332e9a27ac10a80a48027004c2f9812e8027026439681e501c605140098ac301321cb439b8fff161a1cd45d28739160a185c38f83090fc6234c9c0846710d5004e2f987390e5a07945808abf154609dc0098a6c828b1cb45d4872d01323ffc39b8b0d0e6a2e940f287390e3e05145558adb158e169c50a41458c2e3ffc582830911d21f8c46188d30eee11d49c041198c2e0c2408c40e38e5a0794561872d0e72038c58241198fc6234c3a1938081c71cb439a8ba5033628ea04dc0c10d7a0a0c04d40998e7202640c4872d0f9a1cb452740a78e1249c204fc6130c2e307a04cc09903ca1cb4a91409981321cb4a9240998be6026439687cc81331cb40f280990c660c243968735174a184c08c87390e6e1c7c380809f14be294452384e1014e038c513820526be207c202832b147e401cb1e40a78e5a291c39b8a5114be0c2408c870103ca029c51f93b9029e5c22053c72d0e6a2e94309871f1c2d027e3968735036e2e9204cc72d0e6a2e9430981190e721cdc38081e5143e2c2c58f8b1300a607ec34087fd160e02649dc809e81332c2c053809882331cb4a9287370e7204640c485f3179d0466396873703ca03c439c8735174a087408c834d00a606dc23586a72cfa0512111c04b0aa22e0210ec7370e5a087460886a70e721cd40f2967d079e051210ecb690e5a1cdc5f784e10e722c7c39a8ba503ca03c42b58a5e810b079492d824b010a5982106d11b0d79081e2da85790cca4ae2050c7410142426a102c727065106be5558225142905c60b88a3a823b4f0408e86ec82e32e941128b048097012cbf6804b16e205c40f98b73294206ba0f9c04b2c5506be02597ed00962dc40f98b6d2c3e06ba0f9cb6b03e62bd40258b7103ca2acc51583092e01012e515804b16d6555c10295288097079455981fb03e623545b6804b0d0228aa025c04b15ea23545b686130c72079445f92b11565012e0258205945617cc5b5820503f607945594205a0f22dcc1028af5001223dc45b85f316d62354b788b6c840b41e45b981f30be62dac46a8b6d068e01b48578371156507ce0298a2a82e34d8c0d7414d83ca548a0a5c05320e105160f2854f28520e541a68007174a048c112811985162c4a07ccaa9044a2b4a070d0731529033e6de909a810b424c92d84fc807f5b8401f861b010a1a7402083270e7a038418d92d32126496c27e80cf01f2411c0a6811881f31c64b3b80f91589046618d8687208d033e0208327007e186c042925b2a061a74070831b25a6137c00488f7110a08441dd936d2abe100475981710892033c116821d0a0a081c5a940cf8082540c30d8085019e03860ad800911ee420c0f890fb0be62ce201fc145045a1a7430d864908020464042803f2dc201040ad800911ee420c0f890fb0e32221478e8a8f09be038428281f31659051634e861b02320214102803f2a061c641bc82391a55033e30d831b07b2052c96940418be6079484d403f841a536c0aa40098422056c3b895c7008208cc11181e50fea2ae406780090be232d45c7803f151606b45b48145053209440f8813f2a9505163b88009171e00fc54581ad16d232d42f881e515721fd439c815b0a9e19bc40e8b83027a552a067d5c700821dc4111821102b6) (ReplayFast.packedGroup 6 0x25b425c808b0dc20b3c25c8051033208f411d823703fe00043c18d47115e124c1f28d41099a2f0c36841059abe30ac6a140fb802e1d7407a82c5057a33b407d8ce91aa600d4898977481f703ec6788d57006a5dd48b1914281f75d8c0ad82cf0dc228e412c8ce719be1e0c4a2836519c2066464c40f18156194c00b875d1a42347461c86691a32348c078810518ba038c15e976302b6344c4a283651a2a327c16d819900021e0c07d8d16820b005c6908d1d01e2337438c875d0e2e1c6c38e807b058a021a078c0170e321c5c38e80f5037e0a4c1098d17005e317414d82948157005c3ad87190eba1c740788d1d020a077407a82930426345c2598c5d01564032082c105002e03c461c8cdd04c228e2082c01701e21b8c68e40fb99da346a078c0f10dba1b946af40f5809a06fa078c0f104ce28e2078cc450dca005c3ad87190eba1c7451c825b186607740df8293042601342598c29201a30fc055d7630936084405540e38e321c5c38e802081ab005c12a824f1871033e00b87190eba1c740ee83652ec6031e8068212811730f491f8d36810b2f3c235404f9a76251469740178e3a1c5c31980850eb61c64380871b018e00fc86480cf01aa1b6400b808b05f6445c34d8cf1068e032c65f8c3319d2315c25e804f006233ac2fe96ec81ab031c380875b21925f42067c71d0e2e1c6410980172a49031e3809712810b1c04b89808481870454229845b194234a4697852302b902fe38c87170e361c74078834d191e07ec5e78bf4810b418c00b9012809f1c6438b871d04261a6c0278c33197e047c04240ab8e321c5c3e2404f8e321c5c38e8213009d023e28c870504a615c408d815c801b1c5c38e800d02c1022e38c87170e361c7410983950c66337c043c03f0d35021664c96ff18f1012600994e32a8d00fe043803f2ae602140f2864b009200fc036800911ee420cae3877116d22ccc15196d703f62612043c741007e293a042c03f0e820532024c03f0e82549401f8085031217ccab9400b8092002a042c03f0e82004c0f2800911ee20ec04280870fea1d9cae383c501163764052815304e2548c3b8808e814b1e0408e408fa3762cca045c087010a571c03b803f0105021e3a0803f2a4901063fa83c100810216042800911ee22dc108803f0e821dc4aa380872ae64e4420093f703cd021e3b8800911ee420c0ad81e52b8e5ae40ce82a2810b00fc3a095250be6020e83981052ae5010600885f1196a0be40438d6b027d00fe020803f0b72004c230403f8026010401f80250b723ffc0e390c9123a02fc034c283199900fe88c803f004a3ffc00980830ede01a438c861d010a3ffc0b94069811601a401f808f1fc1020e01f80690116020c3b7808f8e82079484d832d16fe0d24b18914f16c257bc99d80f48107010404180691fc1022e034962a81071c64b53403f80d2010400488f7113a00fc7109513077656142e181350ede020c2c7905509c62f1a041cfff0ede05aa01fc1e500d2426c3b78069010600fc044c00911ee420c0ad815503e2038a01fd11900d21d040c58083007e3ffc034939d001223d40208013084e0224b22834b062d022638c83510c3a2b2405880b3039202247638f2b204a05f2041c1e5001223dc108815b019e01a600980410106002404588f520ca1fd47a594770b723ffc21e8765038203041a585c302ea01a4b1381770b1e04d4706817c81171fd47a5801328ee17cc2dc81e5078204fca3880170382030486580870ba1020ea3b85b91ffe00943b380790eca33342ef92c50ed207242e986ed0776060a034c6ed0a4e031c3ae81868083010403487f50b6e004c86440798b6e1bb410481f904ae0864479406980f201b403481e51ffe07cc57e8abb13862e1488c80e907f24cfa03cc0250116079402090db07863ffc00980810836446480e95932bcd01a63a081e500d101060f28741008201a60ad806d06e617cc034404183ca020c03c80830116004c0478fff03ca087c0f8800911ee010445b876707be4c0c0a980aa811f004c08740838026029408781e51ffe030c025808f0be6020a047c06d043e07c41fc808e818702940098ae523ee17642f883dd04d20302052d119043e022c7ff81e5014a17cc10940a583ca029410880838e82020cb1540a581f623dc5cd943481170794052815b001223dc06a85290116030c84d80fb843e07c484180e281173ffc05280c322320d44045800911ee221480e84011736012c1a5850481c743ec59c40d58186029400488f7210608440ad874103ca58ac84d82df04a25b5c1168e210315030e0528013090102ae0dc8aba814b004c052876702861d92052c06d1fc2079401283390be6195c3a083950ede426c8a78a39013709ac5d1401383ca1c0439c80990046026c009947100f301b484d85f31575004e04d802303ca004c01ec5f32135004e04d802303ca426c04d8079002602647ff87090e02079435e86bb0dda084caa8803d043e12243b0802b07e5026e0f2872d00462b0a03cc02300f21cb40f28ac280f3008c39c80790692079455d407983ca1cb40d48023813255dc01140698ede0cb2011c1e50e5a1cdc39c80991ffe012c01180690be6020a034c06900461ce439b834916f2008c0258739013201a41a48553066a3ffc5c28afd267e03a403c40698046012c04c8fff0e72)))) (q (q (ReplayFast.packedGroup 6 0x2dfc46a8b7a822b2de40fd805316f604545c0853906122bdc00488f7116e01ca08ac11116f62de408a804b0aee521426f856b19522bda08acb7b09c615ac9b18af682233ffc02e4001800251c2087c00106f50426000837c820b00043bd40fb8002401207ac001049503ce000833c81e300042a640e38002097206fc0010a4d035e0008b2081ab000459540cf80024fb2064c0012b7d031e0008ffc81870004bd940bf80025caa05ac0012bd502ae000927e81470004889408f800240a2045c0010e29021e0008760810b00040d684eb235901ae35e81df2159015e0f2864a809f0004803403781b2296a01ac001277100be1dc8110802f06b471c400d80020322002c347004a005c10f802f001a080c01f8213035a001471c402f868e01b47f0834700da005c10f8203007e55cc00290aa802f080c1a3806d0e821f341a3806d1fc216dc1a3806d00ae270c00b8b7915761ea40f980252d9e15e411f870b0e1e558c65986bb099a07e200bc34700da0c3a006c34701ad00163fc82b70dd9000602780010a9e003400b875b0e321c0c38087170e0a00bc09086ed0c1e00d422986ad0a9219e405f800503ad00d6006802f02421d6c000854f0c1e005c37687190e061c5c38d803514ce52bc5f6834d0d16021201ac0170dda00043ad875d0e2e1c6c6b48d211aba1e24370890f0a322fb2017c7170e3a18cc00b86ed006e00042a7800d0eb61c643ae87170e361c7401a8d351a26349c696802f2aee1b8406181611a660a74a6a85031489013e000854f001a1c5c38e811b022a18cc0178034806f00042a7800d002e1d6c38c87010e2e1c6c3828459089a1bacab28a671ad234846ae86e11472014c69980b721862fb2000c0170dda01ac000800d002e116c6b28d1f1ab21b8451c8053023634ba000c0170dda00dc6b280171a3e0b3c655800d0e321c0c380875d0e2e1c74035845308b2353c6a28d590dc205843568a390ca619e40298001000a0664675804f03ee07ec15e8a9e80d700dc38b8d630e32299c6b280171a3e358c36e800d0e061c04338800519d6096c51c403780d600dcab280170dd6003438c87170e3a049c53386331a6501ae22d800c80ab48c417285e6806f11440064035806a34cc00b8d13001a1c5c38d8d2f006e0d3405f824f04e6337a01bc00d1a66005c38c8717011e1bc45334035801a1164693845b1a5e34b43ad875d0e36030c66285fd16d2140c14e400d801a005c376402f8eb61fba006c00d002e021c329802f006e00d461c8d0904ca33d201ac037005e021c329800d002e1c643ae871d006a084c80681cf00aa01ac67f90d32fcd01ae51c86e50e3a005c3ae8719042640340e782c10ca601ac3c690bf2fce028a02ac037015628e201bc02f010e194c00680170eb61c643ae87170e361c74029808b04260b0401b80b5188a30d461d8c3700aa035462580c7019e3104221844f189a311c3708bed1fd65e2a067c401188a10b425c81b308be438c08f8125144a30b40c68c30818f312c38e871901fa1c6c61f97d508aa33b466d8c41188e310c24997732f92438c616887b022e439461840b58e3a005c3ae8719042640340e782c104ce093467f80a399e60b24682829b0ca61c6438b871b014633e4893878d0f2e1ffc42c888104f206cc3578cfb0886113c6838d010dc244bc079822d17c630842188bfe8147112c6768cfb19fa450c43180a318f500de38e802f002e1d7438c800d0116084c1608053010e194c68e8c391a1233d468980d51a4200dc68b929119da346c8a1886318fe028e3cb92d6806f00dc38e86530e2e01943c690bf29fa4ea2017c0170e321c7405a821303be447414d9247009a00bc68e8c3918ba031c68b402f805e02d40ef9247009a1c6438e82130536447400680a3049a33fc62c8cf9018f126c99640a38e3a02d488e81df248e013438c8213053631146148c3f2446126c3d18881225e3132017c71d016a44740ef9247009a00bc38c8213053628e406380ab0e2e1c6c38e80cf18d2322c06f803f0145033e3708d4b037a1e3c3cd922318e1031e00b8d1d1872317468b85c7037902d600b803519ba003467a81d11872022c0438653243a1e3485f97eb045500d6006808b147200d4055cc450dc2313201ac00d011628e401a8cff0dc2341a01ac087001a022c51c80ab006a194c05a97e8815733a43708cf08117022c0558c33049a3362055c25906a5022e00b8c3919ba091c67a4087801a005c38c87170d5a299c6258d211aba341412686e71471003600b87190eba1c5c38d871d001a1ab45339327011633bc15e80868117005c38c875d0e3a0774063400d81160034071408b81e202ac38c871d0cd2312c6ae8d6900a21b8451c805304b234cc67780f50526431c0678d4918de34f407d8cac801b03c40558653002e1c64381875d0e2e1c140458c4b188a31343708a3900a630ec08280f508aa30cc16282bd188e0034676976318421aec1b2934f045904166228c41187e06cc43088af0da9022e07887190e3a01440458d4d1aa21b8451c805304b234a467280f50526431c0678d3f18ca34e465380fb8936066411b408b853603c432987190e3a03ec082808b1a9600dc0d9885b10c61e6c3cb92232eea31c41498cf0811712e407886530dc228e4029808b247e349a045c7170e3a0e5425c836106ca) (q (ReplayFast.packedGroup 6 0xcac4929522818b01b4108800911ee22dc09380b9043e07c431c86fb2106079419581b88173020c058d7b7007d01b601f8097010600940c7806c812f020c04b803f024e02c410f85bd01f6020a058c00911ee22dc108803f03e218fc04ec4012e8d025e0c48001800201b2041c0970c5e027404140a9807e3ffc11080dd040d027679c803e812f01b404b862f010642f4025409789fe00fa002c06d000a2bf203dcbd1134d00be1038c0c805313a482a8727111d007e2fc80ce801f16140178029281a007c80c83812852003c7ff81e50e8217b488c93fb0bbe1aac354805908b20bf4152807b09fe201c1ce977b03ea01d203dc00f03ca00a4a06942900b21aac22c86a9005e007c80c807b022e079415282fd20320e0403a8151020101eeb0b80a8805f00a42259428805301ec0f290190e5a016488c8a1926c6041421c8195005e00a4404812b039603041ed906c80f700bc22f4075947227d45028a33142e068451a402fa852114c80c8121001e01d417e802e80eb18342ee9019032a1cb40fc80cb0dd900be479860f0ebe16e430685d9005e3ffc014974100f6177400796c320320654396836901721da408a807480f7003cb6190192852007c0f285ed0d561aa408d807a805f003c30685d90bba170c30785b50b7223ccb6190192852065400f83811ffe017439681e50bda5e5c40480970172143c04e8979005e1aac02c80b100f6264c233810f0b1a0c1c44f882311720cac4bd89a32666268205cc01f2852003c0f28c930d52141a04bc1e52032183c30685d92852065440497970b72003c47996c3003e3ffc2f697410d561aa403d8507192501ee17e8979005e02c403d8f551ede025c76540b185fa3d3c7b58ec9012f148c2c9407b92f206144dc402f9eda394c7b88f750972101a00fc00f03ca528c1094015802a0bb44e440158ad2263a007c00f0b0a079400a94a301fa4fec2ec827c801f161403d845f002a0134a14864703ca406407e80970e5a085c04784df03ba077c0f0948f032a0e0414d8fff0d560164073842b03c603c42da88ab0ac6201c05185c30bba095c05c8157005e02c400f8da91bea37e46ea8db50a4612fca1c8193001d007e0628e5d1cd6093400f40c5818a3c4c8b88eb6818b007c062824d1ef23bec7ce8ed10592064c25f852322ad031675691711e1d007e02e801f147102c673f8f1701da1bfc0b2897e805f16140f28015203250a403d845f0c8e013410b81e103be03f4073842b0e5a16d405180b9012e22ac2ee82570ac606544038fff03c603c40ee81cf291e0a6c01780b081730f0470a83f71afd02c67ff81570bda02c47ff805d21920b1c06288ef017102c66c08d99016237ea062cda701d6360406680c481d7175405c87ab1e2a059475c40b99cbe39b471d8e291cee09340c984b90171039e00a804d03ca1614a148647042e3ffc3968e1d027203d2017c58500f6117c00a804d2852191c0f2901901fa025c10b81dd03be07840e7948f0802065414d8fff00ba1cb43a085ed0856078c07884ff0b6a22ac2b188070146170c2ee8da704ae00bc0af81570ac2224c44b90e90f26197406280cd1aee35bc6ba8e55026e442a066c16500721eac6d940c59b12365c6c98d911b0e064c09b84b728a900be03d8563100e369c01740b79b3a3652058c0390f5500be2da84ff0e8217b42b088931122225c8748793002a028c2c294290d563ffc0f2901903c601643968217011e137c0ef81cf291e03f403d867b070207c414d805d26c6071c8648157005e0b1c05880c5019a02dc4e78981133e288c4e640cd934616844f340c5947227a44d284a105ae27ba05bc4d3196208a432e8279027636c2058c9b3136226dc65889b4812f23cc30785b5085501ee00a858520323ffc39681e502420114307860d0b6a176407a94a3042d00562c2801500f6033406580af0e5a079480c9429290623cc30785d90b6a016404b8a19072202a204bc5d900522024095407b802a0d743968585280d017e1578086802b1cb400a82bf00be1d942ef821a80bf005411385852e42328c00ac585203200543af82bd032a01ec02f85dd27f501ee2c280150b6e16d42dc89952c3e0314836812b0c1a176480c8195285207941b1836d050202a202fcea320d900562c28014803f28a451a8cb1146d0056abb8e1d1ffe1cb49fd85df0bba046405885c32852406403d81e50e8217b49b18ae50b02016400f80b72792495c2258287027206d408b80970c6e0b4c0a880e70abe005444888592e3e017c1e540e79b4e0b4c0a881f503d618dc2af80e711222164b8f88c081cf371c07c971f01d6039c1f5823110b5025e02e897f216a4e6427482ad1481007e02c9019003e0164b0b81211009007e3968995012e007c50c845e82333a44307411583623ffc0ac83db247102a6354845f22de20240544101822a2dfc83c8100822b28b40f28ab5023e0464080961f0229047e080955716fe0464a51810082331dcc5bb4101970204045bc811f025e046447b80091e72062208ccb81023e04bcac8840102022de408c81e50a162ad445b866127222a1c2848b7c825f00fc5c0411f9702047c093c39d007d047e5c0810116f201b400488f7210622dc0f28ab50232142c10f81f10c9904065c0803f020245fa07fc5bd0322055407f861d224a083208cc6890cfe) (ReplayFast.packedGroup 6 0xc246b090ed01fd006e007801b1ffe0174007803d08da008c88c80ed00261d942e1858d113e22e42f9811903ca52dc3c59347156607ec01f4023804600bc38596ce805f1d9ca53920b0dd9008e93d912d066e1bb200dc493003644642498fff0be6079406f802300261d943b380d7129a0f6c1d3828f1ac2090407980ff0c66084c28380d900b5008e2498fff0ff2008c3b287671e5a035a011c493003f3ffc7e1802e8037006c38480130d7a16d402f86ec80373ffc22e8483197251dc0344019aac6031c479834f1c0205e46e940178c6643ea008c04f0021001e00397cd00b9001e7fc86e9002e44640039529004603fc0f29523003619ec95f8633117e006441480cd066600d4074954c802f446400395290b12008c07f861303ca548c39b85f1003605ec078863d117a54e444580e928ba55342a7801f007a48c43b28ccd002e01541ec81c500e20364099401fab9a007a003c7370eca446439b84eb035a18bc2be81d3073a1624011801b0082253406f932701b202ec0038f631eca17ec0824041a232170c1ce817b03ca008c07f9523003600f42368041257e22d445f9065105218cca8c858c8083008c07f868100c1008e46a8ff8803f3bacaf690f6803744640f280232a45006687d8825117601cc03040178196004407081e52a46033418595250be6035408c88d5020207f407f87270c26005ca9480f1021e579200bc5f302320c2c2be801721f6056c06e849c802f209440f88bb0f0a09ec31e401182be03340bd81e52a465494bdb801f002654a400b803d002200642f9811880330794b2b95292a460334185817b06be022a00bcd7900ee1d94374876701fe04644a6867b078a09c43638f5f23750046a9297b72a52057c00f805d09c60794a9180cd061605ec01e80f911aa03fc30b80110be6024c08c8ae70e5203c443681d92419004601e88d501fe185cbdb80410be604040878119296e1ff2005c00b0772004408a8019002e00f42f983dd07b25edc0d68c7702f601141618a7f132a006c06c81e8808b0ee4bcc805d08da0794bdb811903e201143898307013a4c04a9188b524da4194b2b8fef0a1501161dc811a802f004400b80198022006402283d9012101161dc8115008a0af416180190022002c05583dd07b2026437480d91d2a1d942f887812bb2133c2e0804d0376023408990390252116476b404580de006408a8011001607c405583dd07b20264048803d0be6046415380450b821e0482f8056808b0ee4026860b022603d410b8395008a04a202bc099077205eca94807b00ae182cbd5805c80af015c21880a0812308bc71c404d8646052200cc06f009e047c08183b90be60064a4780fd052203440168091009a12b2081c019022a002c1ec83950246040c374836d0759048e1dc83b329fe0eb4374411f86de0ee408a80110e4a0ee40968019159e046e0b383b2822b01bc3768633050a0f6446a80d92206019e08a8006804707ec03040118dda0ee41ee811b1d29002e0d186ed00220ee4055811f00161fe430280230ec9002e17b82f9298a019c2f9800b006a046401e80c10be2032c030804b015204040fd8180823f07941dc82f705f20304a91811ba8ee1fe400940118dda068c97a8739002251dc74a401183461bb40f292f505f253140af97b7009e007c02e94b72a46032c030804b01521ba400886a7021e1a4c08c407baa4603c4a6f95288003000403d411980022e7a00fc001003d027e000809e822b00040b8410f8002088a082c001024503fe0008ba481f70004a6a40f980021d0a078c0011c7d03b60008b0c81d700040a340e7800217e2071c0010261033e0008560819b000459d40cb80022e5a062c001175502e60008b068163000454b40ad80022b1a054c00116c5028600089e4813700044f9409780022b0a049c0011609022e0008a5e81130004552408380022a52040c00115e101b60008b2880d700044e540638002289a030c0011475015e00089de807f0004523403d80022ea2012c73907b2542c671936b06360ee49eb85f3015648d404980e302ad0016276805c800300f40028025007e015c0008739073a205c06b4001807e0e7401e8025000201842f980a92ae5018601f874103ca015c00280250042020ca9340578162001201ec0050776018c01f4005800a17cc002803d2a4e064401f4005807a00043a08fe10f9a120c002403d83ca00f41098127043d00f60f2803d007e079402b8213012d015e3b781e50116009403680570c3a02b40fb809b0be6020401f839d062a022405087211052018447f874b2a4e153c2da912500d5026e04d80250c3a022c04090a503ca0c6c01f873907b205bc1bf94ff1096561204dc06d004a1dbc0f2808b0e820e5432b85f30136453a056c5f32c61022e056808b11aa02e2045c0250116188c01f873503564a241ce8b5f199e0e7c22592b31a49022e01286230e7a022c3898c6726d63ffc06181271a4902e60f287410041022e09380250e7a188c0458d0f248502b6b70803e804b009401f90bd015a0004ab940ad8be6049c0f2909b004a571c0444097873a087a036c06d0be60daa041c39d0aea03fa036c001146500262e080868003020c004815b00020c4a004c0830e82049c01f80970e2601b4108800911ee22dc84180b9043e07c431f863908021bec0628c9d015a))) (q (q (ReplayFast.packedGroup 6 0x4d9c00340359d1e001a015c02b1d7e0a14525402f8afe001a007c0070002003ca734009801221d2014d08d000d008eb728006803f161c003401b85da2c0a00cc0072852001c80c80071e5e16f400c83ff0b761aac6548059003e16d400a83810e9a006c286844b08b24dec05f802320fe045c2c5807504260bf416981510b26010c7a98e4d0dde3702011c12b259600a200dc0070e9a3cbc1ff80190b7632a402c801f0b7a16d400a84ff005e008c2838213006e006c01a4037888e117a011c0150922008a00dc213006e006c55c40378c0217fc7ba40359e463c7c6db879f1e4100be00383ff0b761aac00c8f2f0b7a16d44ca81210a2600bc0d38028805f001c79783ff00321aac2de801f09e25de42da80298a0e084c6498bf080431d943b3919328b500660038f2f19521aac1ff80590b7a16d42dd875f00421d3400c871309e21434014899500e209bc1ae830280530054011812b022602f42434023a0fe02d422f4021800e3cbc65486ab07fe16f42da85bb002a1d7c3aa870b0a2611641058133291e105200dc101171e28c457d8fbf1721006600388151e5e006400d8007042e1cb4047401b800e005428985b5003e008425480af0166006a010c0070ebe00542da801f058a16742bd801ba8b64fea00cc0071e5e32a43af88150a2616d42dd841700321c3475f81090ea20c9432380db08b210540954019800e144ca1480070e9a0a32009c3ff000d00460078006801b1c4c5678cc3076500262be91251cf9001e003839d0011001e00881e500260024000806b01c6001c088911902021d9448e85c3036a05a409b818b001a0c440104011aaee001a004c035001200040624009802200240038029007a006c08c81e5012e0064030401b815209dc08881e5005200f400d80ff0e6a18cc04b806b027a5b84025401b80520444236938111ae210430b86c503ca025c03585550d660f148fb810080331a2c00c40118012020c01e802900360044030401b83ca025a004c0bb000e0444004873526d6188c9cb92430046111c061400983ca025c00d802f0052039c185803700c203fc0048191023100de0888013027a012a017c001005d006e065957700520e5c0f280010786001c010801b1d3500d62f68006805300d406680a9008202ec00081e5006e02240b08a3903ee0bf401080070052026c03e82ab101e208ca79833300da03ec1ec95132d9e16d42bc8925246a03dc214890b2236393201bc1e5012e020c01b8041800203aa01bc061008203fc01b800105fa02ec0f2936b1f620f641ca40378176000436f936b07b200da020c19b2b8e024a01ac001031600d400383b90ff100d600395c7002607941dc80870eca1d9c2ee81b10c0a0f6c0608071072a0cea017c035010d00562b18007005e13ac28c85670e620ffc79785632c1a20dc848929b093a20c400f8381035a15bc351841f08961164042937b017e23442a49295020e042c08b97790a0e0bf46498041002a392c7a38f1b1e8a36fc7a18f49092e1f0200ad765002a0692020ccbb1e7a1f9cbb2402f995200bc2f98e78805f0794017403f800239ca017cca9021a00ba01ac1e5007e046401a80a90082032c2da80e30096080403040418ee6031201fc007003716d400d81e5006a01ac07180a9019a593c6818c270105006e0f2809703ca18cc01a806b003616d404a804a806b16e4003402f80020082014c3bb0192001a002c005003e1442012c589091d007e2d7805c803716b402e401980a6288a00bc72902950046029866a8017014c136400980a65c02003d525000323540f2907901fe025c00095c70be6024c08c81b700c1000683c800100320044374801702b641e406681e5012e235407f867b010617cc08c86130ef90006004800700020794374867b11aa006435386ab01fe046428392bf117e20a4a91843b0125002600c9079041d001e00380010be61ba433d801903ca1aac01e81190a0e056c0f293c107b2007a003c0010be61fd439c86e900320794ae387670eca07b41e181b1099a021c060859503aa1aac00340018002006c004800b010d008e38782fe8017002c3b286ed023a0abc26686be8013000400d800b0eca1d9c0d886e90032002426886ed118a17aca6284790d7e0ac4256845908aa40ba004c0010036002c05280090002006c00587650ece06c437480190b823f0c0ea81cd0afa5d1c22c902e8013006c00c97cd0011006e00080190036231471c400b8e72029c00d400191aa000438687390e5a006c0058a4b1fe202ec06c80668003000400d86e90ece1aac0054001814a41e4011805d0eca170c37486a711aa03fc04f81e5023200940ad867b003204742f88000801304340b680088047006401e8ca90091000600f8001019a548c1858137144600a4516401f819a286ca914007800e046200bc6ab002d006e83c80178be6079400c8119002e006c0fd95228037006410740178232235407f8019002e209445d92bf0d02083a00bc01903ca548c08c801700a610ec00d401783ca005c031401ba1f6020200cc01b1ffe007c2c18018803f007c00d86ed001a10bc70082f71ec1006e007801b0151007e7ff80230ff2355400f94770ece035c1d08ccc8047004ca3b807900261ba433d87651ffe446400780ed003617cc08c81e5015a2d5406f80b101ae02e40fe8ae50e56) (ReplayFast.packedGroup 4 0x1c401a80b700ca034c01980391ae6196c6bd4039807246fc03f40339bba00cc6c2403596f600d45d186e11bfe37dc2918daa80e3376c6f58de31bc237346bb8de50d6223ea032cda31b4a00cc6b640038baa01943c6878f0ffe1e6c854807f000603bc0698e251c4e0b448854023804619da037c02315c101b6011823480b7008cba140498046524201bc117006d011e09080368087012401b404180460d5a01ec043006d00d66fe85991be900c60228037024a00d2017c03d006d001e031802f0032006c003844b0a2d006e017801901c9001e01b84ff008e006c00894c705fa00bc0f2801304260d547ab80cf112e1e4c7a88dc1073a018c00c8015007a117c020841127be019428e8031000e3934b7b8514808f1dcc00dc01100362e5201dc0451745006e5498a39002a07940078101006e008c0fb81e5007a018c01780190a2e45f428884ef0802001433d801505fa1714003801b04ea0164333400780463d6402d8047000e00ea035c01100d3000451c87731461001e13e800680cf0a040034063ac12001a030c7c9000d017e2d1800680bb0a94003405b9976001a02cd4a1000d015e9b9800680ab55740034053a852001a027d06d000d0136830800680931d3400340458d46001a021c74f000d010617e82131ea900f61c88006806f)) (q (ReplayFast.packedGroup 3 0x1e01780110059000e0258063003600f400c802f0086004c00a8055000e002400e80270056320c0069591000604aa006c013007a00640218055000e002414283b9001a1442009c013004900b63b98afa804b0794012800e8053004401f4025805215f40178001002200fc03481fb004a128402b8613174500963b98aed00922e42010c02f16050016177806e8007104420f80190a221c2c278804d005e001c016800304fe0a14030400388220e7400280190a221c2c0268007083e13c40168c9d004a073c14d8037008e00bc389801509fe00c4008804f00be0084033805d072e0f6c0f783b9001a404c051815f0006) (ReplayFast.packedGroup 2 0xf280030002002401d80090022000c02287731721000e02c802900060014000800700410016007806b0c261a040fd80050ad6138427284e7044a07ec34087290612184c204850104be002c011881f00a220b4461801700b6010403684410bc6435c0cc81db098e1b02004c01f00a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42780 : (runProg 6 (evenMask 217) (s42780,get4 s42780 0) p42780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h32 h64 h69 h74 h76 h84 h96 h100 h104 h118 h119 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s42780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z5070 u84 84),Z887,Z887⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨(R u64 Z2474 64),(R Z6884 u74 74),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z269 u8 8),Z3696,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1051,(R (R Z5222 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1908,(R Z6130 u74 74),Z1908,Z1908⟩,⟨Z2670,Z7032,Z2670,Z2670⟩⟩,⟨⟨Z519,Z3866,Z519,Z519⟩,⟨(R Z1232 u96 96),(R (R Z5439 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2145,Z6434,Z2145,Z2145⟩,⟨(R u121 Z2949 121),Z7335,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z701 u74 74),(R Z4910 u84 84),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1394,(R (R Z5623 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u100 Z2285 100),Z6727,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3324,Z7582,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R (R Z5102 u32 32) u84 84) u96 96),Z922,Z922⟩,⟨(R u100 Z1754 100),Z5860,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2542 121),(R (R Z6900 u74 74) u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3738,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),Z6194,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u100 Z2698 100),(R Z7091 u74 74),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4170 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1279 121),Z5496,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2197,Z6526,Z2197,Z2197⟩,⟨(R u57 Z3020 57),Z7405,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4946,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1475,(R (R Z5643 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2339,Z6751,Z2339,Z2339⟩,⟨Z3378,(R Z7623 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z5148 u84 84),Z969,Z969⟩,⟨(R u100 Z1797 100),Z6002,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2589,Z6933,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3784,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5349 u32 32) u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),Z6298,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7168 u74 74),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z624,(R (R Z4430 u32 32) u96 96),Z624,Z624⟩,⟨(R Z1338 u74 74),Z5549,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2235,Z6606,Z2235,Z2235⟩,⟨Z3071,Z7493,Z3071,Z3071⟩⟩,⟨⟨Z788,(R (R Z4984 u32 32) u96 96),Z788,Z788⟩,⟨(R u126 Z1546 126),Z5750,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2396,Z6795,Z2396,Z2396⟩,⟨Z3427,Z7752,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨Z986,(R Z5178 u84 84),Z986,Z986⟩,⟨(R (R u100 Z1867 100) u104 104),Z6066,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2642,Z6968,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z431 65),Z3824,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),Z5404,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6366,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z7293,Z2888,Z2888⟩⟩,⟨⟨Z653,(R (R Z4459 u32 32) u96 96),Z653,Z653⟩,⟨Z1372,(R (R Z5605 u32 32) u96 96),Z1372,Z1372⟩,⟨(R (R Z2268 u12 12) u36 36),Z6690,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7524,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z5036,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1598 127),Z5784,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2439 127),Z6832,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3475,(R Z7832 u119 119),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,(R Z5078 u84 84),Z907,Z907⟩,⟨Z1732,Z5833,Z1732,Z1732⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6888 u74 74),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨Z288,Z3712,Z288,Z288⟩,⟨Z1058,(R (R Z5239 u32 32) u96 96),Z1058,Z1058⟩,⟨(R Z1919 u69 69),(R Z6146 u74 74),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2677,(R Z7058 u74 74),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z525 76),(R Z4050 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1239 57),Z5466,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6450,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7339,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z705,(R Z4918 u84 84),Z705,Z705⟩,⟨Z1409,(R (R Z5628 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2295,(R Z6732 u74 74),Z2295,Z2295⟩,⟨Z3339,Z7589,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R (R (R Z5116 u32 32) u84 84) u96 96),Z938,Z938⟩,⟨Z1758,Z5954,Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z6913,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3753,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5318,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,(R Z6214 u104 104),Z1968,Z1968⟩,⟨(R u100 Z2706 100),(R Z7116 u74 74),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R (R Z4203 u32 32) u96 96),(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1302,Z5506,Z1302,Z1302⟩,⟨Z2216,Z6542,Z2216,Z2216⟩,⟨(R u57 Z3033 57),Z7413,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4953 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1485,(R (R Z5648 u32 32) u96 96),Z1485,Z1485⟩,⟨(R Z2346 u125 125),(R Z6759 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,(R Z7680 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3611,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R Z5157 u84 84),Z974,Z974⟩,⟨(R u100 Z1846 100),Z6018,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2607 u118 118),Z6942,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z365 71),Z3799,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5373,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z6318,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z7207,Z2832,Z2832⟩⟩,⟨⟨Z631,(R (R Z4439 u32 32) u96 96),Z631,Z631⟩,⟨Z1346,Z5570,Z1346,Z1346⟩,⟨Z2239,Z6622,Z2239,Z2239⟩,⟨Z3091,Z7497,Z3091,Z3091⟩⟩,⟨⟨Z799,(R (R Z4988 u32 32) u96 96),Z799,Z799⟩,⟨(R Z1574 u32 32),Z5759,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2422 u63 63),Z6802,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3443,(R Z7768 u119 119),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3665,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z990,(R Z5185 u84 84),Z990,Z990⟩,⟨Z1874,(R Z6082 u104 104),Z1874,Z1874⟩,⟨Z2649,(R Z6981 u119 119),Z2649,Z2649⟩⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,⟨Z1182,Z5415,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z6382 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z2925 u104 104) u118 118) u119 119) u128 128),Z7299,(R (R (R (R Z2925 u104 104) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u104 104) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4554,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1377,(R (R Z5610 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u76 Z2272 76),(R Z6710 u119 119),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7530 u119 119),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z853 65),Z5044,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),Z5796,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2446 127),Z6837,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3491,(R (R Z7848 u104 104) u119 119),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z911 u84 84),(R Z5082 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1740 100),Z5841,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2507,(R Z6892 u74 74),Z2507,Z2507⟩⟩,⟨⟨Z292,Z3725,Z292,Z292⟩,⟨(R Z1070 u69 69),(R (R Z5243 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1923 u69 69),(R Z6162 u74 74),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2687 u36 36),(R Z7069 u74 74),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z535,Z4091,Z535,Z535⟩,⟨(R u57 Z1250 57),Z5478,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2185 u74 74),(R Z6490 u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u121 Z2962 121),Z7356,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4924 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u76 Z1430 76),(R (R Z5633 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6736 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,Z7593,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R (R (R Z5120 u32 32) u84 84) u96 96),Z943,Z943⟩,⟨(R Z1787 u36 36),Z5970,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2563,Z6922,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z321 71),Z3757,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R (R Z5341 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z1975 u118 118),Z6234,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2735,(R (R Z7132 u74 74) u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z597 76),Z4283,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5513 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2223,Z6558,Z2223,Z2223⟩,⟨(R u121 Z3047 121),(R Z7463 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4968,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1497 u125 125),Z5723,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2382 126),Z6767,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,(R Z7696 u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3633,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,(R Z5163 u84 84),Z978,Z978⟩,⟨(R u100 Z1853 100),Z6034,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2612 u118 118),Z6953,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z387,Z3805,Z387,Z387⟩,⟨(R u7 Z1141 7),Z5384,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2024 u104 104) u119 119),Z6334,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z2848,(R Z7222 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z641,(R (R Z4446 u32 32) u96 96),Z641,Z641⟩,⟨Z1362,Z5584,Z1362,Z1362⟩,⟨Z2243,(R Z6650 u119 119),Z2243,Z2243⟩,⟨(R Z3118 u128 128),Z7515,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z5012,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5769,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2427 u63 63),Z6811,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3452,Z7792,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3675,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1023,(R (R Z5195 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1894,(R Z6098 u119 119),Z1894,Z1894⟩,⟨(R Z2661 u119 119),Z7010,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R Z464 u12 12),Z3841,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1205 u8 8),Z5429,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u121 Z2119 121),(R Z6398 u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z7314,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z680,Z4595,Z680,Z680⟩,⟨Z1384,(R (R Z5614 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6716,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7548,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z864,Z5052,Z864,Z864⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2460 64),Z6857,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R Z5093 u84 84),Z915,Z915⟩,⟨(R u100 Z1749 100),Z5850,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2522 57),(R (R Z6896 u74 74) u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z296 u69 69),Z3732,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1075 u69 69),Z5279,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨Z2693,(R Z7078 u74 74),Z2693,Z2693⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1271 121),Z5486,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6506,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7390 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4932,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,(R (R Z5638 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2330,(R Z6744 u74 74),Z2330,Z2330⟩,⟨Z3372,Z7606,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5124 u32 32) u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1792 100),Z5986,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6926,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3778,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R (R Z5345 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6266,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2764,(R Z7159 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z612,(R (R Z4371 u32 32) u96 96),Z612,Z612⟩,⟨Z1319,(R (R Z5518 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2230,Z6574,Z2230,Z2230⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7481 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z4980 u32 32) u96 96),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u126 Z1535 126),Z5743,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),Z6780,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3420,(R Z7723 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z5172 u84 84),Z982,Z982⟩,⟨(R u100 Z1860 100),Z6050,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2623,Z6961,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z424 65),Z3818,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),Z5391,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2053 u8 8) u36 36),Z6350,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2878,Z7281,Z2878,Z2878⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4454 u32 32) u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1366,(R (R Z5601 u32 32) u96 96),Z1366,Z1366⟩,⟨(R Z2263 u36 36),(R Z6674 u104 104),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3123 u128 128),Z7519,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1592 127),Z5777,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2433 127),Z6816,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3469,Z7812,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3690,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5204,Z1046,Z1046⟩,⟨Z1900,(R Z6114 u74 74),Z1900,Z1900⟩,⟨(R Z2665 u119 119),Z7023,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R Z514 u12 12),Z3861,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1224,(R (R Z5435 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6418,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z7326,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z692,(R Z4904 u84 84),Z692,Z692⟩,⟨Z1389,(R (R Z5619 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u76 Z2281 76),Z6723,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3319,(R Z7573 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z877,(R Z5064 u84 84),Z877,Z877⟩,⟨(R u65 Z1701 65),Z5809,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2464 64),(R Z6869 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z5071 u84 84),Z895,Z895⟩,⟨Z1718,Z5823,Z1718,Z1718⟩,⟨Z2481,(R Z6885 u74 74),Z2481,Z2481⟩⟩,⟨⟨(R Z270 u8 8),Z3707,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1053,(R (R Z5236 u32 32) u96 96),Z1053,Z1053⟩,⟨Z1909,(R Z6134 u74 74),Z1909,Z1909⟩,⟨Z2671,(R Z7054 u74 74),Z2671,Z2671⟩⟩,⟨⟨(R u76 Z520 76),Z3868,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5440 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2151,Z6438,Z2151,Z2151⟩,⟨(R u121 Z2951 121),Z7336,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z702,(R Z4911 u84 84),Z702,Z702⟩,⟨Z1396,(R (R Z5625 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6729,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3326,Z7584,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R Z5106 u84 84),Z924,Z924⟩,⟨Z1755,Z5864,Z1755,Z1755⟩,⟨(R u121 Z2544 121),Z6901,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3739,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1088,Z5308,Z1088,Z1088⟩,⟨Z1955,Z6198,Z1955,Z1955⟩,⟨(R u100 Z2700 100),(R Z7096 u74 74),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4177 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1280 121),Z5497,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z6530 u119 119),Z2198,Z2198⟩,⟨(R u57 Z3021 57),(R Z7406 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4947,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1476,(R (R Z5644 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2342 u125 125),Z6752,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,Z7665,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3606,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R Z5150 u84 84),Z971,Z971⟩,⟨(R u100 Z1799 100),Z6006,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2590,Z6934,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z361 71),Z3786,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u118 118),(R (R Z5350 u32 32) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),Z6302,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2771 u119 119) u125 125),Z7202,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z625,(R (R Z4431 u32 32) u96 96),Z625,Z625⟩,⟨(R Z1339 u74 74),Z5557,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2236,(R Z6610 u104 104),Z2236,Z2236⟩,⟨(R u64 Z3077 64),Z7494,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4985 u32 32) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1547 u96 96),Z5754,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2401,Z6796,Z2401,Z2401⟩,⟨Z3428,(R Z7753 u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3651,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z987,(R Z5180 u84 84),Z987,Z987⟩,⟨(R (R u100 Z1869 100) u104 104),Z6070,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2643,Z6969,Z2643,Z2643⟩⟩,⟨⟨(R Z436 u74 74),Z3825,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u71 Z1167 71),Z5406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2895 64),Z7294,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z654,(R (R Z4462 u32 32) u96 96),Z654,Z654⟩,⟨Z1373,(R (R Z5606 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2269,Z6694,Z2269,Z2269⟩,⟨(R u127 Z3256 127),(R Z7526 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z847 65),Z5037,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1600 u96 96),Z5786,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2441 127),Z6833,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3477,(R Z7835 u104 104),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R Z5079 u84 84),Z908,Z908⟩,⟨(R Z1734 u36 36),Z5835,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6889 u74 74),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨Z289,Z3713,Z289,Z289⟩,⟨Z1062,(R (R Z5240 u32 32) u96 96),Z1062,Z1062⟩,⟨(R Z1920 u69 69),(R (R Z6150 u74 74) u104 104),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2679,(R Z7060 u74 74),Z2679,Z2679⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4070 u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u57 Z1242 57),Z5471,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6454,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),(R Z7342 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4919 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5629 u32 32) u96 96),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2310,(R Z6733 u74 74),Z2310,Z2310⟩,⟨Z3341,Z7590,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R (R (R Z5117 u32 32) u84 84) u96 96),Z940,Z940⟩,⟨Z1763,(R Z5958 u74 74),Z1763,Z1763⟩,⟨(R u121 Z2551 121),Z6918,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3754,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5325,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6218,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u100 Z2709 100),(R Z7118 u74 74),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R (R Z4262 u32 32) u96 96),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5510 u32 32) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2217,Z6546,Z2217,Z2217⟩,⟨(R u57 Z3034 57),Z7421,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4959,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1487,(R (R Z5650 u32 32) u96 96),Z1487,Z1487⟩,⟨(R Z2347 u125 125),(R Z6763 u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,Z7683,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z975,(R Z5158 u84 84),Z975,Z975⟩,⟨(R u100 Z1847 100),Z6022,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2608 u118 118),Z6946,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z366 71),Z3800,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5375,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6322,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2838,(R Z7210 u104 104),Z2838,Z2838⟩⟩,⟨⟨Z632,(R (R Z4441 u32 32) u96 96),Z632,Z632⟩,⟨Z1347,Z5575,Z1347,Z1347⟩,⟨Z2240,(R Z6626 u119 119),Z2240,Z2240⟩,⟨(R Z3095 u58 58),Z7499,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4989 u32 32) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1575 u32 32) u63 63),Z5762,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2423,Z6804,Z2423,Z2423⟩,⟨Z3445,Z7780,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3670,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z992,(R Z5187 u84 84),Z992,Z992⟩,⟨Z1877,Z6086,Z1877,Z1877⟩,⟨Z2655,(R Z6987 u104 104),Z2655,Z2655⟩⟩,⟨⟨Z460,Z3837,Z460,Z460⟩,⟨Z1189,(R (R Z5418 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2112 121),Z6386,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2926 u118 118) u119 119) u128 128),Z7303,(R (R (R Z2926 u118 118) u119 119) u128 128),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4555,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1378,(R (R Z5611 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u100 Z2273 100),(R Z6713 u74 74),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7539,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z5045,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z5797,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,(R Z6838 u119 119),Z2449,Z2449⟩,⟨Z3493,(R Z7851 u119 119),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z912 u84 84),(R Z5085 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1741 100),Z5844,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2509 57),(R Z6893 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z293,Z3726,Z293,Z293⟩,⟨(R Z1072 u69 69),(R (R Z5244 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1924,(R (R Z6166 u74 74) u119 119),Z1924,Z1924⟩,⟨(R Z2689 u36 36),(R Z7072 u74 74),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z545,(R Z4126 u84 84),Z545,Z545⟩,⟨(R u121 Z1265 121),Z5479,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2186 u74 74),Z6494,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 Z2963 121),(R Z7383 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u76 Z1436 76),(R (R Z5634 u32 32) u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6737 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,Z7594,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,(R (R (R Z5121 u32 32) u84 84) u96 96),Z954,Z954⟩,⟨(R Z1788 u36 36),Z5974,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2570,Z6923,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z322 71),Z3763,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1107,(R (R Z5342 u32 32) u96 96),Z1107,Z1107⟩,⟨(R (R Z1976 u104 104) u118 118),Z6238,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7143 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),(R (R Z4318 u32 32) u96 96),(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5514 u32 32) u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2224,Z6562,Z2224,Z2224⟩,⟨(R u121 Z3048 121),Z7464,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z754,Z4974,Z754,Z754⟩,⟨(R Z1498 u125 125),Z5730,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2384 126),Z6773,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,Z7703,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,(R Z5166 u84 84),Z979,Z979⟩,⟨(R u100 Z1854 100),Z6038,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2613,Z6955,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z389 1),Z3806,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z5385,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z6338,Z2033,Z2033⟩,⟨(R Z2849 u63 63),Z7224,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z644,(R (R Z4447 u32 32) u96 96),Z644,Z644⟩,⟨Z1363,(R (R Z5598 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2245,(R Z6654 u104 104),Z2245,Z2245⟩,⟨(R Z3119 u128 128),Z7516,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z5013,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1579 u63 63),Z5771,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2428,Z6812,Z2428,Z2428⟩,⟨Z3454,(R Z7796 u119 119),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3677,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5199,Z1032,Z1032⟩,⟨Z1897,(R Z6102 u74 74),Z1897,Z1897⟩,⟨(R Z2662 u119 119),(R Z7015 u119 119),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,⟨(R (R Z1206 u8 8) u32 32),(R (R Z5432 u32 32) u96 96),(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨(R u121 Z2121 121),Z6402,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),Z7316,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z681,Z4614,Z681,Z681⟩,⟨Z1385,(R (R Z5615 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u76 Z2278 76),Z6718,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7552 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z865,Z5054,Z865,Z865⟩,⟨(R u65 Z1695 65),Z5804,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,(R Z6858 u104 104),Z2461,Z2461⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u84 84),(R Z5095 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1750 100),Z5854,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2535 121),(R Z6897 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3733,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1076,Z5292,Z1076,Z1076⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨Z2694,(R Z7079 u74 74),Z2694,Z2694⟩⟩,⟨⟨(R u76 Z580 76),(R Z4150 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1274 121),Z5489,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2191,Z6510,Z2191,Z2191⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7398,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4935,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5639 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2332,(R Z6746 u74 74),Z2332,Z2332⟩,⟨Z3373,(R Z7607 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5125 u32 32) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1793 100),Z5990,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2584 u58 58),Z6928,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3780,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R (R Z5346 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R Z6274 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R Z7163 u74 74) u104 104),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z615,Z4391,Z615,Z615⟩,⟨Z1325,(R (R Z5519 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2232,Z6586,Z2232,Z2232⟩,⟨(R u121 Z3058 121),Z7484,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),(R (R Z4981 u32 32) u96 96),(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨(R u126 Z1536 126),Z5744,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2391 126),Z6782,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,(R Z7725 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3644,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R Z5173 u84 84),Z983,Z983⟩,⟨(R u100 Z1864 100),Z6054,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2632,Z6965,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z427 65),Z3821,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),Z5395,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2055 u8 8) u36 36),Z6354,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2884,(R Z7285 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4455 u32 32) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1368,(R (R Z5602 u32 32) u96 96),Z1368,Z1368⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6678 u104 104),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 Z3205 126),Z7520,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z833,Z5021,Z833,Z833⟩,⟨(R u127 Z1594 127),Z5780,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2434,Z6818,Z2434,Z2434⟩,⟨Z3470,(R Z7817 u119 119),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z247,Z3691,Z247,Z247⟩,⟨Z1047,Z5205,Z1047,Z1047⟩,⟨Z1902,(R Z6118 u74 74),Z1902,Z1902⟩,⟨Z2666,Z7025,Z2666,Z2666⟩⟩,⟨⟨(R Z515 u12 12),Z3862,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5436 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2128 121),Z6422,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),(R Z7327 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z693,(R Z4905 u84 84),Z693,Z693⟩,⟨Z1390,(R (R Z5620 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u100 Z2282 100),Z6724,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3321,Z7576,Z3321,Z3321⟩⟩,⟨⟨Z879,(R Z5065 u84 84),Z879,Z879⟩,⟨(R u65 Z1703 65),Z5811,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2471 64),Z6870,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R (R Z5075 u32 32) u84 84) u96 96),Z897,Z897⟩,⟨Z1729,Z5826,Z1729,Z1729⟩,⟨Z2484,(R Z6886 u74 74),Z2484,Z2484⟩⟩,⟨⟨Z286,Z3708,Z286,Z286⟩,⟨Z1054,(R (R Z5237 u32 32) u96 96),Z1054,Z1054⟩,⟨Z1911,(R Z6138 u74 74),Z1911,Z1911⟩,⟨Z2673,(R Z7055 u74 74),Z2673,Z2673⟩⟩,⟨⟨(R u76 Z522 76),Z3875,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5441 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6442,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z7337,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z703 u74 74),(R Z4914 u84 84),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1398,(R (R Z5626 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u76 Z2287 76),(R Z6730 u119 119),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3327,Z7586,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z5108 u84 84),Z926,Z926⟩,⟨Z1756,Z5866,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6904,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3741,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5310,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,Z6202,Z1957,Z1957⟩,⟨Z2703,(R Z7097 u74 74),Z2703,Z2703⟩⟩,⟨⟨(R u76 Z591 76),(R Z4179 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1282,Z5501,Z1282,Z1282⟩,⟨Z2207,Z6534,Z2207,Z2207⟩,⟨(R u57 Z3022 57),Z7407,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4949,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1481,(R (R Z5645 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2344 u125 125),Z6753,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,Z7671,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R Z5154 u84 84),Z972,Z972⟩,⟨Z1803,(R Z6010 u104 104),Z1803,Z1803⟩,⟨Z2596,Z6936,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z362 71),Z3789,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u118 118),Z5369,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),Z6310,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z7204,Z2826,Z2826⟩⟩,⟨⟨Z626,(R (R Z4434 u32 32) u96 96),Z626,Z626⟩,⟨(R Z1340 u74 74),Z5564,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2237,Z6614,Z2237,Z2237⟩,⟨(R u64 Z3088 64),Z7495,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4986 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1553,Z5755,Z1553,Z1553⟩,⟨Z2402,Z6799,Z2402,Z2402⟩,⟨Z3430,Z7757,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3661,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z988,(R Z5181 u84 84),Z988,Z988⟩,⟨(R (R u100 Z1870 100) u104 104),Z6074,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2647,Z6974,Z2647,Z2647⟩⟩,⟨⟨Z447,Z3830,Z447,Z447⟩,⟨(R u71 Z1169 71),Z5408,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),Z6374,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2897,Z7295,Z2897,Z2897⟩⟩,⟨⟨Z657,(R (R Z4463 u32 32) u96 96),Z657,Z657⟩,⟨Z1375,(R (R Z5608 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u100 Z2270 100),(R Z6698 u119 119),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7527,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z5040,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5793,Z1659,Z1659⟩,⟨(R u127 Z2443 127),(R Z6834 u104 104),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3488,Z7838,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3528,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5080 u84 84),Z909,Z909⟩,⟨(R Z1735 u36 36),Z5839,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6890 u74 74),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨Z290,Z3715,Z290,Z290⟩,⟨Z1064,(R (R Z5241 u32 32) u96 96),Z1064,Z1064⟩,⟨(R Z1921 u69 69),(R Z6154 u74 74),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2681,(R Z7064 u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4071 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u57 Z1244 57),Z5474,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2167,(R Z6474 u104 104),Z2167,Z2167⟩,⟨(R u121 Z2957 121),Z7347,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4921,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1419 u12 12) u32 32),(R (R Z5630 u32 32) u96 96),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6734 u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3351,Z7591,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z941,(R (R (R Z5118 u32 32) u84 84) u96 96),Z941,Z941⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨Z2556,Z6919,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z319 71),Z3755,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R (R Z5327 u32 32) u96 96),Z1103,Z1103⟩,⟨(R (R Z1973 u104 104) u118 118),Z6226,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z2714 u84 84),(R (R Z7123 u74 74) u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R (R Z4263 u32 32) u96 96),(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5511 u32 32) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2220,(R Z6550 u104 104),Z2220,Z2220⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7442,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4964,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1495 u125 125),Z5708,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2377 126),Z6764,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7692 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R Z5159 u84 84),Z976,Z976⟩,⟨(R u100 Z1848 100),(R Z6026 u119 119),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2610,Z6948,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z368 71),Z3801,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z5380,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6326,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2846 u63 63),Z7216,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z635,(R (R Z4442 u32 32) u96 96),Z635,Z635⟩,⟨Z1349,Z5579,Z1349,Z1349⟩,⟨Z2241,(R Z6634 u104 104),Z2241,Z2241⟩,⟨Z3106,Z7512,Z3106,Z3106⟩⟩,⟨⟨(R Z808 u96 96),Z5006,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1576 u32 32) u63 63),Z5766,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R Z2425 u63 63),Z6807,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3446,Z7785,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3671,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z994,(R Z5188 u84 84),Z994,Z994⟩,⟨Z1879,Z6090,Z1879,Z1879⟩,⟨Z2659,Z6988,Z2659,Z2659⟩⟩,⟨⟨(R Z461 u12 12),Z3839,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1195,Z5424,Z1195,Z1195⟩,⟨(R u121 Z2115 121),Z6390,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z2928 u104 104) u118 118) u119 119) u128 128),Z7307,(R (R (R (R Z2928 u104 104) u118 118) u119 119) u128 128),(R (R (R (R Z2928 u104 104) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4562,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1379,(R (R Z5612 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u76 Z2275 76),Z6714,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7542,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u65 Z856 65),Z5049,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z5799,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6844,Z2454,Z2454⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R Z5086 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1744,Z5845,Z1744,Z1744⟩,⟨(R u57 Z2512 57),(R Z6894 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z294 u69 69),Z3727,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1073 u69 69),(R (R Z5245 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1925,Z6170,Z1925,Z1925⟩,⟨(R Z2691 u36 36),(R Z7074 u74 74),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4131 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1268 121),Z5482,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2187 u74 74),Z6498,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7384,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4927,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5635 u32 32) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2323,(R Z6741 u74 74),Z2323,Z2323⟩,⟨Z3357,Z7595,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R (R Z5122 u32 32) u84 84) u96 96),Z958,Z958⟩,⟨(R Z1790 u36 36),Z5978,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2576,Z6924,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z327 71),Z3775,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R (R Z5343 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1977,Z6254,Z1977,Z1977⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7156 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z599,(R (R Z4319 u32 32) u96 96),Z599,Z599⟩,⟨Z1315,(R (R Z5515 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2226,(R Z6566 u119 119),Z2226,Z2226⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7465,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z758,Z4975,Z758,Z758⟩,⟨(R Z1499 u125 125),Z5736,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2386 126),(R Z6774 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,Z7716,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3637,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R Z5168 u84 84),Z980,Z980⟩,⟨(R u100 Z1858 100),Z6042,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2619,Z6959,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z392 1),Z3808,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z5386,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z6342,Z2044,Z2044⟩,⟨(R Z2850 u63 63),Z7236,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4450 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1364,(R (R Z5599 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2248,Z6658,Z2248,Z2248⟩,⟨(R Z3120 u128 128),(R Z7517 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z5014,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1590,Z5772,Z1590,Z1590⟩,⟨Z2429,(R Z6813 u104 104),Z2429,Z2429⟩,⟨Z3456,Z7806,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3679,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1034,Z5200,Z1034,Z1034⟩,⟨Z1898,(R Z6106 u74 74),Z1898,Z1898⟩,⟨Z2663,Z7016,Z2663,Z2663⟩⟩,⟨⟨Z506,Z3858,Z506,Z506⟩,⟨(R (R Z1207 u8 8) u32 32),(R (R Z5433 u32 32) u96 96),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R u121 Z2123 121),Z6406,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z7320,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z686,Z4663,Z686,Z686⟩,⟨Z1386,(R (R Z5617 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u100 Z2279 100),Z6719,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3317,(R Z7557 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z873,(R (R (R Z5060 u32 32) u84 84) u96 96),Z873,Z873⟩,⟨(R u65 Z1698 65),Z5805,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2462 64),(R Z6864 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5099 u84 84),Z917,Z917⟩,⟨(R u100 Z1752 100),Z5855,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2538 121),(R Z6898 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3735,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1077,Z5296,Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),Z6186,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u100 Z2695 100),(R Z7082 u74 74),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4151 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1276 121),Z5491,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R Z6514 u104 104),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7400,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4939 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5640 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2334,(R (R Z6747 u74 74) u119 119),Z2334,Z2334⟩,⟨Z3375,(R Z7613 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5141 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1794 100),Z5994,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6931 u119 119),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z3782,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u118 118),(R (R Z5347 u32 32) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1987 7),Z6278,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R Z7164 u74 74) u104 104),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z620,(R (R Z4426 u32 32) u96 96),Z620,Z620⟩,⟨Z1336,Z5540,Z1336,Z1336⟩,⟨Z2233,Z6594,Z2233,Z2233⟩,⟨(R u121 Z3059 121),Z7490,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),(R (R Z4982 u32 32) u96 96),(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨(R u126 Z1544 126),Z5745,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),Z6791,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z7728,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,(R Z5175 u84 84),Z984,Z984⟩,⟨(R (R u100 Z1865 100) u104 104),Z6058,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2635,(R Z6966 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z428 65),Z3822,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),Z5397,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2056 u8 8) u36 36),Z6358,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2885,Z7288,Z2885,Z2885⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4457 u32 32) u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1369,(R (R Z5603 u32 32) u96 96),Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6682 u104 104),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 Z3206 126),Z7522,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z840 65),Z5022,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1595 127),Z5781,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2435 127),(R Z6828 u119 119),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3471,(R Z7825 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z267,Z3692,Z267,Z267⟩,⟨Z1049,Z5206,Z1049,Z1049⟩,⟨Z1903,(R Z6122 u74 74),Z1903,Z1903⟩,⟨Z2667,(R Z7026 u119 119),Z2667,Z2667⟩⟩,⟨⟨(R Z517 u12 12),Z3863,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5437 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2131,Z6426,Z2131,Z2131⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z699 u74 74),(R Z4906 u84 84),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1391,(R (R Z5621 u32 32) u96 96),Z1391,Z1391⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6725,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3322,Z7578,Z3322,Z3322⟩⟩,⟨⟨Z882,(R Z5066 u84 84),Z882,Z882⟩,⟨(R u65 Z1704 65),Z5812,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,(R Z6874 u104 104),Z2472,Z2472⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,(R Z5077 u84 84),Z899,Z899⟩,⟨Z1730,Z5830,Z1730,Z1730⟩,⟨Z2487,(R Z6887 u74 74),Z2487,Z2487⟩⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,⟨Z1056,(R (R Z5238 u32 32) u96 96),Z1056,Z1056⟩,⟨Z1914,(R Z6142 u74 74),Z1914,Z1914⟩,⟨Z2675,(R Z7056 u74 74),Z2675,Z2675⟩⟩,⟨⟨(R u76 Z523 76),Z3881,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1235,Z5462,Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6446 u119 119),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),(R Z7338 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z704 u74 74),(R Z4915 u84 84),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1403,(R (R Z5627 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6731 u74 74),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3328,Z7588,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z5113 u84 84),Z935,Z935⟩,⟨Z1757,Z5869,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6905,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3750,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5314 u32 32) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1959,Z6206,Z1959,Z1959⟩,⟨(R u100 Z2704 100),(R Z7105 u74 74),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4202 u32 32) u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1288,Z5504,Z1288,Z1288⟩,⟨Z2210,Z6538,Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z7412,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4950,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1484,(R (R Z5647 u32 32) u96 96),Z1484,Z1484⟩,⟨(R Z2345 u125 125),Z6757,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,Z7676,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5155 u84 84),Z973,Z973⟩,⟨Z1817,Z6014,Z1817,Z1817⟩,⟨Z2602,Z6938,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z363 71),Z3795,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,Z5371,Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6314,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2829,Z7205,Z2829,Z2829⟩⟩,⟨⟨Z628,(R (R Z4435 u32 32) u96 96),Z628,Z628⟩,⟨Z1341,Z5569,Z1341,Z1341⟩,⟨Z2238,Z6618,Z2238,Z2238⟩,⟨(R u64 Z3090 64),(R Z7496 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4987 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1564,Z5758,Z1564,Z1564⟩,⟨Z2408,Z6800,Z2408,Z2408⟩,⟨Z3441,Z7764,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3663,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z989,(R Z5184 u84 84),Z989,Z989⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨Z2648,Z6976,Z2648,Z2648⟩⟩,⟨⟨Z450,Z3833,Z450,Z450⟩,⟨(R u71 Z1172 71),Z5413,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),Z6378,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z2898 64),Z7297,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z663,Z4553,Z663,Z663⟩,⟨Z1376,(R (R Z5609 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2271,(R Z6706 u119 119),Z2271,Z2271⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7529,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z5042,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2444 127),Z6835,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3489,(R Z7844 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,(R Z5081 u84 84),Z910,Z910⟩,⟨(R Z1738 u36 36),Z5840,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6891 u74 74),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨Z291,Z3716,Z291,Z291⟩,⟨Z1067,(R (R Z5242 u32 32) u96 96),Z1067,Z1067⟩,⟨(R Z1922 u69 69),(R Z6158 u74 74),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2684,(R Z7068 u74 74),Z2684,Z2684⟩⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,⟨(R u57 Z1248 57),Z5476,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z6478,Z2183,Z2183⟩,⟨(R u121 Z2961 121),(R Z7348 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4922,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u76 Z1423 76),(R (R Z5632 u32 32) u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6735 u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3352,(R Z7592 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨Z942,(R (R (R Z5119 u32 32) u84 84) u96 96),Z942,Z942⟩,⟨Z1779,Z5966,Z1779,Z1779⟩,⟨Z2560,Z6920,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z320 71),Z3756,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1104,Z5336,Z1104,Z1104⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6230 u119 119),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2719,(R Z7126 u74 74),Z2719,Z2719⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z4278,(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨(R Z1312 u58 58),(R (R Z5512 u32 32) u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2222,Z6554,Z2222,Z2222⟩,⟨(R u121 Z3046 121),Z7459,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4966 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1496 u125 125),Z5722,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2380 126),Z6765,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7695,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3632,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z977,(R Z5162 u84 84),Z977,Z977⟩,⟨(R u100 Z1852 100),(R Z6030 u74 74),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2611 u118 118),Z6949,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z386 u104 104),Z3803,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1139 7),Z5383,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6330 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2847 u63 63),Z7217,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z637,(R (R Z4443 u32 32) u96 96),Z637,Z637⟩,⟨Z1358,Z5582,Z1358,Z1358⟩,⟨Z2242,Z6638,Z2242,Z2242⟩,⟨Z3117,Z7514,Z3117,Z3117⟩⟩,⟨⟨Z811,Z5008,Z811,Z811⟩,⟨(R (R Z1577 u32 32) u63 63),Z5768,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2426 u63 63),Z6808,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3451,(R Z7789 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3674,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z996,(R Z5190 u84 84),Z996,Z996⟩,⟨Z1893,Z6094,Z1893,Z1893⟩,⟨(R Z2660 u119 119),Z6990,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R Z462 u12 12),Z3840,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1203 u8 8) u32 32),Z5428,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨(R u121 Z2117 121),Z6394,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2929 u104 104) u119 119) u128 128),Z7309,(R (R (R Z2929 u104 104) u119 119) u128 128),(R (R (R Z2929 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4594,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1381,(R (R Z5613 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u100 Z2276 100),Z6715,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7547 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z859,Z5051,Z859,Z859⟩,⟨(R u65 Z1692 65),Z5800,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6846,Z2459,Z2459⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1746,Z5848,Z1746,Z1746⟩,⟨(R u57 Z2518 57),(R Z6895 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z295 u69 69),Z3729,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1074 u69 69),Z5266,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1928,Z6174,Z1928,Z1928⟩,⟨(R Z2692 u36 36),(R (R Z7077 u74 74) u104 104),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1270 121),Z5485,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u74 74),Z6502,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7388 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4931,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1447,(R (R Z5636 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2325,(R Z6742 u74 74),Z2325,Z2325⟩,⟨Z3359,(R Z7596 u119 119),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3586,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R (R (R Z5123 u32 32) u84 84) u96 96),Z961,Z961⟩,⟨Z1791,Z5982,Z1791,Z1791⟩,⟨(R (R Z2581 u54 54) u58 58),Z6925,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3776,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1113,(R (R Z5344 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u7 Z1981 7),Z6262,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7158 u74 74) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z609,(R (R Z4370 u32 32) u96 96),Z609,Z609⟩,⟨Z1316,(R (R Z5517 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2228,Z6570,Z2228,Z2228⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7472,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),Z4976,(R (R (R Z779 u8 8) u12 12) u32 32),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨(R u126 Z1533 126),Z5741,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2388 126),Z6779,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3417,(R Z7718 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3641,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,(R Z5170 u84 84),Z981,Z981⟩,⟨(R u100 Z1859 100),Z6046,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2620,Z6960,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z398 1),Z3809,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z5388,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z6346 u119 119),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R Z2851 u63 63),Z7246,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4451 u32 32) u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1365,(R (R Z5600 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2254,(R Z6670 u119 119),Z2254,Z2254⟩,⟨Z3121,Z7518,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z821 1),Z5015,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1591,Z5776,Z1591,Z1591⟩,⟨(R u127 Z2430 127),Z6814,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3458,(R Z7809 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5201,Z1044,Z1044⟩,⟨Z1899,(R Z6110 u74 74),Z1899,Z1899⟩,⟨(R Z2664 u119 119),Z7018,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨Z1212,(R (R Z5434 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 Z2125 121),Z6410,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),Z7322,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z687,Z4667,Z687,Z687⟩,⟨Z1387,(R (R Z5618 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2280,Z6720,Z2280,Z2280⟩,⟨Z3318,Z7568,Z3318,Z3318⟩⟩,⟨⟨Z875,(R Z5063 u84 84),Z875,Z875⟩,⟨(R u65 Z1700 65),Z5808,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,(R Z6868 u119 119),Z2463,Z2463⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,(R Z5100 u84 84),Z919,Z919⟩,⟨(R u100 Z1753 100),Z5858,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2541 121),(R Z6899 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3737,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5300,Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),Z6190,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2697,(R Z7084 u74 74),Z2697,Z2697⟩⟩,⟨⟨(R u76 Z582 76),(R Z4154 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6518,Z2196,Z2196⟩,⟨Z3018,Z7403,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z733 71),Z4941,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5641 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,Z6750,Z2336,Z2336⟩,⟨Z3376,(R Z7618 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z5146 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1796 100),Z5998,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6932,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z3783,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),(R (R Z5348 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),Z6294,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z7165 u74 74) u104 104),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z621,(R (R Z4427 u32 32) u96 96),Z621,Z621⟩,⟨(R Z1337 u74 74),Z5545,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2234,Z6602,Z2234,Z2234⟩,⟨(R u121 Z3060 121),Z7491,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4983 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u126 Z1545 126),Z5748,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z6793,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z7739,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3647,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z985,(R Z5176 u84 84),Z985,Z985⟩,⟨(R (R u100 Z1866 100) u104 104),Z6062,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2637,Z6967,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z430 65),Z3823,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),Z5401,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨(R u64 Z2886 64),(R Z7292 u119 119),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z652,(R (R Z4458 u32 32) u96 96),Z652,Z652⟩,⟨Z1370,(R (R Z5604 u32 32) u96 96),Z1370,Z1370⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z6686 u104 104) u119 119),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 Z3209 126),Z7523,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z843 65),Z5027,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1597 127),Z5783,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2437 127),Z6829,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3472,Z7828,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3694,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1050,(R (R Z5209 u32 32) u96 96),Z1050,Z1050⟩,⟨Z1905,(R Z6126 u74 74),Z1905,Z1905⟩,⟨Z2668,(R Z7027 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R Z518 u12 12),Z3864,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1231 u84 84),(R (R Z5438 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2136,(R Z6430 u104 104),Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7333,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z700 u74 74),(R (R (R Z4908 u32 32) u84 84) u96 96),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨Z1393,(R (R Z5622 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u76 Z2284 76),(R Z6726 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3323,Z7581,Z3323,Z3323⟩⟩,⟨⟨Z885,(R Z5067 u84 84),Z885,Z885⟩,⟨Z1706,Z5814,Z1706,Z1706⟩,⟨(R u64 Z2473 64),(R Z6880 u119 119),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42780 ok42780)
