import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s29780 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126452897726518) (lf 548869) (lf 548869)) (node (lf 6912663591) (lf 1080983768879988826) (lf 6912663591) (lf 6912663591)) (node (lf 14698586323) (lf 1117019159478976612) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 7969732111551181389844) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797105876965343236) (lf 9060515926) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578646) (lf 1035951066443415606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 134702523777060) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 7969759134248457289750) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 10469687350) (lf 1220629) (lf 1220629)) (node (lf 14295802051) (lf 112163071754316) (lf 14295802051) (lf 14295802051)) (node (lf 6913024067) (lf 8191020976244990836744) (lf 6913024067) (lf 6913024067)) (node (lf 3359063) (lf 747687701318516772) (lf 3359063) (lf 3359063))) (node (node (lf 990878240020267148) (lf 136349911810148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114912724033677) (lf 8486484175180238897236) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941709) (lf 8560289124092278980616) (lf 1941709) (lf 1941709)) (node (lf 10469425163) (lf 999907975236206640) (lf 10469425163) (lf 10469425163)))) (node (node (node (lf 1204363) (lf 139650460082302) (lf 1204363) (lf 1204363)) (node (lf 7046832137) (lf 12886425654) (lf 7046832137) (lf 7046832137)) (node (lf 119311307415701) (lf 1103475376321282056) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 936849887495585812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 1035947767908483083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564735) (lf 119859653853274) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 1103500667102363686) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457321) (lf 7453367393773962166294) (lf 3457321) (lf 3457321))) (node (node (lf 5838725143) (lf 131953878859888) (lf 5838725143) (lf 5838725143)) (node (lf 13356277897) (lf 1008926176184107098) (lf 13356277897) (lf 13356277897)) (node (lf 57731273252903) (lf 828747002958528520) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490145) (lf 882806693040783396) (lf 3490145) (lf 3490145))) (node (node (lf 14966595743) (lf 131952938975286) (lf 14966595743) (lf 14966595743)) (node (lf 6375989323) (lf 9372026969911710318676) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 8559955859918876213260) (lf 140203907735783) (lf 140203907735783)) (node (lf 123155772080139) (lf 1044946176573243466) (lf 123155772080139) (lf 123155772080139)))) (node (node (node (lf 13221568645) (lf 131954281152523) (lf 13221568645) (lf 13221568645)) (node (lf 129753983303844) (lf 131954281152566) (lf 129753983303844) (lf 129753983303844)) (node (lf 53332287348821) (lf 134699570036748) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 8560289130689348747284) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187857) (lf 126450683117579) (lf 1187857) (lf 1187857)) (node (lf 1144019871287689374) (lf 981901279482298452) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1008928926708908190) (lf 134705074077790) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 8191120065332397817882) (lf 3522871) (lf 3522871))) (node (node (lf 5972860937) (lf 1035940074951065676) (lf 5972860937) (lf 5972860937)) (node (lf 15638143113) (lf 8043735291414593568844) (lf 15638143113) (lf 15638143113)) (node (lf 9076870068535266394278) (lf 8191093033839028895752) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408241) (lf 8560289139485441769508) (lf 3408241) (lf 3408241))) (node (node (lf 123708011454621) (lf 123158188621920) (lf 123708011454621) (lf 123708011454621)) (node (lf 1712209) (lf 139646433263702) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 101164465389580) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 112161729380363) (lf 8781650087062056714310) (lf 112161729380363) (lf 112161729380363)))) (node (node (node (lf 1122313) (lf 1008922873824018516) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 1035944469373550646) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 1103496267982045206) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7231862349700968775702) (lf 3449251) (lf 3449251))) (node (node (lf 14027071633) (lf 12483657884) (lf 14027071633) (lf 14027071633)) (node (lf 15235326147) (lf 123157785378912) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 5460866824533992112136) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342667) (lf 882793492458635296) (lf 3342667) (lf 3342667))) (node (node (lf 120409073868947) (lf 131951865233494) (lf 120409073868947) (lf 120409073868947)) (node (lf 14698537163) (lf 1008918473428697164) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803303) (lf 909828288926007304) (lf 136905372803303) (lf 136905372803303)) (node (lf 3539321) (lf 8191246172719034187814) (lf 3539321) (lf 3539321))) (node (node (lf 12013854883) (lf 981901278542774356) (lf 12013854883) (lf 12013854883)) (node (lf 15101206733) (lf 9150621008329054142554) (lf 15101206733) (lf 15101206733)) (node (lf 1666396739890462770) (lf 8559964871516177481748) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12483354678)))) (node (node (node (node (lf 286739) (lf 136348502523958) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 1035951071141085280) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569875) (lf 1144050653250650212) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 828753600833699860) (lf 8523800663) (lf 8523800663))) (node (node (lf 95118293082253) (lf 126450683002891) (lf 95118293082253) (lf 95118293082253)) (node (lf 16644571321) (lf 131948912345142) (lf 16644571321) (lf 16644571321)) (node (lf 14832853149) (lf 1103496268921569316) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 936831191234248726) (lf 3424537) (lf 3424537))) (node (node (lf 696341) (lf 126454307012662) (lf 696341) (lf 696341)) (node (lf 954875284410613892) (lf 1008922877649223764) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859779) (lf 5903633718300100444168) (lf 1859779) (lf 1859779)) (node (lf 3539287) (lf 7969741127546529169444) (lf 3539287) (lf 3539287))) (node (node (lf 2214846487) (lf 1117024659453182064) (lf 2214846487) (lf 2214846487)) (node (lf 8707854109071898132676) (lf 1008922871475208276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 5903624713299868942348) (lf 15906480301) (lf 15906480301)) (node (lf 12886179975) (lf 1044953867785797680) (lf 12886179975) (lf 12886179975)))) (node (node (node (lf 1597587) (lf 12885606407) (lf 1597587) (lf 1597587)) (node (lf 1342097980609806346) (lf 12483067958) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 9002984002601856041108) (lf 1103489669972656136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 7969849205141493235732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433745) (lf 1144034161180262490) (lf 1433745) (lf 1433745)) (node (lf 1432213954964602910) (lf 131954281758832) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 69825364451415) (lf 134702925594672) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 7674737329858134196246) (lf 3260715) (lf 3260715))) (node (node (lf 86871553228934) (lf 116561118724180) (lf 86871553228934) (lf 86871553228934)) (node (lf 15638143175) (lf 1117012567241195610) (lf 15638143175) (lf 15638143175)) (node (lf 108203214782563847118798886) (lf 720650710391455752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424613) (lf 999900283352629284) (lf 3424613) (lf 3424613))) (node (node (lf 12819095703) (lf 112162669690956) (lf 12819095703) (lf 12819095703)) (node (lf 7449862223) (lf 1035947767908483158) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 675616913140924428) (lf 16040911055) (lf 16040911055)) (node (lf 136349911933048) (lf 1071971072872398928) (lf 136349911933048) (lf 136349911933048)))) (node (node (node (lf 11074183301) (lf 139650862661643) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 112155958018102) (lf 1433647) (lf 1433647)) (node (lf 6510288983) (lf 1103512759985618956) (lf 6510288983) (lf 6510288983)) (node (lf 140204310388927) (lf 8191048005539336503318) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5435957261) (lf 136348770959460) (lf 5435957261) (lf 5435957261)) (node (lf 106115624272032) (lf 1117009268303659092) (lf 106115624272032) (lf 106115624272032)) (node (lf 1144036915530023070) (lf 1103500669115629636) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275651919880) (lf 116558702231636) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1044953874094915720) (lf 8855392030659290234956) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870067985174806694) (lf 7305658325498614562824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506545) (lf 972868784883105830) (lf 3506545) (lf 3506545))) (node (node (lf 1008911880453079196) (lf 136352328155256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 53331750395921) (lf 1144046255204073558) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107217) (lf 909828289194442764) (lf 132507192107217) (lf 132507192107217)) (node (lf 119858310889483) (lf 8560289168072744091736) (lf 119858310889483) (lf 119858310889483)))) (node (node (node (lf 1138699) (lf 1035944469373550603) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 119852807929910) (lf 7583703087) (lf 7583703087)) (node (lf 1558297154224209946) (lf 1103475377529241626) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 8191093041535610290198) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 11544002646) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 1144037463137697888) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 7231754255613330292744) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457357) (lf 1044923081459892256) (lf 3457357) (lf 3457357))) (node (node (lf 8043618171440365453450) (lf 119857237229658) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535388921925) (lf 1144026463994675276) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549880550) (lf 1044936277747367944) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359103) (lf 8191327237512327004198) (lf 3359103) (lf 3359103))) (node (node (lf 1351717) (lf 1080980470345105492) (lf 1351717) (lf 1351717)) (node (lf 123709085556881) (lf 9372063002007264231514) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 6125039689778361270292) (lf 2007219) (lf 2007219)) (lf 116557292929078)))) (node (node (node (node (lf 1138821) (lf 116560715898964) (lf 1138821) (lf 1138821)) (node (lf 2617548809) (lf 131952938975332) (lf 2617548809) (lf 2617548809)) (node (lf 48933972254741) (lf 9372063014101892137072) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 7674593213570546450452) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479093893) (lf 131948912230411) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015911276699) (lf 1117019159478976566) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 1103512761596231716) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 891813891356016662) (lf 3195163) (lf 3195163))) (node (node (lf 85771907383428) (lf 12886425756) (lf 85771907383428) (lf 85771907383428)) (node (lf 12027736550504854511622) (lf 1117009268706312276) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731139018789) (lf 675614714117668872) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473755) (lf 7010528450110397169700) (lf 3473755) (lf 3473755))) (node (node (lf 4228112411) (lf 12886310966) (lf 4228112411) (lf 4228112411)) (node (lf 8707854107422429315212) (lf 9371954912317672259668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574799) (lf 666609713886167052) (lf 69826572574799) (lf 69826572574799)) (node (lf 112160656154700) (lf 909834889216999492) (lf 112160656154700) (lf 112160656154700)))) (node (node (node (lf 1409392645) (lf 119859653066763) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 139650460008502) (lf 12550774955) (lf 12550774955)) (node (lf 52232775720983) (lf 1103500665089097736) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521802424) (lf 7969885233938512265236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695883) (lf 1035951066443415563) (lf 1695883) (lf 1695883)) (node (lf 106115691405471) (lf 112162668986444) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 134704670638128) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 8191327228716233981974) (lf 3391797) (lf 3391797))) (node (node (lf 2214780949) (lf 12886179940) (lf 2214780949) (lf 2214780949)) (node (lf 15638077637) (lf 1117015865776078944) (lf 15638077637) (lf 15638077637)) (node (lf 131407277777095) (lf 8191075019440519381000) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359079) (lf 8191237164420267802660) (lf 3359079) (lf 3359079))) (node (node (lf 6509830175) (lf 123157785968736) (lf 6509830175) (lf 6509830175)) (node (lf 16040730831) (lf 123152013983830) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452495) (lf 7674521151578461880332) (lf 140203773452495) (lf 140203773452495)) (node (lf 11543830582) (lf 1044957171689521246) (lf 11543830582) (lf 11543830582)))) (node (node (node (lf 73735) (lf 981896874993221643) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 1035940071326974006) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 1103496267847827476) (lf 8120901717) (lf 8120901717)) (node (lf 140204243271870) (lf 828750302432985110) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3288604689) (lf 1117019159478976523) (lf 3288604689) (lf 3288604689)) (node (lf 12953518240) (lf 126456320278614) (lf 12953518240) (lf 12953518240)) (node (lf 53332689952801) (lf 1103509465343000646) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 7969732118148251156512) (lf 3162439) (lf 3162439))) (node (node (lf 10404368998033136959498) (lf 1035944472997576788) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 50032947060803) (lf 1008918473160179788) (lf 50032947060803) (lf 50032947060803)) (node (lf 7047274597) (lf 8560036922513145774088) (lf 7047274597) (lf 7047274597)) (node (lf 3506547) (lf 891813892429758502) (lf 3506547) (lf 3506547))) (node (node (lf 2617548835) (lf 981896880496263244) (lf 2617548835) (lf 2617548835)) (node (lf 12396716465226540220432) (lf 8855446081551400173658) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507124990160) (lf 5903633724897170210836) (lf 132507124990160) (lf 132507124990160)) (lf 11543543819))) (node (node (node (lf 614411) (lf 1117009263874179083) (lf 614411) (lf 614411)) (node (lf 450611) (lf 136347495612470) (lf 450611) (lf 450611)) (node (lf 121510733373595) (lf 134700912214048) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 7231871356900223533078) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 126455381196902) (lf 12013707411) (lf 12013707411)) (node (lf 55531042021443) (lf 139650460008548) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764448) (lf 5534689829625983565832) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293521) (lf 999900283084193824) (lf 3293521) (lf 3293521))) (node (node (lf 121506840682651) (lf 1144034162589548634) (lf 121506840682651) (lf 121506840682651)) (node (lf 1495239061920104516) (lf 1008922871206690900) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040878283) (lf 7969885227341442498568) (lf 16040878283) (lf 16040878283)) (node (lf 3473791) (lf 8781650069469870669862) (lf 3473791) (lf 3473791))) (node (node (lf 11544076450) (lf 123156845822038) (lf 11544076450) (lf 11544076450)) (node (lf 16174948497) (lf 1144037459110953056) (lf 16174948497) (lf 16174948497)) (node (lf 1859795) (lf 8191075026037589147668) (lf 1859795) (lf 1859795)) (lf 5771804683)))) (node (node (node (node (lf 1138823) (lf 126456320548966) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 1117019162968784998) (lf 7046750217) (lf 7046750217)) (node (lf 1531272257522401300) (lf 1103466580228128776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 139654621749478) (lf 101165002260500) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 7526974222789667537028) (lf 1008926169741606923) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104466155454618) (lf 1144050653250650166) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034775) (lf 1103486373450989606) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 1044936278686892054) (lf 3277089) (lf 3277089))) (node (node (lf 954848892909928580) (lf 119859250954330) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1035941177349128326) (lf 12885721174) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603338648727093284) (lf 7305586267904576503816) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375457) (lf 972867685371478052) (lf 3375457) (lf 3375457))) (node (node (lf 6375858207) (lf 119858310889526) (lf 6375858207) (lf 6375858207)) (node (lf 5436465223) (lf 8855473099850629562452) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 7453151215494289850380) (lf 16175194343) (lf 16175194343)) (node (lf 10470088790) (lf 999907981276201030) (lf 10470088790) (lf 10470088790)))) (node (node (node (lf 4630683653) (lf 12886040676) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 119859653066806) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215151174) (lf 1103463281961631756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941725) (lf 7969930269934786052116) (lf 1941725) (lf 1941725))) (node (node (lf 1433759) (lf 1117015862219309152) (lf 1433759) (lf 1433759)) (node (lf 140200551866543) (lf 1080976073238118476) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862815) (lf 134703329247300) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359031) (lf 8781695096670051434518) (lf 3359031) (lf 3359031))) (node (node (lf 5972959255) (lf 139650862907518) (lf 5972959255) (lf 5972959255)) (node (lf 15637979273) (lf 1144040762075234406) (lf 15637979273) (lf 15637979273)) (node (lf 131407143526567) (lf 828752500516749320) (lf 131407143526567) (lf 131407143526567)) (node (lf 3285391) (lf 8191291207615796346916) (lf 3285391) (lf 3285391))) (node (node (lf 123705863954589) (lf 112163072344140) (lf 123705863954589) (lf 123705863954589)) (node (lf 14966972615) (lf 1144037459110920278) (lf 14966972615) (lf 14966972615)) (node (lf 62129856913489) (lf 8191093036038052151308) (lf 62129856913489) (lf 62129856913489)) (node (lf 12483657867) (lf 8191327255104513048646) (lf 12483657867) (lf 12483657867)))) (node (node (node (lf 1122439) (lf 116554004594699) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 116554004594742) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 1103473178237517846) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 8560009908611962896406) (lf 3195139) (lf 3195139))) (node (node (lf 10805715085) (lf 1117024658312331376) (lf 10805715085) (lf 10805715085)) (node (lf 6644359235) (lf 119859250495578) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738332016672) (lf 1103509466550960216) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293511) (lf 828753601639006240) (lf 3293511) (lf 3293511))) (node (node (lf 120407060603027) (lf 119857237147734) (lf 120407060603027) (lf 120407060603027)) (node (lf 13893214411) (lf 1144026463994560588) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 999873890375565320) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424633) (lf 999900283486847014) (lf 3424633) (lf 3424633))) (node (node (lf 11476967587) (lf 1080976072298594380) (lf 11476967587) (lf 11476967587)) (node (lf 123709085573325) (lf 1080983764853358682) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 828744804740546580) (lf 974899) (lf 974899)) (lf 131952939196528))) (node (node (node (lf 1663115) (lf 119852807929867) (lf 1663115) (lf 1663115)) (node (lf 303125) (lf 1080983764853276726) (lf 303125) (lf 303125)) (node (lf 999920078253867210) (lf 1103509462792863776) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 8191102048734865047574) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 12483526710) (lf 14161207443) (lf 14161207443)) (node (lf 11953868503918561476612) (lf 1144050657277231224) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 666607514862911496) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 8191327234213792120864) (lf 3424597) (lf 3424597))) (node (node (lf 121506572181645) (lf 1117015863360159840) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912724082829) (lf 1117009263874195540) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857723052202) (lf 7969930263337716285448) (lf 130857723052202) (lf 130857723052202)) (node (lf 126452897726475) (lf 118759604551728) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 1368103) (lf 136350985551958) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 828752501322055700) (lf 2040053) (lf 2040053)) (lf 123151745204235))))) (node (node (node (node (node (lf 155659) (lf 126453166161974) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1117012565899018330) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 1144040757645852772) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 8191093040436098662420) (lf 8121147479) (lf 8121147479))) (node (node (lf 1207006482650996746) (lf 6711590923) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11437512780695877238806) (lf 1080987063388209206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 1103486373316771876) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 101165136478230) (lf 3227927) (lf 3227927))) (node (node (lf 172051) (lf 119857237147702) (lf 172051) (lf 172051)) (node (lf 14295867589) (lf 1117004870659801164) (lf 14295867589) (lf 14295867589)) (node (lf 6913024035) (lf 8559955857719852957704) (lf 6913024035) (lf 6913024035)) (node (lf 3408215) (lf 828753601907441700) (lf 3408215) (lf 3408215))) (node (node (lf 990879889489035404) (lf 139648446742628) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 121510062301325) (lf 8855419056655101018196) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941677) (lf 8781650052977196253192) (lf 1941677) (lf 1941677)) (node (lf 10470121526) (lf 1044943972181000240) (lf 10470121526) (lf 10470121526)))) (node (node (node (lf 1335435) (lf 112163071557643) (lf 1335435) (lf 1335435)) (node (lf 1333122667527847972) (lf 112162668904502) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 121510330671253) (lf 134699301601288) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307046488) (lf 972878684514615316) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187979) (lf 1080983766665396314) (lf 1187979) (lf 1187979)) (node (lf 69823216672815) (lf 123158188736608) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001951) (lf 1103503965637296166) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522857) (lf 7674728322658879438870) (lf 3522857) (lf 3522857))) (node (node (lf 5838921751) (lf 136351925371000) (lf 5838921751) (lf 5838921751)) (node (lf 14564335815) (lf 119859653148762) (lf 14564335815) (lf 14564335815)) (node (lf 56631493189671) (lf 7969687068957837836296) (lf 56631493189671) (lf 56631493189671)) (node (lf 3514795) (lf 891813892295540772) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 136350985551926) (lf 10671579287) (lf 10671579287)) (node (lf 7449731147) (lf 9372062998708729348180) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 8781316788803793485836) (lf 140203907735759) (lf 140203907735759)) (node (lf 10469801995) (lf 972891881070067792) (lf 10469801995) (lf 10469801995)))) (node (node (node (lf 10000375941) (lf 136352327852152) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303820) (lf 136352327729206) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526426882133) (lf 134702523580428) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640382) (lf 8781695095570539806740) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1140957193) (lf 131948912345099) (lf 1140957193) (lf 1140957193)) (node (lf 1144019871287591070) (lf 1008922877246570580) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144037465621479582) (lf 134705745166440) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277119) (lf 101165404913690) (lf 3277119) (lf 3277119))) (node (node (lf 5972959241) (lf 1080976071224852556) (lf 5972959241) (lf 5972959241)) (node (lf 1044953874766020804) (lf 8265096220299510841420) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 8781695141208057757862) (lf 8560027915313891016712) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441009) (lf 828755801064947750) (lf 3441009) (lf 3441009))) (node (node (lf 123708011454609) (lf 12886311012) (lf 123708011454609) (lf 123708011454609)) (node (lf 53331750412365) (lf 1080990361923141718) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657386792662138928) (lf 936825693676109836) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 116559775956999) (lf 8560262142076933308496) (lf 116559775956999) (lf 116559775956999)))) (node (node (node (lf 139273) (lf 1008922874092453972) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 1080980466318344246) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 1103500666028621846) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 7305649325995941199894) (lf 3482023) (lf 3482023))) (node (node (lf 936836693155217544) (lf 12886311068) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 13624729795) (lf 1035951072080609376) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 6124949611188743929864) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375437) (lf 891800691847594016) (lf 3375437) (lf 3375437))) (node (node (lf 6862900449933387776138) (lf 136349911810134) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14698504387) (lf 8486511192379956658252) (lf 14698504387) (lf 14698504387)) (node (lf 16175145191) (lf 936849886690279432) (lf 16175145191) (lf 16175145191)) (node (lf 3187075) (lf 8560181054193896308774) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 1008922876307046484) (lf 15235080355) (lf 15235080355)) (node (lf 16174948557) (lf 9371981937213971415130) (lf 16174948557) (lf 16174948557)) (node (lf 2023669) (lf 6051225691885624573972) (lf 2023669) (lf 2023669)) (lf 12886007862)))) (node (node (node (node (lf 548899) (lf 139647037456438) (lf 548899) (lf 548899)) (node (lf 126455515504774) (lf 1117015864433901664) (lf 126455515504774) (lf 126455515504774)) (node (lf 981901281160872082) (lf 9150666050922397696102) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800631) (lf 7231871355800711905300) (lf 8523800631) (lf 8523800631))) (node (node (lf 112710479126669) (lf 126453166162006) (lf 112710479126669) (lf 112710479126669)) (node (lf 2031801) (lf 136347495727158) (lf 2031801) (lf 2031801)) (node (lf 15101305045) (lf 1103500666968145956) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 972859988790083606) (lf 3490073) (lf 3490073))) (node (node (lf 5704425477) (lf 131951865233462) (lf 5704425477) (lf 5704425477)) (node (lf 1630279) (lf 116561118265428) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 6051207670890045292552) (lf 1859747) (lf 1859747)) (node (lf 3359067) (lf 8191102056431446442020) (lf 3359067) (lf 3359067))) (node (node (lf 4228128799) (lf 1144046257217454192) (lf 4228128799) (lf 4228128799)) (node (lf 8117504253868195217548) (lf 8486511196778003169364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999)) (node (lf 12886179851) (lf 1071975465952673840) (lf 12886179851) (lf 12886179851)))) (node (node (node (lf 1597603) (lf 12886007894) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 126456320278582) (lf 102816082665643) (lf 102816082665643)) (node (lf 9003002017000365523092) (lf 1103490769484300296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136904835801273) (lf 7453367392674450538516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695889) (lf 123154362826848) (lf 1695889) (lf 1695889)) (node (lf 11732696719070564040734) (lf 136352328269944) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105784551419033653416149022) (lf 134703328297008) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7674755344256643710998) (lf 3309867) (lf 3309867))) (node (node (lf 10134634630) (lf 12886179926) (lf 10134634630) (lf 10134634630)) (node (lf 14564253833) (lf 1144034165005467738) (lf 14564253833) (lf 14564253833)) (node (lf 131407277777123) (lf 828750301493461000) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457381) (lf 1044936279626416164) (lf 3457381) (lf 3457381))) (node (node (lf 14966579351) (lf 116560716202068) (lf 14966579351) (lf 14966579351)) (node (lf 14027448523) (lf 1080983764853276758) (lf 14027448523) (lf 14027448523)) (node (lf 16040911023) (lf 7231799293808627335180) (lf 16040911023) (lf 16040911023)) (node (lf 136349911810059) (lf 999917876880851032) (lf 136349911810059) (lf 136349911810059)))) (node (node (node (lf 13221666949) (lf 954875276826345479) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 981896874993221686) (lf 3288719403) (lf 3288719403)) (node (lf 8120901719) (lf 1103473178103300116) (lf 8120901719) (lf 8120901719)) (node (lf 140204310257855) (lf 6051252714582900473878) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214731785) (lf 139646433263627) (lf 2214731785) (lf 2214731785)) (node (lf 12953567416) (lf 1144030866067931220) (lf 12953567416) (lf 12953567416)) (node (lf 1843297) (lf 1103509465208782916) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 6125057710773940551712) (lf 3178821) (lf 3178821))) (node (node (lf 1261056276323024904) (lf 981901277469032532) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1044953874766020744) (lf 9150539935839179931724) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841)) (node (lf 3359091) (lf 1044926379994775590) (lf 3359091) (lf 3359091))) (node (node (lf 1008911880453079184) (lf 139650863038590) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 62128917192721) (lf 1144050653250650198) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 936849886958714892) (lf 132507192074449) (lf 132507192074449)) (node (lf 123156846141536) (lf 8781695132953935151192) (lf 123156846141536) (lf 123156846141536)))) (node (node (node (lf 106507) (lf 1080980466318344199) (lf 106507) (lf 106507)) (node (lf 7583703057) (lf 123151745466422) (lf 7583703057) (lf 7583703057)) (node (lf 1558295504352788506) (lf 1103486372645683226) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 8560027923010472411158) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 119858311430234) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 126456320278628) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 7453115184498247565320) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178833) (lf 1071944679626768416) (lf 3178833) (lf 3178833))) (node (node (lf 8043618172539877081226) (lf 1035947771532460122) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 44535388921869) (lf 8855473095452583051340) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960203) (lf 1071957875511640072) (lf 16040960203) (lf 16040960203)) (node (lf 3383707) (lf 8560262118987189125158) (lf 3383707) (lf 3383707))) (node (node (lf 6778298403) (lf 1117009267364134996) (lf 6778298403) (lf 6778298403)) (node (lf 132505178579089) (lf 1035951066443448416) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 720657307461222420) (lf 2023651) (lf 2023651)) (lf 116553870131211)))) (node (node (node (node (lf 1204357) (lf 12483354710) (lf 1204357) (lf 1204357)) (node (lf 7046750245) (lf 136350985551972) (lf 7046750245) (lf 7046750245)) (node (lf 1531272257522516036) (lf 1103458883646619656) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114800375) (lf 7969741118750436147220) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552835717) (lf 136348502523990) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911211163) (lf 1144040757645852726) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 1103475378334548006) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 936849887629803542) (lf 3277083) (lf 3277083))) (node (node (lf 954848892909928580) (lf 112162669559884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13893165251) (lf 1144030866470584404) (lf 13893165251) (lf 13893165251)) (node (lf 1603338648727339076) (lf 828744803935240200) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277151) (lf 101166076002340) (lf 3277151) (lf 3277151))) (node (node (lf 6375596059) (lf 112161729380406) (lf 6375596059) (lf 6375596059)) (node (lf 8707854109071898083468) (lf 1035944469373681748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291535) (lf 7010429357724455305228) (lf 69826438291535) (lf 69826438291535)) (node (lf 116558702633044) (lf 936856486981271620) (lf 116558702633044) (lf 116558702633044)))) (node (node (node (lf 2483134469) (lf 123158187999243) (lf 2483134469) (lf 2483134469)) (node (lf 11745452195) (lf 112163071557686) (lf 11745452195) (lf 11745452195)) (node (lf 48934106488855) (lf 1103503963624030216) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121530463204868280) (lf 8191246162823429537812) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1302663) (lf 1035951068926492768) (lf 1302663) (lf 1302663)) (node (lf 140200686117051) (lf 981896881435787340) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862875) (lf 134705073340464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473717) (lf 8560262110191096102934) (lf 3473717) (lf 3473717))) (node (node (lf 1543675913) (lf 126456723374182) (lf 1543675913) (lf 1543675913)) (node (lf 14027366537) (lf 131954281152612) (lf 14027366537) (lf 14027366537)) (node (lf 131407277777063) (lf 8560009900915381501960) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408231) (lf 7969885242734605287460) (lf 3408231) (lf 3408231))) (node (node (lf 6509830161) (lf 12483657828) (lf 6509830161) (lf 6509830161)) (node (lf 13893198023) (lf 1035951066443415638) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452463) (lf 6272586616372495335436) (lf 140203773452463) (lf 140203773452463)) (node (lf 11543166987) (lf 1071978769453793374) (lf 11543166987) (lf 11543166987)))) (node (node (node (lf 188423) (lf 112156897542155) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1080976068271767606) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 1103500665894404116) (lf 8120967257) (lf 8120967257)) (node (lf 140204243140798) (lf 7305631311597431685142) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5436088337) (lf 1117019160754192486) (lf 5436088337) (lf 5436088337)) (node (lf 4765294659) (lf 131953878499414) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1103500669920936016) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 8191093047033168429088) (lf 3211591) (lf 3211591))) (node (node (lf 102815008792731) (lf 1080980469271363668) (lf 102815008792731) (lf 102815008792731)) (node (lf 99739700883462732043010058) (lf 112156897624140) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 101164196954120) (lf 66528037642343) (lf 66528037642343)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 1008918478260535372) (lf 2885984291) (lf 2885984291)) (node (lf 12396716473473078771728) (lf 9150593986731289870426) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132506990739664) (lf 6051207677487115059220) (lf 132506990739664) (lf 132506990739664)) (lf 11543863396))) (node (node (node (lf 1155211) (lf 1117009265149542484) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 139646433148982) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 134702523744288) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 131952939335792) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 1117019163908309094) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714698912) (lf 5903624711100845686792) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342673) (lf 1044936279357980704) (lf 3342673) (lf 3342673))) (node (node (lf 121506572230797) (lf 123155772112992) (lf 121506572230797) (lf 121506572230797)) (node (lf 1495239061920104460) (lf 116554944135252) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040681643) (lf 8191246156226359771144) (lf 16040681643) (lf 16040681643)) (node (lf 3506559) (lf 108863999754288) (lf 3506559) (lf 3506559))) (node (node (lf 11074289796) (lf 11543543894) (lf 11074289796) (lf 11074289796)) (node (lf 132506252353681) (lf 8855473106447699329120) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 8560009907512451268628) (lf 1859763) (lf 1859763)) (lf 119855827861558)))) (node (node (node (node (lf 1204359) (lf 126456320278539) (lf 1204359) (lf 1204359)) (node (lf 3288637449) (lf 1144040760733057126) (lf 3288637449) (lf 3288637449)) (node (lf 119311307530437) (lf 1103469878763061256) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 972858889278455828) (lf 2039929) (lf 2039929))) (node (node (lf 7527046280383705464964) (lf 119853479051275) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 104466155389082) (lf 112163072458828) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690034767) (lf 1103489671985922086) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 1071957876451164182) (lf 3227943) (lf 3227943))) (node (node (lf 116558702747780) (lf 123157785837664) (lf 116558702747780) (lf 116558702747780)) (node (lf 14027382981) (lf 126456722931798) (lf 14027382981) (lf 14027382981)) (node (lf 1892455) (lf 7969669054559328321544) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 999889283538354212) (lf 3408225) (lf 3408225))) (node (node (lf 10805829787) (lf 123156845822006) (lf 10805829787) (lf 10805829787)) (node (lf 6376005711) (lf 9150621005030519259220) (lf 6376005711) (lf 6376005711)) (node (lf 17114734831) (lf 7674512144379207122956) (lf 17114734831) (lf 17114734831)) (node (lf 10469687307) (lf 1044943977549987910) (lf 10469687307) (lf 10469687307)))) (node (node (node (lf 9463472261) (lf 126456723202150) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 123158187999286) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1103466580496564236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16376496348) (lf 8560226080294565445652) (lf 16376496348) (lf 16376496348))) (node (node (lf 1695903) (lf 1144037459715145824) (lf 1695903) (lf 1695903)) (node (lf 140200551866527) (lf 1117004870257147980) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612367) (lf 134703463465030) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408183) (lf 6272613645666841002010) (lf 3408183) (lf 3408183))) (node (node (lf 5972877321) (lf 954875281658249292) (lf 5972877321) (lf 5972877321)) (node (lf 15638143185) (lf 1117024661869101168) (lf 15638143185) (lf 15638143185)) (node (lf 135805726941351) (lf 7305649318299359805448) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309935) (lf 8560226089090658467876) (lf 3309935) (lf 3309935))) (node (node (lf 123708011454623) (lf 116561118855252) (lf 123708011454623) (lf 123708011454623)) (node (lf 16040714439) (lf 126450683117654) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913457) (lf 747674507178983436) (lf 62129856913457) (lf 62129856913457)) (node (lf 12886310919) (lf 8560262136579375169606) (lf 12886310919) (lf 12886310919)))) (node (node (node (lf 1237127) (lf 116557561380948) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 981901273039798326) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 134700241125398) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 6125057705276382412822) (lf 3260675) (lf 3260675))) (node (node (lf 14026940557) (lf 1144050653854679160) (lf 14026940557) (lf 14026940557)) (node (lf 13356277955) (lf 1035947773545726042) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 1103512765085892696) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 7674593220167616217120) (lf 3342663) (lf 3342663))) (node (node (lf 120409073885339) (lf 123155772080214) (lf 120409073885339) (lf 120409073885339)) (node (lf 120410282221763) (lf 8265123241897275113548) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584161893) (lf 1044909887320358920) (lf 7584161893) (lf 7584161893)) (node (lf 3449251) (lf 1044936279760633894) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 1117004869317623884) (lf 12013838499) (lf 12013838499)) (node (lf 15101206735) (lf 1117012562409193562) (lf 15101206735) (lf 15101206735)) (node (lf 811091) (lf 7305586274501646270484) (lf 811091) (lf 811091)) (lf 136350985551883))) (node (node (node (lf 1155085) (lf 123154362794070) (lf 1155085) (lf 1155085)) (node (lf 169328146415636) (lf 1117012562409111606) (lf 169328146415636) (lf 169328146415636)) (node (lf 999920078253867162) (lf 1103473179177041956) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 8560036930209727168534) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 12886179894) (lf 12013756563) (lf 12013756563)) (node (lf 11953940561512599404548) (lf 112163071639628) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 828743704423596040) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 8560262115688654241824) (lf 3473749) (lf 3473749))) (node (node (lf 720662262378037388) (lf 1144037461124431968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 130305886871749) (lf 1144030862041071700) (lf 130305886871749) (lf 130305886871749)) (node (lf 129757540335786) (lf 8560226073697495678984) (lf 129757540335786) (lf 129757540335786)) (node (lf 11544002571) (lf 122058139484208) (lf 11544002571) (lf 11544002571))) (node (node (lf 6912532515) (lf 139649520484438) (lf 6912532515) (lf 6912532515)) (node (lf 6107603027) (lf 9372026976508780085344) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 7305649324896429572116) (lf 2007253) (lf 2007253)) (lf 9060515894))))) (node (node (node (node (node (lf 286731) (lf 131950455947318) (lf 286731) (lf 286731)) (node (lf 95668720124038) (lf 1144034163663290458) (lf 95668720124038) (lf 95668720124038)) (node (lf 14295916691) (lf 1117024657037197412) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 8560027921910960783380) (lf 8121147447) (lf 8121147447))) (node (node (lf 95117487743109) (lf 9328951382) (lf 95117487743109) (lf 95117487743109)) (node (lf 1573049) (lf 1144037459110920246) (lf 1573049) (lf 1573049)) (node (lf 14832853205) (lf 1103489671851704356) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 882787994900496406) (lf 3277079) (lf 3277079))) (node (node (lf 5704425491) (lf 123155772080182) (lf 5704425491) (lf 5704425491)) (node (lf 13758931077) (lf 116561118150740) (lf 13758931077) (lf 13758931077)) (node (lf 1892579) (lf 8781316786604770230280) (lf 1892579) (lf 1892579)) (node (lf 3424599) (lf 7305658340891777351716) (lf 3424599) (lf 3424599))) (node (node (lf 1302559) (lf 1080990364876013670) (lf 1302559) (lf 1302559)) (node (lf 130306155323533) (lf 9150566961834990714964) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 5534689831825006821388) (lf 16175177933) (lf 16175177933)) (node (lf 12483526663) (lf 972891874627551280) (lf 12483526663) (lf 12483526663)))) (node (node (node (lf 1597579) (lf 116561118552148) (lf 1597579) (lf 1597579)) (node (lf 1333122666856742920) (lf 119859250413622) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 9003002018649834406084) (lf 134702523547656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456473) (lf 999900282278887444) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187975) (lf 1117012562409111563) (lf 1187975) (lf 1187975)) (node (lf 69823216672799) (lf 12886425700) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701903) (lf 1103509463195516966) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 8191237156723686408214) (lf 3162411) (lf 3162411))) (node (node (lf 84023517546408279781031942) (lf 139650460254334) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15638077639) (lf 1035947773948379226) (lf 15638077639) (lf 15638077639)) (node (lf 61029808136231) (lf 6051252706886319079432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 936849888569327652) (lf 3375461) (lf 3375461))) (node (node (lf 12819095707) (lf 139649520484406) (lf 12819095707) (lf 12819095707)) (node (lf 6375989319) (lf 1008926169741606998) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 6051207673089068548108) (lf 140203907735727) (lf 140203907735727)) (node (lf 10470121572) (lf 999913478834339920) (lf 10470121572) (lf 10470121572)))) (node (node (node (lf 11074117765) (lf 136352327729163) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 139650862661686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973401685) (lf 1103500665357533196) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884563509310) (lf 7010456384819777716246) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214731789) (lf 131950724382820) (lf 2214731789) (lf 2214731789)) (node (lf 1144019321196232862) (lf 1035944475010842708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9371954918371161129118) (lf 134706147819630) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309887) (lf 936849887898239002) (lf 3309887) (lf 3309887))) (node (node (lf 1261025489326342152) (lf 1117004868243882060) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 972891882010476680) (lf 954875277900152908) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9076843046387410583718) (lf 747672308155727880) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457393) (lf 101166210220070) (lf 3457393) (lf 3457393))) (node (node (lf 864779649745649808) (lf 126456723505254) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 62128917192783) (lf 1144040757645852758) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792259289136) (lf 1044912086343614476) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 116559775957003) (lf 8781623070961850581072) (lf 116559775957003) (lf 116559775957003)))) (node (node (node (lf 9731907717) (lf 116554944118795) (lf 9731907717) (lf 9731907717)) (node (lf 16040452263) (lf 1117009263874179126) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275530) (lf 1103503964563554326) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 7674584207470803320854) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 112161730035788) (lf 1204243) (lf 1204243)) (node (lf 14161600707) (lf 1080987068354396256) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 630578717843881992) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391821) (lf 936836688792387616) (lf 3391821) (lf 3391821))) (node (node (lf 8043492070650799079562) (lf 139648446742614) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8043708269824413548682) (lf 8855446073854818779212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016103) (lf 972878683709308936) (lf 16712016103) (lf 16712016103)) (node (lf 3219847) (lf 7969930279830390702118) (lf 3219847) (lf 3219847))) (node (node (lf 15235113123) (lf 116559776088148) (lf 15235113123) (lf 15235113123)) (node (lf 14027432081) (lf 9150666044325327929434) (lf 14027432081) (lf 14027432081)) (node (lf 2007267) (lf 6125012668180596998164) (lf 2007267) (lf 2007267)) (lf 12885344267)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886425735) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1144037462198173792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 9372026979807314968678) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7305658332095684329492) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552868493) (lf 131948912230407) (lf 112711552868493) (lf 112711552868493)) (node (lf 16644571321) (lf 139646433263670) (lf 16644571321) (lf 16644571321)) (node (lf 15101305037) (lf 1103503965503078436) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 999881586956959766) (lf 3522841) (lf 3522841))) (node (node (lf 117108525670547) (lf 136349911810102) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027664488512300269574) (lf 1035944475413495892) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731139264581) (lf 6124994647185017716744) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391835) (lf 8560036937906308562980) (lf 3391835) (lf 3391835))) (node (node (lf 6375612447) (lf 1144050655263965304) (lf 6375612447) (lf 6375612447)) (node (lf 8707800064226900869260) (lf 8855446078252865290324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574823) (lf 6124985642184786214924) (lf 69826572574823) (lf 69826572574823)) (node (lf 112160656121932) (lf 936853188446388286) (lf 112160656121932) (lf 112160656121932)))) (node (node (node (lf 7158066364012550996100) (lf 12885606411) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 131953878499382) (lf 11745468587) (lf 11745468587)) (node (lf 9003002018649834291348) (lf 1103492968507588616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521933528) (lf 7674728321559367811092) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302667) (lf 123152013983755) (lf 1302667) (lf 1302667)) (node (lf 11732696719070564040734) (lf 139650863153278) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658228184424664121374) (lf 134703462531120) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 7969930271034297679894) (lf 3309873) (lf 3309873))) (node (node (lf 10604437638) (lf 119859653607514) (lf 10604437638) (lf 10604437638)) (node (lf 15637995657) (lf 123158188032096) (lf 15637995657) (lf 15637995657)) (node (lf 128108608643239) (lf 7305631303900850290696) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506533) (lf 1071957877390688292) (lf 3506533) (lf 3506533))) (node (node (lf 14966841503) (lf 12483657814) (lf 14966841503) (lf 14966841503)) (node (lf 14027448519) (lf 1117012562409111638) (lf 14027448519) (lf 14027448519)) (node (lf 17114718415) (lf 7305586270103599759372) (lf 17114718415) (lf 17114718415)) (node (lf 139648446816382) (lf 1044953873154637912) (lf 139648446816382) (lf 139648446816382)))) (node (node (node (lf 13221798021) (lf 954875276826345483) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 1008918473160097846) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 134700106907668) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773386943) (lf 6125039690877872898070) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288473609) (lf 1080990363466727526) (lf 3288473609) (lf 3288473609)) (node (lf 106115624272032) (lf 123157785346134) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332690018385) (lf 1103512763743715396) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 738678303040503840) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 1008922875233304660) (lf 1269787) (lf 1269787)) (node (lf 1044953874766004360) (lf 9371900864724097204300) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 62129454243941) (lf 7969741112153366380552) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391859) (lf 855785095410728998) (lf 3391859) (lf 3391859))) (node (node (lf 1008911880453062800) (lf 954875282731991116) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12396716473473078771788) (lf 1008926170010091610) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1085498367919587536) (lf 1044936278015803404) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 123156845821963) (lf 8781695136252470034526) (lf 123156845821963) (lf 123156845821963)))) (node (node (node (lf 221195) (lf 1080980468130512980) (lf 221195) (lf 221195)) (node (lf 1369155862660497424) (lf 6711590966) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12765570287405265141786) (lf 1103492969715548186) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 747680004737122326) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 123156846313568) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 131953878499428) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 7674476113383164837896) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211601) (lf 936849888300892192) (lf 3211601) (lf 3211601))) (node (node (lf 88521223397525) (lf 1080983767806247002) (lf 88521223397525) (lf 88521223397525)) (node (lf 42336231399437) (lf 9372062994310682837068) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960171) (lf 7453367386077380771848) (lf 16040960171) (lf 16040960171)) (node (lf 3408255) (lf 8781623047872106397734) (lf 3408255) (lf 3408255))) (node (node (lf 827429) (lf 1144030865128407124) (lf 827429) (lf 827429)) (node (lf 16175079633) (lf 1080987063388242016) (lf 16175079633) (lf 16175079633)) (node (lf 2023635) (lf 828750302298767380) (lf 2023635) (lf 2023635)) (lf 116557561364534)))) (node (node (node (node (lf 1335429) (lf 123157785665632) (lf 1335429) (lf 1335429)) (node (lf 3288653833) (lf 139649520484452) (lf 3288653833) (lf 3288653833)) (node (lf 1531272257522515988) (lf 1103463281693196296) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 8191102047635353419796) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552966797) (lf 136348770959446) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816351084699) (lf 1117024657037197366) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 134701314867238) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 972878684648833046) (lf 3293467) (lf 3293467))) (node (node (lf 116558702747794) (lf 116560716070996) (lf 116558702747794) (lf 116558702747794)) (node (lf 15503777987) (lf 119859653066838) (lf 15503777987) (lf 15503777987)) (node (lf 1603338648727339044) (lf 7010438362724686807048) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3318163) (lf 855774093315014692) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 116559775957046) (lf 4228112407) (lf 4228112407)) (node (lf 1695823) (lf 1080980466318475348) (lf 1695823) (lf 1695823)) (node (lf 13503521126143398363182) (lf 7231790286609372577804) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 116558702215179) (lf 1044942878038360132) (lf 116558702215179) (lf 116558702215179)))) (node (node (node (lf 4630618117) (lf 12886007908) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 116561118134326) (lf 12550791339) (lf 12550791339)) (node (lf 52232641470535) (lf 1103509461182251016) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007277) (lf 8560181044298291658772) (lf 2007277) (lf 2007277))) (node (node (lf 1433735) (lf 1117015861950873696) (lf 1433735) (lf 1433735)) (node (lf 140200686117039) (lf 1008918479200059468) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195679) (lf 134705744511024) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 8781623039076013375510) (lf 3506485) (lf 3506485))) (node (node (lf 5972877333) (lf 131954281513072) (lf 5972877333) (lf 5972877333)) (node (lf 15638143173) (lf 136352327729252) (lf 15638143173) (lf 15638143173)) (node (lf 135805324288167) (lf 6125057697579801018376) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424615) (lf 8191246171619522560036) (lf 3424615) (lf 3424615))) (node (node (lf 1297089471455674384) (lf 136351925502072) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14966972619) (lf 1080987063388209238) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762097385646) (lf 7453178237092054122508) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 12483657863) (lf 1071984267011932264) (lf 12483657863) (lf 12483657863)))) (node (node (node (lf 319495) (lf 1035940071326973963) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 1117004865827602486) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 1103509461987557396) (lf 15101272277) (lf 15101272277)) (node (lf 140203706269886) (lf 7969714098252183502870) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5436219409) (lf 1144040758250029158) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 136351925076054) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 1103509466014089296) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 8560027928508030550048) (lf 3227975) (lf 3227975))) (node (node (lf 120407194837147) (lf 1117009266290393172) (lf 120407194837147) (lf 120407194837147)) (node (lf 12175202411205714526218) (lf 1035940071327055948) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584161895) (lf 891787497708060680) (lf 7584161895) (lf 7584161895)) (node (lf 3375481) (lf 936849888703545382) (lf 3375481) (lf 3375481))) (node (node (lf 2886000675) (lf 112161729577036) (lf 2886000675) (lf 2886000675)) (node (lf 12396716473473078755344) (lf 9371954915616207143002) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974947) (lf 6124994653782087483412) (lf 974947) (lf 974947)) (lf 126455380754443))) (node (node (node (lf 1269899) (lf 1144030862645379156) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 1008926169741606966) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 1103500666699710496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 7674593214670058078230) (lf 3326221) (lf 3326221))) (node (node (lf 10403111059) (lf 136350985846904) (lf 10403111059) (lf 10403111059)) (node (lf 55530505150469) (lf 1117024661466447984) (lf 55530505150469) (lf 55530505150469)) (node (lf 1013431976446263456) (lf 6051198663690790535176) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375445) (lf 8560226086891635212320) (lf 3375445) (lf 3375445))) (node (node (lf 88521223348365) (lf 1035951070067343456) (lf 88521223348365) (lf 88521223348365)) (node (lf 1495237412451287052) (lf 1035944469373567060) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857723248842) (lf 8560181037701221892104) (lf 130857723248842) (lf 130857723248842)) (node (lf 9060139019) (lf 111063023042608) (lf 9060139019) (lf 9060139019))) (node (node (lf 94569074278532) (lf 126455380754518) (lf 94569074278532) (lf 94569074278532)) (node (lf 8855446076609906966672) (lf 9150621011627589025888) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1728691) (lf 6125057704176870785044) (lf 1728691) (lf 1728691)) (lf 119852807667723)))) (node (node (node (node (lf 1335431) (lf 136351925075979) (lf 1335431) (lf 1335431)) (node (lf 7046832165) (lf 1117024660526923888) (lf 7046832165) (lf 7046832165)) (node (lf 121510330785989) (lf 1103472077786349576) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988264484952) (lf 1044916484390125588) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7527046286980976582794) (lf 119856096378970) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816283967642) (lf 116561118969940) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701915) (lf 1103490771497566246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 7969849206241004863510) (lf 3260711) (lf 3260711))) (node (node (lf 1237015) (lf 12483526756) (lf 1237015) (lf 1237015)) (node (lf 14564253893) (lf 131954281152598) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616135) (lf 8191029983444245594120) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440993) (lf 1044925280483147812) (lf 3440993) (lf 3440993))) (node (node (lf 10805829783) (lf 11543543862) (lf 10805829783) (lf 10805829783)) (node (lf 7449747535) (lf 9371981933915436531796) (lf 7449747535) (lf 7449747535)) (node (lf 16175194319) (lf 7969660049559096819724) (lf 16175194319) (lf 16175194319)) (node (lf 119857237147659) (lf 1071965575314260038) (lf 119857237147659) (lf 119857237147659)))) (node (node (node (lf 10000343173) (lf 126456722931723) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 12885721142) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511405016791359471638) (lf 1103472078054785036) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089087) (lf 8191327227616722354196) (lf 2089087) (lf 2089087))) (node (node (lf 1695919) (lf 1144037459110920203) (lf 1695919) (lf 1695919)) (node (lf 864796144299262110) (lf 1144026468021420108) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140202699612319) (lf 134704134553680) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424567) (lf 828753601236353050) (lf 3424567) (lf 3424567))) (node (node (lf 2214764553) (lf 1008918477186793548) (lf 2214764553) (lf 2214764553)) (node (lf 14564335753) (lf 1144050657679884408) (lf 14564335753) (lf 14564335753)) (node (lf 131407143297191) (lf 7674584199774221926408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342703) (lf 8191327236412815376420) (lf 3342703) (lf 3342703))) (node (node (lf 106113677893777) (lf 12886310998) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040845519) (lf 131948912345174) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 828753600296828940) (lf 62129856716849) (lf 62129856716849)) (node (lf 12886310923) (lf 8781623065464292442182) (lf 12886310923) (lf 12886310923)))) (node (node (node (lf 1368199) (lf 981901276059746388) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 1008922871206674486) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007636) (lf 134702523662358) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 738672805482364950) (lf 3318163) (lf 3318163))) (node (node (lf 10805715081) (lf 1144050654123114616) (lf 10805715081) (lf 10805715081)) (node (lf 13624713411) (lf 1080983769819512922) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 1103509466953613406) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195211) (lf 7969741125347505913888) (lf 3195211) (lf 3195211))) (node (node (lf 120407194820755) (lf 10469802070) (lf 120407194820755) (lf 120407194820755)) (node (lf 13758980291) (lf 8855419052257054507084) (lf 13758980291) (lf 13758980291)) (node (lf 8121032805) (lf 882806691161735176) (lf 8121032805) (lf 8121032805)) (node (lf 3473785) (lf 1071957877524906022) (lf 3473785) (lf 3473785))) (node (node (lf 15235063971) (lf 1144026467081896012) (lf 15235063971) (lf 15235063971)) (node (lf 16174948559) (lf 1144034160576069722) (lf 16174948559) (lf 16174948559)) (node (lf 811059) (lf 7969669061156398088212) (lf 811059) (lf 811059)) (lf 136350985707640))) (node (node (node (lf 1206973497100812292) (lf 123151745466379) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638307581975) (lf 1144034160575987766) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 1103475378200330276) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 828755799991205910) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 112160655638582) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 981896881838440524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778806339) (lf 7674512142180183867400) (lf 6778806339) (lf 6778806339)) (node (lf 3490133) (lf 8560289137286418513952) (lf 3490133) (lf 3490133))) (node (node (lf 990879889489084564) (lf 126454307012708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112713566560397) (lf 8265123246295321624660) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857051963562) (lf 8191327221019652587528) (lf 130857051963562) (lf 130857051963562)) (node (lf 11544002699) (lf 127555697705008) (lf 11544002699) (lf 11544002699))) (node (node (lf 3691372583) (lf 1008926174841929818) (lf 3691372583) (lf 3691372583)) (node (lf 6107619411) (lf 9372063005305799114848) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7453223277486374420500) (lf 2023543) (lf 2023543)) (lf 6711328779))))) (node (node (node (node (node (lf 548875) (lf 131950724382774) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 123156845854816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 1144046255204073572) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 747678905225494548) (lf 8523800679) (lf 8523800679))) (node (node (lf 112709673787525) (lf 126452897726550) (lf 112709673787525) (lf 112709673787525)) (node (lf 16644571321) (lf 126450683117622) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 1103490771363348516) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 891795194289455126) (lf 3408153) (lf 3408153))) (node (node (lf 172037) (lf 10469802038) (lf 172037) (lf 172037)) (node (lf 14295801989) (lf 981901279884951636) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 5682272789415183171592) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 7674593222366639472676) (lf 3490135) (lf 3490135))) (node (node (lf 2214846491) (lf 1117019161895043174) (lf 2214846491) (lf 2214846491)) (node (lf 121509793800333) (lf 9371927890719907987540) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 5682263784414951669772) (lf 16175177901) (lf 16175177901)) (node (lf 12483526667) (lf 999917870841004080) (lf 12483526667) (lf 12483526667)))) (node (node (node (lf 1335443) (lf 116561118134283) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 123157785346102) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 1103486371437723656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775456441) (lf 1044936278552674324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302673) (lf 1117012563684425818) (lf 1302673) (lf 1302673)) (node (lf 1432179319744348190) (lf 126456723619942) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 69825498701855) (lf 16443179056) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 8560172038198548529174) (lf 3195179) (lf 3195179))) (node (node (lf 86871553228934) (lf 112163072213068) (lf 86871553228934) (lf 86871553228934)) (node (lf 14027382921) (lf 1080983770222166106) (lf 14027382921) (lf 14027382921)) (node (lf 108203214782563847118798918) (lf 6125039683181291503624) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391845) (lf 972878685588357156) (lf 3391845) (lf 3391845))) (node (node (lf 14966579355) (lf 12886425772) (lf 14966579355) (lf 14966579355)) (node (lf 7449731143) (lf 119853479051350) (lf 7449731143) (lf 7449731143)) (node (lf 17114718439) (lf 6124994649384040972300) (lf 17114718439) (lf 17114718439)) (node (lf 126454307012619) (lf 1044949475108126800) (lf 126454307012619) (lf 126454307012619)))) (node (node (node (lf 13221601413) (lf 139650862735486) (lf 13221601413) (lf 13221601413)) (node (lf 129753983254668) (lf 954875276826345526) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526963769431) (lf 1103509461450686476) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310388959) (lf 7969687076654419230742) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3288473613) (lf 136347495727115) (lf 3288473613) (lf 3288473613)) (node (lf 106115691389089) (lf 1080980471284629588) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144037465621381278) (lf 1103500668712976446) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 972878684917268506) (lf 3350935) (lf 3350935))) (node (node (lf 1261056276323024916) (lf 1144026466008154188) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1044949476048404616) (lf 8486457149184428113996) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266164902) (lf 828753600028393480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 891803990382477350) (lf 3482023) (lf 3482023))) (node (node (lf 1008894837821505680) (lf 131954281644144) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 62128917192781) (lf 1117024657037197398) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 882806691430170636) (lf 132507192107241) (lf 132507192107241)) (node (lf 11543830614) (lf 8560289163674697580624) (lf 11543830614) (lf 11543830614)))) (node (node (node (lf 79174032212100) (lf 1035944471588290644) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040583343) (lf 1144030862041055286) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275482) (lf 1103509462121775126) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 7969732112650693017622) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 116559776546900) (lf 1543675923) (lf 1543675923)) (node (lf 15235342531) (lf 1117015865373425760) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961617) (lf 828739306377019400) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440973) (lf 972865486348222496) (lf 3440973) (lf 3440973))) (node (node (lf 8043618172539944263818) (lf 1008926173768187994) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1679437) (lf 9150593979034708475980) (lf 1679437) (lf 1679437)) (node (lf 16712081641) (lf 999900281473581064) (lf 16712081641) (lf 16712081641)) (node (lf 3416479) (lf 8560226090190170095654) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 1035944474071318612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132506252353741) (lf 9372026973210245202010) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 6051252713483388846100) (lf 2007251) (lf 2007251)) (lf 112159246352438)))) (node (node (node (node (lf 1106053) (lf 12886425611) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 126455380754532) (lf 3288653861) (lf 3288653861)) (node (lf 46734814781461) (lf 9372063008604333998182) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7453232284685629177876) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293049477) (lf 131950455947350) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644571321) (lf 1080990361923141686) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 1103509463061299236) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 1044917583901753366) (lf 3162395) (lf 3162395))) (node (node (lf 117108525670533) (lf 139648446742582) (lf 117108525670533) (lf 117108525670533)) (node (lf 12027736546106338197510) (lf 1080980471687282772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 55531981545509) (lf 6272568599774962565128) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440987) (lf 765702099828031524) (lf 3440987) (lf 3440987))) (node (node (lf 2080595991) (lf 12483657782) (lf 2080595991) (lf 2080595991)) (node (lf 8707854109071898132620) (lf 9150593983432754987092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856897071) (lf 6272559594774731063308) (lf 62129856897071) (lf 62129856897071)) (node (lf 112160655638539) (lf 972881985465417790) (lf 112160655638539) (lf 112160655638539)))) (node (node (node (lf 872488965) (lf 119859653435482) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 136351925076022) (lf 11611234467) (lf 11611234467)) (node (lf 52232775721031) (lf 1103496267042521096) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521933496) (lf 7969876226739257507860) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1433739) (lf 1035951068658057312) (lf 1433739) (lf 1433739)) (node (lf 106115691405487) (lf 954875283671515212) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658228184424395685918) (lf 134704133701680) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375413) (lf 8560226081394077073430) (lf 3375413) (lf 3375413))) (node (node (lf 86871553228934) (lf 123158188490848) (lf 86871553228934) (lf 86871553228934)) (node (lf 14564335813) (lf 1035951072483262560) (lf 14564335813) (lf 14564335813)) (node (lf 135805726957799) (lf 7969714090555602108424) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539301) (lf 7674728330355460833316) (lf 3539301) (lf 3539301))) (node (node (lf 1318945) (lf 119859251085402) (lf 1318945) (lf 1318945)) (node (lf 14966989007) (lf 1144034160575987798) (lf 14966989007) (lf 14966989007)) (node (lf 17114718383) (lf 7453160222693544607756) (lf 17114718383) (lf 17114718383)) (node (lf 139648446742539) (lf 1071975470918910040) (lf 139648446742539) (lf 139648446742539)))) (node (node (node (lf 1105927) (lf 954875280517398604) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 112156897542198) (lf 4228259887) (lf 4228259887)) (node (lf 6510288981) (lf 134702523645972) (lf 6510288981) (lf 6510288981)) (node (lf 140204243271902) (lf 720658406972850198) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5435957257) (lf 1080990361923141643) (lf 5435957257) (lf 5435957257)) (node (lf 12953567392) (lf 12483067990) (lf 12953567392) (lf 12953567392)) (node (lf 53332690018337) (lf 1103500669249847366) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227973) (lf 7305649331493499338784) (lf 3227973) (lf 3227973))) (node (node (lf 1270031589404983306) (lf 116558702346324) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1663051) (lf 981896874993303628) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 8191102041038283653128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424627) (lf 882806693175001126) (lf 3424627) (lf 3424627))) (node (node (lf 1335331) (lf 112161729462348) (lf 1335331) (lf 1335331)) (node (lf 12396644407632502292496) (lf 8486511200076538052698) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507124990184) (lf 8191264172823892541452) (lf 132507124990184) (lf 132507124990184)) (lf 11543830628))) (node (node (node (lf 352267) (lf 1117009264881107028) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 131948912230454) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 1103473178908606496) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 11544002660) (lf 10403094675) (lf 10403094675)) (node (lf 55530505150531) (lf 136351925076068) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013431976714764496) (lf 8559919828922833928200) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244369) (lf 972878685319921696) (lf 3244369) (lf 3244369))) (node (node (lf 88521223397517) (lf 1117012564825276506) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535388872717) (lf 981901273039814740) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906463915) (lf 7674728314962298044424) (lf 15906463915) (lf 15906463915)) (node (lf 3441023) (lf 8560289140584953397286) (lf 3441023) (lf 3441023))) (node (node (lf 94569074278532) (lf 119858310889558) (lf 94569074278532) (lf 94569074278532)) (node (lf 15101206673) (lf 1117015860944076896) (lf 15101206673) (lf 15101206673)) (node (lf 2023603) (lf 7969714097152671875092) (lf 2023603) (lf 2023603)) (lf 9060401206)))) (node (node (node (node (lf 1597573) (lf 12483067915) (lf 1597573) (lf 1597573)) (node (lf 7046832167) (lf 1080990365949755494) (lf 7046832167) (lf 7046832167)) (node (lf 1531270608053633044) (lf 1103464381204840456) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783975) (lf 8560036929110215540756) (lf 17114783975) (lf 17114783975))) (node (node (lf 6346382602072256233604) (lf 139647037456470) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 104466155454634) (lf 1144046255204073526) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826911) (lf 134702523793446) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 999900282413105174) (lf 3178785) (lf 3178785))) (node (node (lf 116558232961156) (lf 12483526742) (lf 116558232961156) (lf 116558232961156)) (node (lf 15503843527) (lf 123158187999318) (lf 15503843527) (lf 15503843527)) (node (lf 1603336999258325028) (lf 7231799291609604079624) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342687) (lf 891802890870849572) (lf 3342687) (lf 3342687))) (node (node (lf 6375596055) (lf 11543429174) (lf 6375596055) (lf 6375596055)) (node (lf 5436465227) (lf 1117009263874310228) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332299202606) (lf 7305577262904345001996) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 116558702665812) (lf 972886383511928902) (lf 116558702665812) (lf 116558702665812)))) (node (node (node (lf 2483200005) (lf 12885721099) (lf 2483200005) (lf 2483200005)) (node (lf 12550758563) (lf 12885606454) (lf 12550758563) (lf 12550758563)) (node (lf 52232641372183) (lf 1103512759717183496) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 7674755343157132083220) (lf 2007261) (lf 2007261))) (node (node (lf 1695879) (lf 1117015860944044043) (lf 1695879) (lf 1695879)) (node (lf 140200686117023) (lf 112162669101132) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862863) (lf 134706147213360) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522869) (lf 8560289131788860375062) (lf 3522869) (lf 3522869))) (node (node (lf 2214780937) (lf 136352328024184) (lf 2214780937) (lf 2214780937)) (node (lf 14564237449) (lf 1117019164310962278) (lf 14564237449) (lf 14564237449)) (node (lf 128108608413863) (lf 738665108900970504) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457383) (lf 8560181053094384680996) (lf 3457383) (lf 3457383))) (node (node (lf 106113677910173) (lf 139650460385406) (lf 106113677910173) (lf 106113677910173)) (node (lf 16040714443) (lf 1117015860944044118) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 720652909414711308) (lf 1974385) (lf 1974385)) (node (lf 12483657739) (lf 7969930297422576746566) (lf 12483657739) (lf 12483657739)))) (node (node (node (lf 581639) (lf 116557292945492) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1144026463994478646) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 1103512760522489876) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 8191075027137100775446) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 1144040757645852683) (lf 9731940489) (lf 9731940489)) (node (lf 5033746499) (lf 139650460008534) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 1103503968992739416) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 747685502295261216) (lf 3260743) (lf 3260743))) (node (node (lf 102814874558611) (lf 1144030864054665300) (lf 102814874558611) (lf 102814874558611)) (node (lf 12175256455500754599946) (lf 1080976068271849548) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032807) (lf 972852292208689160) (lf 8121032807) (lf 8121032807)) (node (lf 3408249) (lf 972878685722574886) (lf 3408249) (lf 3408249))) (node (node (lf 11208532131) (lf 1035940076024807500) (lf 11208532131) (lf 11208532131)) (node (lf 14027448525) (lf 1035947767908565082) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 675621311187435540) (lf 974931) (lf 974931)) (lf 131952938975243))) (node (node (node (lf 1400971) (lf 119855827861590) (lf 1400971) (lf 1400971)) (node (lf 102266595197074) (lf 119853479051318) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610245001371) (lf 1103503965234642976) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7969741119849947774998) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 139649520730238) (lf 12013723795) (lf 12013723795)) (node (lf 55531042021381) (lf 1144046259230720112) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013430876934635680) (lf 6124985639985762959368) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391829) (lf 8781587015776552484896) (lf 3391829) (lf 3391829))) (node (node (lf 121506840682637) (lf 1080987066341130336) (lf 121506840682637) (lf 121506840682637)) (node (lf 130306155323595) (lf 1080980466318360660) (lf 130306155323595) (lf 130306155323595)) (node (lf 130857723248810) (lf 7674755336560062316552) (lf 130857723248810) (lf 130857723248810)) (node (lf 9060401163) (lf 114361557975088) (lf 9060401163) (lf 9060401163))) (node (node (lf 11544076420) (lf 131952938975318) (lf 11544076420) (lf 11544076420)) (node (lf 1728595) (lf 9371981940512506298464) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 738671705970737172) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 123154362794038)))) (node (node (node (node (lf 1597575) (lf 136351925231736) (lf 1597575) (lf 1597575)) (node (lf 7046733833) (lf 1144046258291196016) (lf 7046733833) (lf 7046733833)) (node (lf 117112149942421) (lf 1103473177297993736) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161192) (lf 891813891221798932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 385055) (lf 1035947770123173978) (lf 385055) (lf 385055)) (node (lf 855786745484361882) (lf 12886425686) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001999) (lf 1103496269055787046) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408169) (lf 8191210135125922136086) (lf 3408169) (lf 3408169))) (node (node (lf 5838659603) (lf 126456320720998) (lf 5838659603) (lf 5838659603)) (node (lf 15637995717) (lf 139650862661718) (lf 15637995717) (lf 15637995717)) (node (lf 61029942616103) (lf 8559964864919107715080) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473761) (lf 855785095276511268) (lf 3473761) (lf 3473761))) (node (node (lf 12819112095) (lf 126455380754486) (lf 12819112095) (lf 12819112095)) (node (lf 5302214727) (lf 9150666041026793046100) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 8191020978444014092300) (lf 16175194287) (lf 16175194287)) (node (lf 119857237549146) (lf 936859785516154954) (lf 119857237549146) (lf 119857237549146)))) (node (node (node (lf 11074084997) (lf 131954281341040) (lf 11074084997) (lf 11074084997)) (node (lf 95119165653132) (lf 126456722931766) (lf 95119165653132) (lf 95119165653132)) (node (lf 1777753) (lf 1103473177566429196) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 8560262109091584475156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7600842271574581133446) (lf 126452897726564) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1144019871287689390) (lf 116560715497556) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144037465621479630) (lf 134704671424600) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3506487) (lf 7674611231267590848538) (lf 3506487) (lf 3506487))) (node (node (lf 5972959253) (lf 112160655835212) (lf 5972959253) (lf 5972959253)) (node (lf 15638077577) (lf 954875276960628812) (lf 15638077577) (lf 15638077577)) (node (lf 9076870068535266394310) (lf 7969732104954111623176) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375473) (lf 8560262117887677497380) (lf 3375473) (lf 3375473))) (node (node (lf 123705863938193) (lf 119859653738586) (lf 123705863938193) (lf 123705863938193)) (node (lf 8781650092566125297862) (lf 136347495727190) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 8560036924712169029644) (lf 62129454063665) (lf 62129454063665)) (node (lf 112161729380359) (lf 8560289158177139441734) (lf 112161729380359) (lf 112161729380359)))) (node (node (node (lf 1630343) (lf 981901273039798283) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 116554944118838) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 1103486372377247766) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 828752501456273430) (lf 3350935) (lf 3350935))) (node (node (lf 14026940553) (lf 11544002614) (lf 14026940553) (lf 14026940553)) (node (lf 14161584323) (lf 1117012566838542426) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 1103512766159634536) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293515) (lf 8560036935707285307424) (lf 3293515) (lf 3293515))) (node (node (lf 120409073901723) (lf 126454307012694) (lf 120409073901723) (lf 120409073901723)) (node (lf 14698520779) (lf 9150566957436944203852) (lf 14698520779) (lf 14698520779)) (node (lf 8121098345) (lf 891813890416492552) (lf 8121098345) (lf 8121098345)) (node (lf 3506553) (lf 7969885243834116915238) (lf 3506553) (lf 3506553))) (node (node (lf 11476983971) (lf 116559775973460) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353743) (lf 8855473103149164445786) (lf 132506252353743) (lf 132506252353743)) (node (lf 679987) (lf 8191029990041315360788) (lf 679987) (lf 679987)) (lf 139649520484363))) (node (node (node (lf 9887797105876965343236) (lf 123154631229526) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578662) (lf 123152013983798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 134701180649508) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 7305676347593705472022) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 116558702215222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13758931139) (lf 1008918479602712652) (lf 13758931139) (lf 13758931139)) (node (lf 6778806307) (lf 7969660047360073564168) (lf 6778806307) (lf 6778806307)) (node (lf 3539285) (lf 8781695102167609573408) (lf 3539285) (lf 3539285))) (node (node (lf 990879889489084556) (lf 131951865233508) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 121509793849485) (lf 981901273710936148) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974509) (lf 8560262102494514708488) (lf 1974509) (lf 1974509)) (node (lf 10470088758) (lf 130854232637488) (lf 10470088758) (lf 10470088758))) (node (node (lf 6912598055) (lf 119858310971482) (lf 6912598055) (lf 6912598055)) (node (lf 6107586579) (lf 1080990361923141732) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 7674584206371291693076) (lf 8523817079) (lf 8523817079)) (lf 9328951350))))))
set_option maxRecDepth 524288 in
private def p29780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac0414371878e0dc2033c05b00cd1cd63ad874e8e531d6c39a47058eb61c1235ec75b0d791a263ad86888e471d6c39446e58ece1b92364c76320e9195e3b186568d6f1b2435b46a38d921a8a346c6c90d191c8639187208e0f1c8c38346fd8e461bf239bc7470e6d1ba63a386e88e571d1c395465b8ed6196a398c76b0e611b1e363873c8e2f1b1c38b46f38d8e1bca38ac7150e751c4e39c87128d331ce434c46598eca1962366c7650d9917863a885e08cb71d2c2f0400d8cb6003232cc6590019195e32b800ca1d3061c87450618c2a41821b2c07906c9026e039809a84130174104420780ba081a105c05d041508e603b82389fe301dc7f8462d8bf218b2213c5fb084d04b602d812c813301cc04c409780e6025a04ec073013904ae02d812a8253016c094442d8bf610b2214c5fb085110962fd8424885717ec215462f8bf218ba318c5f90c613f6e03a8fda82cb01d40b2416380ea058a0b4c07502d140f630a903c841b017410650ed84ce423a875c19d0d3b016c34e50e980da03a40a750e78a1200b2872c57f0ba5049e02d8126a1c71624120506980b6067483450738076016c839501189ca404218cc05f063143860d084c8a1bf160c12150dd8b361952362c7150d8927be25089ee8dc31b1c37050db8cd61a3e3b1868ea1b301ac063803300f9435e0148308a1ab07b47f750d380ba049e0ce81268cfb067405f40a18cfa0282868c03b2015433e01d805920e5433601f900aa1970ebc05f50698252004c83450c98b7a0f4233cc0a10dba19e21abc2d706ad431e36986dd8eca1b72368c6d107a5430e0c8806d218543161d784c8a18703ac13e8682a1830f9405f4081805e020285fc051061d19de05086770ec61bac1e846818d020282859c4d1216542f632f8310a0eb19dc050474d8ece1d342f046c38e721b0a3a9c00d014241d432c46ab8e2a1aaa097c05b025d0a9e0c8806d054d1b3e3a986cea177076412146db8d8e1b6a80fc175203d0a9e153814f0d8a1c5434a50b9808a42de11d81d903dd42d633c80a0a003028480083cea16702841e99001a00219da858c61b051542be076908aa15b186c14750ab87fa126423350a989322fc2853c3fb082508a60378228a14b016401e9068a1471bcc36386748ce71aac38a86728d431d1c35050a1814e02cc033509f87f6114482f46658cca1bf284ec5ff0c3d426e3b6870d8ece1c323acc75b0eb119fe33f80a0a1331c1c39187728def1d9c37b509783820b3a84ac60909421912849c1a5058942462a78feea0e3036483847698ed61da482c508f876202fa846c3bd098941fe06b907ea117016c0d481268d4b1d8c3525089835a02fa34dc7530d351a0e02980a10d060492843c0bb058919b63b2866ca10b3f7c39241f78bc207dc39246a78eca1a9a841c1c105a14206050807f0cee1d8c335507f80e600ec04b507d807600f40c0465f8db6028432f86808cf719ec050507b81420c3c33d86d58ea61b5232ec65d0141019e01e8066a0f301e4356c3ab017d1a0e34187530cf5197633f826d84da1974356507180e605d4838507784c6081602e82048d271ce434946918eca1a4283ac7650cf1059e03a8166a0e7035c033469d81da049a342c6850e721a720fbc76b0e9507c60f8801503ed05ae03a80f502d541c60218096a0df029c836c0a905891d1602e826303ae0812331c6630e893f867f0861ca0d7005c01581eea0d303740334fe580ea05aa160c5ff1fc90afe16080b9057d1b062fd830309221092333c6670d81419e0f081e30bed40d624a9034a0cb048c831c2011ced41862fc84590aca18b282fc41520bb1bf431086658cca1d7a334c6690ed1416e0458392a0b317fc32250578eae1ac63b386b08cd319a43aa8620a0ab02f4263503d8bf240f2829c5ff0c41414680c802ca09f1be420a504d8c16191235cc76b0d71412e26a90498dee1d9c38d504787f61052822c1230501410e138820104fd1d3e3a785e08df31d6c37c50418c26194281fc0e105a11a2e332868a8e171dac385503d8ac218b281dc5f90ace18b281cc1c109ed198633086bd050140de37a87018ed61c022e3c5c70c7540d60de808b02fd40ce30884492063048c21d502f8bca3fca816c2f9001a1b2c3b18656a0571604243835f07111cfe32085c10ed21dac39f50298c3a409e26a87590eb61c72812c3f90825408e0ed81d90539408615982989fff0b8c7ff501f81da044280ec111004e07ca80dc0ab0176071a097c1ab025d40660ed81dd0bed405e30984bea02b017c31686150631404e1de80bea0230ebc8074e339c7a377c2198e32a01f0684260500d81ba06740e3500b81ba402602c8066839b12341c941c9839a029c0e4463388b618ca803c5890c7540162fc8632a00717e430986308da31b44800c7630dd53ffe03c83b306c93ff626e863a898706840e384df0c7512fe26180bb097d3fee0d084e5075e13127fcc60508a618827fbc5891feb179c7f9c4950c753fc60ef82389fdf187c28a8fed8eae1c9e3b387269fd716247f4c48d0c753f9e1ed83ef017d3f9630f8fe38c863f863aa8fdf8ed61da27eec603089618827edc0fd02c93f662f885ed0a8a14fc13282049faf3f5c5c6844317693f5e223844d16ed3f5630286209fa7100c202802c841b077c12e820c9fa312647e7c3fd08c9) (ReplayFast.packedGroup 6 0x11b424a8c6b10a9233e2bf8581119e457c42a446d88da43dc46847d588da23442fc84930fa9461e23688d1091217e43ea518584be0b0a8bbc401084945d62bf863aa2db0ef42da516b81b60fd23eac7d522cb160c31d505f81b6026a41ec6e906e9206e24e84d68ef31214200842688db11b43ab915d11ae42742ae88c088db11b42bf870d00da01c440d88b122da18ec2f385fb0ef245aa40dc46d0afe20f4386915d11ae01b4038918111421f5431d806d00de1e9c40d823102b631a241ec70d0dca457446b806d00e220f2236c70d0dca457446b806d00e211b48b688b1107b45948c3446d919e1c34372883d00e211b4458905f10d245d421582ed06e20c0c42a505f91821564372883d22ba235c2ff844d22be187442a875f0faa1604390888905da417c3d348898dee1c9c28985db082511b646086e5107a01c4035846d10aa22244348c6b85e60dd2444c70d22ea1154213446d9182233c2ac870d0e4e20f48ae88d700da01c42c08c6b10d245d421582ed0a26222427c85db08da22841af857b0aea11e413084b10b6911b6254846c98d71c340368071229a22848bb82ed18d545de444844307f21bdc2095163880210aa82fc09522ed413e0ad818098d70f84815483d8f4e456c63588a122c622c4080806d00e2123c41e81c10c7617ec43488c1229a0fec827870f087e1be427b841707c20bcc42a4c6ba2b6417c8b188b1090618ec3bcc81b09061de4034806d00d620f43d387d5230a056c635847b18760ac415784b1011202fa8c4c2310539417e080915d11ae17fc1fb840110d22224221905ea30b0a84241815b053245fe2f4863aa2f307041665163a2fe21a4226810122f204048b1917f10d211348c2904f114201c403584d5092e46243ab86e506e621548b7c48722dd45ee244917aa313457446b917f10d211348295185a2ba235c1fb841511121bdc2509184a2ff458c8ae88d722fe10048ba88a111121c3424e8447230b1c6c26a517f8f4e458c8ae88d70bfe124c22986210ebe1c8426a881b092e1274450917b82b611ea8b1c45322c621a48ae88d70bfe1de4034806d00e245fc30e87570eaa1c347ef917522f611a432288a105421e9c242810d021e206c0ad847f230a0a628bdd16310d21c348ba915d11ae125c24e88a1090a11ec8bd87a6a2ff457446b917f0a960f048ae88d70bfe18843aa8fdf0c82162c2dc88cf0afe17328c3c8a123031274234517580da01c41fb840122e9458e1e08101089a413c45091810e361bdc20c82ed22c54606080844d209e22848c091870f4d413e0368071229a0fec827870ea30f461c40d5163a2c640ac42a5187891213440d7844d22ba235c2ff815b02fe010c310810122ba235c2ff877900d21d5c3aa86f71fbe105432283f7054211fc14c80f1230b09cc1b1802ca30311348c084d6a3071b343765181a2ba235c8bfc4a1111145f63ab8620a2f7056c40d51798e361c7437b8759082a175c310517783060e4c0d783c109b545d623588a0a2e7169405f5171837e06e405f516f86be11e28b6c06d00e2120c245916b914245344345167846215da8b2c07100d61214243886922ca21528aed16722b6457431d85e910361f548b4c231052d459e036807100d61e9c2498489092a21a44508855229a1c44374916586ea458e17988c0a2c3166c2e8515f80e201ac8ac515d90360acc41e515b8b061f528acc3c706e5455e0d782cea2ab192c14c5153a156453c3875151835e0b328a7c7590c4145361fd846aa127097c1499092a29701cc06c80bea293004c0f74ec9890e11fa74fc0470131392602481f29c8b39140c78e9e9c8b392472281971d9139260ca81910332392274fc19303223a7a8a3c66d0da5370e06780c3019a370a8a2c1a101c2432a8a1c5050ae945062478182a27f00ec04c513d80ea12dc25980bf0036059289dc589072144e62dc851d0b2944de1848335090a109a89ac0ef033605b40b1467384a607543395133819200d487e416782c6059c07e847889cf139c31d50e78a16439a898c491225f17ec31d512d892618ea895d0cf02f50b9e17382e50bed44a61c1817701311cd639a870f08c9449e2d1864ea24b0ee418c512387361b22890c5810af5447e2d6864ea23b004c804511b8afe44662cd85788cfb016c33e5117835a0af288ac5850c75444e0c8814ea2230ac405f5013835a404a887c5b5221b14142bd510b89a60f3a884c2d30619441e2ce80bea20b160c12250ed8352016c87650ff877a43fa809c2672025440e2828544a20315fc2bd50ff8c9a43d287ec36f00fd43ee2488426a1f314c418c50f78bf218ea87ac2670b6943be87782bc85b70b6c18c50f3847a18ea878c03f201143be133864ea1931484861c2d3061d42fe1d68318a103160c120507589f63fba80ec3ed0ba540561f185d28e0f160431d45e18e0e1782339c07d0ce608a2170c1770c750b7e17082df0bed1dae0c986c88ecf00f480447658e4213523b1c117092605fa3adc02902511d4603590808e9f0354864474b819e0f3a1abc07106ad1d1e12b90c28e7b17e480a473b8092407239cc399217d020603580808c6717e4319414f80da053a0a8c06d02a10c3e02b830e80fb01ac03e435580e20d52186c05706190c4602b831084070154101412580a604921a9c07106a501fe035807e8107)) (q (ReplayFast.packedGroup 6 0x4a0e007801d03e6440e10a82111e3139e66ac805d001e00748818d1d1cf23da410881f31e7939e602e805b250639e46ac9103250a4a2630a92878aca18b2942c449115f1fdc10088aea5073564881813b1a3b017c02d80591afa34742198d72a2073564941805f00ba1fbc10088870c2a1594881528380b6017402c8f691a9e04ec73c5281910e08043f74fc1816e02cc02d8fc1250604ec9408e96a50702dc0598fab250318c493fc613098d3f0605b80b300b218c430984c71acd3efe6b281391a2537b63428ded19f6016c02c8f718262344a6f6c05b0d0a016469546858d0a04dc09e8dd88d0b37b40998e50824b080c34281249e0f006c00781169de304dc7784d3180b6016468e8fc11a61356678380b701661164263927f1ee23efc02c8d81042e35627e0c1311a013efe7b8805b1f7e3f027e6cd671d2e04cc7124fc184323ada7dfcf710266006c0078117043239027b8c05d00b6016400d800f1a9e39e409981171c293d867df8f6f1ec214747b84fbf9f9a3efc28f8fc09f9b14842928fcca4ff18ac19d8fa49f673e642928fb2a4fb017c7cc527b8c821d963b28772a4ef083c6ad526b8912056c0be5261a4c240ca783d26b0c56116478352759a4e085c69452738432088476b4f079e0e184c2fc80b70166029400d800f022e0a1493a92730566194c16784c1038e02dc052800f0912056c31d919d030149d693b81af24ea49e615982cea4ef006c007811700b6016443d88610fee04240918dd719e208846f0527590221f8481b8812a4e73c1c142801b001e045c93886130bf202dc05980a500b2003c00e8de9058e071c82086530982122431d85c907ea16240f987cf1bee38141108cf48f9f07b43e7527182122042937c4890c7537a602e80591be637a410c8cf2a4db387467c82191c0d3c1e931805d00b249b49378d3d9e0e086469e526f80ba0164109821f1a9549b602e80591af63d9c1088f3aa4d7184c02e80590c5e0cec7aa8d63042a3dda934c21504223c4a933c2111af5499610a8f72a4c7003c00e81f2a4c31c0438c503787f2497c81b9032a4bf042446b524b88e20d9287ec0fb01e205f286dc0c90326118487e90db249549762448182a4b725742238972a4b3045c08892578926109292ac017003e00940158fd30851494e282857ca4a33ba410a8edea49f02ec05581caa49b0b741b2524b81d20542924d06704091b7e1aa85950e2a1b7a923c46102a1491602981970cfd490e163829685d70bac2fb524188ee3ffa8fed1fd0b2948fe0bf914101de3f9291ed17120ad48ee2d38650a47304244a7523782121e4a91acdfb1c0210cc6e9523380ba081c01180bea4631d5c3938512a17f185c327434d869242fc1a6522f8bba09ea82bc48f09e517662ac85d90e5614542ea85dd0c3e415c13d45d98d661d7413d85d90c3d48b60cf91a0a45707b413d86b30d6a1cac37e85150bb61052207c5db081e145a914c639244f05fc0be8043013548961af8390a447127423252218b12025412150d78026435a886c07900ee443290fc7230e854876358827aa4371bd4380843aa43302c4057807900ee17ac30a8613241536c603c8075091211f26d5d2191b620da46d5521986d60db475152178c2a18ba90ac1231d2d484e0118204a40f01e40398581240d44662bf9118a4231bf4209520f80e600840088075022e0602906c495071d482e2bd857d0afe16d2904c58b0c8547e624191f8a40f0f841c752058b161942901c72b0d654776039807723b9480631c8242a3eb01cc03a91f4a3ff165c8fec7150cfd47ee24181c6a3f301e403a84b308f947de2af861ea3eb123c0e0817ea3e71ee48f2c011004607cc8f251f18ab614528f7c44f208d47b60848796a08b184482251eb87f2111420a51e98d6e1bfa3b1c0730042004403a876302f5479e200847ea3cb01cc03b823ea3c718e40bf452b8a5617da8f0c073002201dc01191df83e609128eec5870485476e008802303e51d863b0861ea23301e403b9118a3b318148ec46618cc21dba8ecc2810c421d863338760a3af127423351d580de092c33f51d383ae081a8e8c4c7014e0fd28e7c4e3098d074602a81d10cad47362928310a39708847ad51c9899a12ba8e3c1a50526058a8e2c6070c85470e0cf80bea38312341bd863aa37f068405f51bd9b9a00c471347698ed21d528ddc5191fdb3fb430f51b9a34202fc03a829ca36f0dac1b48d94a36b170c331875ca367367409d8d84a363426c23351af8afa16041b251ad850a18c28d5c3bb0c9d46a607080d91b35469e2308352a34b012408b51a38a7a081a8d0c07704be02fa8cfc5810aed46761c2809b0b0e0fd28cdc38520bd466602681f2a32f16240468242a32b092c0e9c1d30451464e1d3851d061d46460d1918f81ea04a28c6c1a50526097c15e518b82ee43ca8c3c495012a060a8aec8d709421bd47ef8640a2a30a848a8515b90d2110425088d705421bdc166871b035e135a635c4fb0a29235e1fc84410829234629488cf8e621c92434c3f910d1230639385149163135c450c7210ee521a62209095082a1be43b747a78916109208dc0ef02c5045608d8013022911b623687a690ab0c0c216446da2b611b23eac48f21ed11b63ea88b1091e11b23eac8c1230e2284038806d22ba235c8c087110dd2233c3ea886900d6) (ReplayFast.packedGroup 6 0x22243ab467781aa19da86ac55d21a94be600b81f2a5ef0edc2e852ef8172072a3b4c7690c414bb62f3863aa5d3159c80a52d1809a0e4a3acc759213947162c691c49fc314847f052cd8eae1872962c5730ca94af614582cca56f184c32952b587ca4a46182839298ef4a4426684d318ed4ac66f78e3909a238f2948cc7509a2335a36fc287197d0e8e1d186dea47f123c91f5137809a44da468c54d11a148c61d2923090f7153c43d51df8c6a477a939c607256149469399250a2bb18248ae51d1875e47428e4c39b23910ab612a82aca2730e9c89c513d834e44f23a7c39d0e9d47ee0cd91faa48f160c96252298326491a912c4872449467606d919ca39b0e9c8e651cf8342473a80ac5852029481e12a822886af0e7c1ab477b89121dea8d1c48525d9457e0f08208a2530e5c9684ff1834e4b32463c1a7257900c601892b48fbf125494847d7891a481a3e6c54d18d51f2613291a28f6f03648944081818602023d9c25d1fe1103e207857f0b061f5a3bdc15b08f91c7e1de86e784c202fa234c3c709a9103e3738583118e125c31c806d00e21dec3db915f0dc61ba47ef870b0e3e11a43e4815b081e1f14200847f0ade0a6c3d982a1056641343ef440f8e464ba41b3840f24521f341e3844f09a948a631c81c109ee05fc06d9228a2bf1c8c2c192e900e201ac1ba915f05e61f128afc07100d64ba41b983c106ea0bb48af87cd0b0618e4036806f08aa13dc21687a7034241c420092b71b6a15bc6d946e78dce231e2c187bc8dcf4ba446387cd22be1b9c37187590e161dec97b858325fa4be415992ef0ca54bf631c815b08f611f497dc5f50ade0a7297cc06d00e21f7c8c087c8a5ef160c3db52f38bde0a5a463c639118e13c40e0877b8b061dea463c45525e6103c46352f5a5ce19947ee48c7887e116c46388830c06417497347238b061f42207c43f25d201c403582f306ea1b9c39186f90832104c13c840ea5e7160c3e247cd8b061f32978c45509ed4bbe2fe86170c2611b43ed85530c3d415e0e09056a5db056c96952eb83ae0812974c5830b021f02973c10923d547c60f691f0a5cb17b431652e3844a31ac393869ea5c3009c00981f2a5bf075c10452dd8be615128d7d1af0aed13660d784d8a5b70ef40d6864d09894b662458426a5af134c1e9513f81ae44fa96ac8e511de0bcc47352d3880211ea7f0c5ff1fc21902968c2d506d20d4a967c29d05894ade0b68fda917f22fc10a92b6a59b0ed423b84c4a59707b447751fb82e247ec0b252c9891e4aa2963c1a905854b161188240a5871634321876f0d7a1ca413f85dd0a51234627d8c6b0b1a23428c1c36f006a03241cc82d32306442436986d50d9a1bbc17c844f079d460e1b780350192111422482f923060f3a960c4450892112c5c7523180da015c21781930cbe442243dc60109f648c430f486190f62184223885690f71134221887aa57f12540c146698cd2190295ec47702c94aee13e87eea573121c1c752b784223c5a95ac0c500fd436e01c90daa5671d7431152b18b1a149a957c6030c414ab63328412a5571da484e52a98b0e18ea953c6130c5949de00d800f0bf6045a6bbcd7706da33b26a8c2111e491a8635986a10449151e93b8d508a87151c2f58542a54b0e1c31d52a38bfe1902950c35f0ae94a462c4809507254a1616381caa22b0b5c1a94ded890a18ea6acc13109ad23363af81af115f1c8426b47fb88b2045a3fbc6130c5d1dd624a9114878b13ec28942f780b601646f642f18fee11649429291254235643fb862b0ace159419a9281251e233445783cb078a1fec9518775100207fc0fd805b00b2013c6898d5d0242047c17b82f10ea54a8e02d80590246344a950d28525221fdc2a5843f0ace1594940928f115e23341fc87fb042a084481b88010c1a31ac39287270e021d0421c85250b854a463fb92850c564a4402e805b0036003c7378133022e3822948c05d00b2351a942c7f700ba016c00d800f08b2045c94892a1254608849428e7aa547017402d8e6d00ba04cc70352a180ba0164007801d1aa2351410e81f31a694a463fb845925224a8410b821300b2003c00e81f31a6d4a8602d8059250a347a948c05b0432085474792858036003c08b928500ba016470b81331aa14a1600d800f022e016400e81f3250a49dc6a152858266084470247f7a50a1fdc02e800f003a07cc88192909e33085478c528d82121062942c7f700ba01646a6800f003a4a327e0ce4d1a1a04e46934e4d80ba016c09d81431c991fde6ac83c100be01643fb834b0c4e3f023fbc62d250a1fda466c80504022332455c27111554a7e2198e5a9e0b07b441a48bf9e0a086c7a347fb8ff6080445f529d841e08446ab529b9cce34fc09b8ed0a53304d46855297842a05046fb52959a2204d467c529380ba016c02c8d4d1cf339dc09b8edc9ab3356402e8059001e007473c87f71a9a07cc948cf0904363d22941c05d00b601649418d0d02823752941c05d00b204ec09a8cf6915713ec635860f03ed1fde941800f003a07cc02e805b08921fdc455812303da396a941c00f003a07cc02e805b00b222040f68d350276396a73ccd591cf249fc3169283250b15949429280a51f219c10087e8a4ff02dc059927ea507356402c800f003a4a0c946cd57041e07cc69f52839ab24a0a945c2151d15))) (q (q (ReplayFast.packedGroup 6 0x3c7aa2ac07500ee0a7272ac0791ca9514e0d68298a8a30ebc263541d82b25072a27c4c708f94876138921ca89b06947f25149804e452272ac2dd005937be72a8def19fe04dc6ee544b84022e2a72acd2f1a3604f472a4d2f826204cc697544985160b42174c2e906c9510e6b28f79042a3d5a9f9c0a727e54fb69cc847e9f1f3e3c7d5863f1f5d4d5e9f69357170950ce0aa847aa71704340ab938aa4d32b9c2508ad49a7350cc69c92691e053e3607c85f6940b3e347d249fb941a281424c89faa867510ca1954479a3e10dc6ba4fe38bfe3f8a334c5ff0cd151162eb8412975b12845d65435a60a50d27d4cf571e4e08446b24f8d9f5218fc7c654438436083c6a35441850a401245dc8bb1152126444b543f90ea110444b4fb99f7214847b4543d9ad23df410a8f5aa8773bcc6b481371d3150e62498fd3005a04342135437892e1d62906c095241950d65b884a916f950ce7a292691aa50b7e13b82dea863012c08b542f96521274598542d8d7a1dba078c0f101e617daa15c58321ed4fde2ff93f6a8530684263541ba8363d1410c8d52a277125489d5427891211e2a12c271144d508e40a84a110255086044817ea83f45c405f8089247d5076204847aa837085c1108d46a83306b4161521da43a190a3acc7592545505e2c18ff2a2230abc888541582a60a6aa09c5832823123c31d540f8112090aa06c00f003e016402f83090689502e5cf8445178d5026228844b13bd501e4f5844513f150161a593292011500e2ff8603179150060ad847ea7ff02a405382c2a06312a481853fd87f60fe45d553fb87f60fe458a503187fa40c29fcc2850c5d426630490990c814fde304860b14e14fd636e86eca50f1854943534d87fa4d32943c45b250d46c630484a907fa46c432053f3815613229f8c45b0c594fbe15d815305314fb61fd83fd16f14dce15c9373052d0fa61f483d9017d4fae24984269ab335647ee53e982b60a6282cc4a920b1426684c843aa0b31d5c3aa870d1fbe41642334d598eae1d543af86f70e021c846ac51538c0640840a691528ed317fc3b452b3a56614529f3c3f90e99453e84a914f0edd4efe22393bea7cb0d3c23253418b0a4d0284dc49d23ae426c82653e3a1460f3a2d0c5a10b9d4ace39592b28e9b18143a652ad85e64ab29a6c61126994f8630a85610c5d4d36091934ca7bf4dac05f534da69a119a9eec21102914f4695b93d109814f6e14287f6a797113c9e5522b8ab648aa458c8b10c894f66220932ca7af04cc74553d5893a12845d549ef893a27ba9e9c2010a514f4682083bd256d4d369a6843aa79f0ed426050c187ae43028f3c02b0815052e091814aa157124c0ad91e68e0b0ff424c870521554f361738318a7970bcc85393c9a622146241ec83d0e214f1e0be817f278b010c08b53c384ca492290dc3f924354f0605584c69fc73f8c31053bf8c06454a1b9c4d106e54ef62c58497267d4eee2608654a77303e40955261a4c213529dbc6170ca14ed605d83f4a7674d347e84d59a3d6356421d53b18e1e1be485353af89424c1a3a4c7210e914eb624b82a1256d4eae9cd93a9808e06029d3c3fd093240ca8c2c29d230a0a6290ed21d0ed94e9615091c4a747125c26a53a18b16193a8f7c10923dd195e32b86cb05f5053e138828081d303a40a7538588ca4e14235539f8dd21bea9cec49726d9053e0a786930019409e8138620a73705f40c080d90135475e1fd91d6a587182c9615399876a131a9cbc07500324e1a7e4cfc31df613447e45395a6fa0a5a9c9c4a1206d4e462ff86050c022a4a9c7c3b5076e4cfa9c2c14d27094e3602c805f014a02dc1fa8346a7174dd414c9389833e05f29c3c299053601dc9be5385892e4cc29c1c07500ee0a6a9c0c0a3015a072c3b1537f815613029bec27304ea00b29bdc62126f318143018a36a6634cc49b6537785660b329bac17d030203640e5537384c219429b8c4c1077a19429b7c0bd09814db61598652a6d706f4167441b8bda106c31651b5a36a42729b4c14d08d51c16387870520654d36382870ea58b4b149a65367820217629b2c56706854d8e2c585cea63f127498f5361895212745db535f9eaa08546b1535d89522ec2984c5f3052d41669849058a6b7161c2e8535983da3202908d2110e594d5e1fc8baca0b7125482d517d821210523a6c2710e9a45f29aac2f311114d4e2b39004a6a3036404b534f8bc6179429f5317891a4c5a9a6c2b325e5106620c872ca6971284320534982be0aec23d93478bda194a848c4fb0c0242429a2c2710c1e196a9a1c3e709e54d061f185630b994cfe309864ea67b0f042c585d085d70ba4175533b8bce11ea99cc3f708294cde0228098a66b036c04c44198dfa106297bc3ab25ed4cce0f68c6aa66317bc810532f97de11045df532d85e64092995c5f505314ca61a1804106954c9e244815b25da11ea979d2f30ca54c961fd83f9174d4c8e0498242a64302ec161531f89422e9a8a7c5ff229d4c760778110a637070491f531984e209ea98bc3e709dd427e084909ea62b00a400b8116a6270cd427753118dfa1cb2987c6170a911d663ac876ea61b177c20a52c585664b12985c7570c454c26150814d05314c1e303858d0c81170e3e685c3041e14a2982c49d09422dba981c3fb24454c062548bb2a5ff0a6415092aaa5fb) (ReplayFast.packedGroup 6 0x11ec02d8eb10036003c088816d0eef04dc77c42d9880210d2027c401016e02cc2638771094210d200fc771009e114c00f42a788921dc2027c04f054e0b622b6c5ef0bda056c8aa917a893f128446a805d00b6523c83142d98ee2210c1788613108e128441542a7809e20ac02782a7092e1dc42f68499105e1e248bd880c854f013c16c863d014a02cc0e5861b016e016c02c84c705120a9a16cc04f1056127c0278847009e029405981cb0bfa186c31087550d721d5c35882890bde016c02c801b001e0bdc080811105b2192c2b693e90fc115b6138812304f60a0c1088d12893f013c05280b30396186c05b84c105120b6602d8059054f3a5c7788d66809f1dc400f82d9093e15b4027889711520ff47ee87550e0240cc405404f8fce15b405b80b3093e131c16c8771003e186c2fe804f054e1ddc31087690cd21d7c12d872109ae13540d881b3073a1a0436d86190a360c44145927c854f186c2fe8fdd0ed219a43aa825b0e021e3481882a68f1b016c3c687f2854f3f743aa870107fa4efc21d811f054d20161a785748fcf007c3d8c4530ee115b63b8801f08a602dc059849f098e17b42b687ac8ce7017402d8f6904fa3ac22b6c01f0c36127c30c856d05b21da43d882a10ce51ec600f861b093e02dc05984c705b2016c3f088130f1b0a2c90a4673816e02cc24f84c70bda121423c85ef00be017400d800f052e45ec088842b084e0cd42b985428adb02dc059849f098e0b643b8801f0bda15b4408917b0f2515b62f6856d086b10d4409456d8bfa0fe46ac449f893e192c3b885fd003e15b4310875f0e420b64339474d8f6216242c387e708d2201224fc01f0ee215b416c849f0bfa185c310875f0e421d543a682a10c92135c3f086b904e209fc1408819026e017c02c8d730a4a360a3a6c5fd0f1915b630b8771088e1d34443449f85b2007c2fe85e30bde1dc4059801b26620acc9798655093e0594433856d0926218442e915310ad15b62b6863a90cf0acc226878d8c421d7c3908673a2ae135a24fd33105b21dc400f85fd0bda219c8bd8485090e11c443086210eae1d7c37b872109aa1e4c3cc800f014a0264812878d06de0da46e742d98ee2007c16c8673093d219e2f6877fa58a11e23a6c5fd00be016421f874d0692152c44081ed20e91d36176887b110119ce339879902461dfa339c4970ce61d343f784990fe51d3624b85fd0ce6178c0918877213e204c42b82b325e6124c31d856d0ca919ce2f6917b1026048c3f0449f893e1dc425088210ee2128445d84970bda1d3216cc4970ee217b416c88bb0ce612843d6c8210e9b45ec3d6467385b2127e44b88bb092e17b43cc917b284510d68bd879885b3007c2fe861705b21fbc44382712502155c3b0828285b3185c31e84970ee2007c2fe84470946126424f874d1002227c13892af23b21d5435c828305b20fe421a867310cd0b6612b8701087a196c16c830f0dae1b0c154474d8ee2126400f8447092e17f443786210eaa1ae4380843d116a09c414185230e9922d63f985ed0fc245ec3bf486f8ee2126430b849700be017402d83f9086a39cc4378673251d21be02f805b00ba39cc10087f28ce7178c2f6848508f218ec2bf805f00b6016468c805d1ce602dc052800f06be15bc2c183f51cfe026c7548dad019e00bc339443987f210e2312c13709ad0dee2928fe086ef016c13e8e96803f515c00f8809112622d4437805b0036003c08b845d024604246ee401f8bda1dc405980a5003e006c00782f10c2649fca1f86250c5222ec08b82f7038e1224a1390f706ee0dec18443778afe017c02c834706ee4e3245dc7711176128424e8876a87f184ca44861500ba006c007943f10ae4a0408b844f0212384aa1fc05d00b61284a47943f20c62352a2bc77100be017402d948d05e2184c30a948908b2524c250948f11aa0804a2b8e76a927178c44b88872502127443b84850c7615fc2c18881111e1f3c468548f80be01742508437086223541008f5ea91b017402d88930516523ca468e6ea91f0a2c02d8059001e0074a478d13042252460f98e5ea91f224ca46c1231011522e46d84a1112552263f784a11015521e09981311a6552166a385251abd205602d8059102a3782a2bc42f1ce5205610c8cf08f97161c2e74771803a003c0f987cb248e20523b7c2a10595170e27d876d0ede1dc439387290cc6170aa0ed16704624c228b3c58322cd22d6430886f088222d2468c60711a10ab60c882aca80315fca2b513b812a44ea94bc489280148962c09224a2ef1224a0e438d890a45da1c5c211252d0bf61c68639071500de01b82d30a22104417e5473890651caa41c6130c9e099c95b54818e4e1462a3fc45509e151f62c585c0a11f0384847547b838651da8b9c5a322e551e61659477856e0ad405f547583860b3aa39c4b309e551c624e904ca8df0224123546d9d2a35940998e22a8d701cc03c8390a8d301d403c847ea8cf17b42f780fea72f02b405782c3272d519606b809aa8c704f40988d108a7714ec2fb5141838245029c5d37d2715518620084051fc94e2e249938b0059517e05492eea8bb066c7f24bd3830605fc07791a4975b4d845d68bd2a8b7067c0bd53b1805a055c9c35303a7624c0a5a1c453168551662cf85d09ee3167c2bb46858d0a34ac7b88cfaa8af16642bb4f1f8c7e)) (q (ReplayFast.packedGroup 6 0x37ba6d9d1c1076a11dc9264dad834a0a4c0b34cff835e122c67f92f09b070ed49264cff91b606bc67f848b28fe04dc2708d590286377267fc1af1ae613846ac8cfe9ae7122ca3f4cff99fe33c609c8cf09ab3122c27081ab084e10140944d239c8210dc71a416588be0592683cd071a4604dc7234d07828604e46834d31834e058a68ec1ab02590dee1bd946319f13466037806d1b650b7e015802905bd236e0d7848b11b5275e19984f691b70ccc19b84f691ab00fc0f948cd8b061f5245dc0dd033a072a45ac1df04ba0812454c0ed214204a244fd2eb007e02a480440f98e9a082c07c80b90251225e9ba8893833a05f2447c03d022d0ece1d982e30631221e0298055050522062c382408c830d7c7644591890612cc23d44a58b221294320487781da04aa43ac265041521be0d4812c90cf1bdc97348618c0241d242ec04d03e9208641089db0aba2752410c9cf132621744e6854b1042274c43089dd0c264fe481b939d1351218641089d310ba4e4c4e648218a964fc430a882090bb21744ec855520c2275a42ec459207a20864eb855113a92066223914e902b122487b4813876a0d92408c9eb089e282a406c45308a2278a405d409280d20262c090f68f631dbc3d848018b82487c28947fb8ede0b023f9cfd308491fbe97b859d0ae91f9e1f590888fc30d8c23c47c78b164d6a3d8d1c5210a1f323d6c04d1ca91ea61bc916a86e311041b8939f20491e6602d938701ea00b23c9c5250a3e3e6a3c6c7270dee146413c84168eef16047f946ad833601d407086ac8ed3066c0b1474da0ce082235fc31900560822330c3a52211189606f8059035a432a21ac07704ba02fa11cc39f05ae0c320f2c23903ca15d21bdc13d026e375a17bc59b0b9d0a9e2cd8576814b1214969401f854e20ac3128771054e0dec4498453009e007c05b80b3014a016c02c843528da0bdc22e81c70bf6124c31d881326da0acc2608651080215ac94b462586f60a2a21ac2a70036003c088811724ee124c31d85830f8d0dee153804f003e0bc424b882b26da204a1bbc1371ccd0a9e027801f0ee2017c02d82a706f60ddc1789003092e194c21a87690246017402d80591a364a2c73b443581660294942437b854e013c1bb8123003e0bc424b865305421dc424c861104e20a0435d86bf0dee1a2c92f843f0cc2116442e837b028e1e4c0d7926b10210dee00f82f1092e02cc052923724e24db40e5926a86ef0a9c091837700ba016c02c828b1a26084473743778246016c007801d0516524216cc21104f50a9e153849705e202cc05b84c10ee220242248fdd0eae1d7c37b872124be1fa42fd84850e9a18ea153c04f003e1f8c9b687e0809f007c02782a705b20ddc85882a686ef10fc3b892af0eaa3f7c30d80b70166131c02d837b06ee11740918e97117610043d6437b887e1dc405b80b3098e202c02f805d094219a47cc8f590b160dec40085050a910dde02e84a106ee425216cc2a7009e10fc16c8101112e1dc405b80b3098e414c3ab87550ebe204c37b8fdf0e421f1c21a88bb0cd213542c583c126b6223c9838887093f14148b344358f32204c8d184352672215a16cc04f054e225c05b80b3098e0b643b8843f0c4a233482942d98c3602dc05984c711760b6422e42a7809e0a9c449849f0cc3006c00787fa893f0a9c449804f093e042422c8856893f0a9c449801f00ba127c704862f0aca4a0224fc2a7016e02cc263804f11260bc445d849f0c5602cc05282850cc2071c16384350ce6204a330c2f10ee202dc02c800f1bd2134409b8cfd0f32122487b919d0305127e1538893009e017402d8dd51bb218ac40a42a7854e013c00f877100be017402d849f0c2209c4091866105e2128422c887507f2042492f8dd91bb6375437a862b0cb613e4291854511a9198624f8123016e02cc263877100b6522c1458e96893f127c404462580b634c43128df1026e377a312c133027a395a24fc77129120bc2153c04f0ee2006c0078117054e1164a4542a7816e02cc26382f105160a9a20ac6090cc24252153c05b242a2022027c01f0ee2016c02c804f054e105424f844928d9127e3188892882b016c02c845328d90a9e02780b70166131c3b8805f00b60a9c3bb849f0c4a0a9c3bb90530eae1bdc02780b70166131c3c688bb0ef2215c084841507ee10d23c6c05b00b23ac46be81331c791dde3d886258ee2189422486250ee2013c44982f111761de422788568c4b0a9c02780b70166131c02d80590c4a224c17888bb0ef2215c0848ddd1bde02cc052805d039604241638e292576384a312c77100be016c24fc4a11a3a3ac40998e32854f013c00f88970ee2016c02c84491bde06bc15388db255e1d5c3af86f70e42497c43a87791176135a153c8970ee20bc431694890aca127a027c0b70166131c00d800f009e225c78382a70222189446d82f11176468c4104625912e02dc05984c70ee2016c95788210ebe468c39088bb1a3a18947584769886210bc2678e528ce7056c995404f8036003c08b80b70166131c3b8804f11760bc43bb88930ce61da21bbc3771eb119ce3f784530ce51da622987688eef013c45d80b70166131c68e877100ba11247b482151f0d013e05b80b3098e013c16c8d1d05e21004242847b0ee2016c3c687a9054e05b43bb8eb08f1b34742238401090a) (ReplayFast.packedGroup 6 0x374609d814102863742408c80d10213c5608488e69e231224a194389892a0e22716d1b71c5938de7888e3706da366a788c36f06d23662787cf151e1e093c7884f158496095478a51ed85a6464a3e4c3bb0f9214f40158318a3bf0e6496b516b896e449a08cc1750231455621982269e0301341844119808604621bec0470bf60b741be4e17841a15da6e2c13718e51b7e2fc86de9b7717e41478c4e9a8b089c69bc5f91a6e45ac22181ed17dd34de2fc85fb0882111c8aa4d35a1460f42677c5f9051e3092672c29d034a0a5a671c10912a101f603e8cef19ca085c6714cef843208846dd407d9b8a01f467748c5a83650f243fd25124ea34ca41ccecb043234923ecc21f0426349a3e9c1e9248d07be93681ef1a06085470b47a581f6058a0f7c1ef042e33da2a3c5470fa63c043d285470fa63c0469b47d38a8e087410f82131a891e9610b8d348f2315fc87b477d80f201dc88041f583ea110c226887e83eb216c223886280470f1c26d40198032008c03980750efa05ec0fa477d80460084008879083eb47743be4019803207d42ac80230ec61e923c8c763022107d63c888c4804747943e980230032157441c40238022008c8ee81f523be4e0c16387d89043115496c47d9815e028c00880232012081469c47d380321f642ac87d28f23157400cd1e500321f7204fc0b1015a01e403a944e8033027c058802500320c620f7c2190442381a00cc09f0162006403c8073004a0084008802300ea152c93f92170e7a41848f9938706460c7408b82c705fa05ec3c891e523da07bc410527f8a9618549fc4821904249fa942c5832219494e03c807724a5443e2f785f30a7d23668878578813f027c46c521989ce174a04fd219013e0a1290cc54b243218ba04fd1f3003202b405880a3015e152c04f807700ea4e0c15992cf0be64a149054f018432088410f8f0091b301dc46485510ab6234c6e788d8a50b17bc96e527f80e601d40bd80791bfa38ac28887a4904301cc8db807900e60bf4410527d898e120c23f48219b362084716520b816202bc03c8077241549de2a5862e9e27185c2828f128d431a8413d485588b22152938c02b005209da90fc58721ed34c601484071d9234c423c5215876e43d2909c3590ae9477e8ee87b8a3b3075c3e451c78bd2008c03b801100e651548ef87b8a33b033c0668caea2ab07b45cb507583da281a61ec1ed13c9089e2fc813f044e0a2c6394227a0ea089c2288453028204fc0808635233a433c8668c3d22d645548e0c2472595455686785f9038245541478cc318860cfc1968cbd230632ea8b5c5fb03da2e2261ec0dd187a45aa8cec14121b317e41458c2498430c942774227828204fc09a81010bf217ec86c919d02122e5c0f691c1184206f4113916b185230740f8804d03e600ac0ec9221061145ae80490cd00823212610c63722d6060a113c5fb0bf22e5c0f68c3d184a307416391c702de42e460c82271841471e2fd85f9172e07b460e81f10c6a090c1188ac8987b433c8668c3d191e0cfc1968c892306321a8e0c5f9051e317463988bb1849467608085f90bf646748aa828f082231cc6128b97219a4d6286cc10921b145562fc919d051e45528cec1c1228245ae8678c1aa2ab330c65c83391849218613c8860a2a7070427841f783ee144a1bec37d0611453e1c08e9ea25f0c6c1928ccaa16300948584f718bca18d47b8512d88a62e2a86cc5f90bf62552865c10912a942c631b85fb0c6a004403c838f061141d608485f90bf641d45bc509581b6035c1a5508987e2174a83ac5fb0aba2dca831c6370bce02c482fd469098140c62c190298a0a15da812c60f27a50bde2bf82f69fc321d42e74fdd8a0a169c2bb4fd3835a13027dfc5fb22593df615982ca9e9722249664f1da0ce41da789c5a70a7d3c1e06e81c69df30d7c3bd4ef1877a0ed48a14ea9834e514a74ec6170b4e15022a3ce9d0a8e350a74ece9d042a084478e4e9d9e1a086c7a54e8180a2033412580a09cff075c7244ded8bf637b272bc49d2545394e301849920511fce24987f2807700eca324e47808a417a720c1ed136538a60258424918f160c118829b052e17cc07d88c70af5373e28294009b7f03bc079847a9b67124c2154d158a9a1634303873e9a1f16648a14d0780ee0984847482186da2082113c227029a0a6c56448db91b63cac7be820f1eb5236e46d8cff843a084c7a248db9e26085c78146a5a8ee194a34cc491085919c627780e109e119ae22b862c818b074c062442183da26720e9c5570aba157c5ff40c5818a30142aa8c00818b15442ad8c0a813f484c05f407d842a36fa019c1af0916132c2fd807b018a236c67f842109ee13c46e7803302fe18ec6d9807d06ee37c486c86710436087434c81b5031238a203ec1af23ea0b3c0d784f709e2160c42e801d03ba07641f790130af900ce46d8cff0842373c26580330e760dda019c0c5006601f433586710d4a1a640da8185013e062c0c381891a0e03bc08d81d31a1e050c74082931d39343e68a91c71a1d38d67df8143026e3a52714c3311a3d37c66f88143026e3a2a6f8ce291a210dde6f8814306ed38a609c8d569be334fc09c8d0a9bd3009c0884ddf891644ba119c5ab046615da6e7c48b19fe10840d784f11ab303b40974cff91b606bc2458cff027e115427b84f11ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x364c6c78695222605441d2845f1b3e16bc26440cba192365c0659139a16644e46d085330a5a46ba889c4af1b0a01b40c780e50492014c85a8691222546be8648d971b460e9c2578d85031e01b4029824901ca00a40138d910dae081445a90b5017a1a440a8845f235d44e625790c9029a152c89c82650d8d44e6a33910f0a7e17c407f50c9895e36148648ce123660ca46d082211b21432609292dca17b4bc467050b3804e082234ac6950d5607549034747842a4752257c003025909261248027040a12ba363c027040914ee9148d988a7314e429d45978c9a49f420484c8895f36341268d90886b10fc001812d23650d560c690b286230e7412d867a855b14c41d940098012032e6c680071b21002616983a70a360c3c36a8057087e3644066821b1b1646cc3a28d93116a49b495d8d8e800700246c480cb19c2000c6c981a9055a3612001c0cb19c200246c480031b2e0ab46c2832b035610d46cf42ad80064b5c6cb40098b2e3634004825799c208546c840cf819e034c36340cb86aa000c6cb85971b1a0ca410c8da0814301bc03891de800747f46cd85971b1a01540c280bb01720e640018d850352068c0d5819d1b26361c6cf8d8904ae01b426880d30cf6028436486d50d861bac3a38ce121660f3c2db8311085e36740658da3095e146c29085b51b4218f419a8d951c6e15cc10082ac895f0c3c10c82d31b420cd46ca40cb8e8e032a188c5971b1a000c6c281a91b26095c0c281a31b0e01b48fe8d9b033a362406981ab1b3e015485985b707320284389867b0daa134405d80b9062212ba3a3d1fd1b360e640018d850346361c03681850b2e363402a819d1b12034c0d48d9304ae0284389867b0daa06ac6cf80bb017242cc2db82591b3a10bc8e483118622473431e851b0b6a368a001d1fd1b360e642cb8d8d00aa06149188d9d0e8e36240698003086e367c0d681a71b26361c12b806d0cf61b5409b8ce104b30d0419b8da121923652001d1fd1b361d1c6c480d30732165c6c68055030a000c6c981a51b0e01b489c90bd227247f46cd87471b12000c6c981ad1b3e13441cc80d3026e33849188d9d0b2e363412c82531b46363c19b83111b2a1b5437783cf0ae638da89cc7471b1204dc67092311b3a165c89c8d8c800747f46cd87471b120e64069813719c248c46ce85971b1a095c00191398a4244e23a3d1fd1b360e642cb8d8d0012066c0d0819f19c2361c6cf8d93019e10dc3a35231a3fa366c1cc85971b1a10cc09c8d890012066c0cf8ce11b0e364c0678746a3fb36448fe8da10b2e085c6c651fda3fa0cfc67051fda3fa368419d8354a3fb165c10c8d8c8daf034406686c79b12049467040cb819633822cbc0a70172081400a81d7201233846c5821b1b2110d605380b906aa33848048015086a08146c644359b3a0d5467081251b1204e46c281a31b0e029c804803f1b16095c21a82131b4114be2178661095e1c4c36b44358286338419c8d95065a0cfc6cb8d9b01a648c2065c0cb06ab36748d98143033a3622065c0cb086a3622065c0b9026e361406583551b19032e2cb86c71b4204dc6c283291b2e032c0c280510352364c12d81a31b0e01b433d86d50a5e0cd4945830e8a5f14948fe44358b2e1b1c6d0819d033606840cf8d851b0e367c6c984351b1a14bc3a3843723fb0ca46cb45978752165c6cf81ab23651b1e05c82191b1a10d41aa8d848b2f0e9c1ce8d970646366a21ac1371b1204748d98053086a14be0668d90886b067c6c9825b0342367c31f83a90336361c036818501721a04363852f1b4247f421a8596855b0ab46c751fd9b2216f419d8d9a8a5f067c6c9825b0342367c31f83a923fa14bc2cb51fd817210d2882c20d220947568048ce08d370eec18c44358a36082a1aac205004e04aa101c39705aa0d52004c0091b1904960928da1219a49fa092c32d1b2e10d46c840098012083c6c84009a19a362a002c51b000a366c12e8d8f1b2209946d180530492475495d87150daa00242cb85bb1b4214dc1888d96801302f405c863d0c7e367c26384e509c24b4c6c4400584ba363c0378d9104ca368c029824901aa0e742de91fc80070654029827d000619ec341869b0012080a001c003000a049233bc5bd0ced3e3609480f71f194bc609b8d88a1670e6c859527d835a19342b9927d09914b766c492d786564b4e09c8d9ca57701bc12a867aa5470ec432684e1098d49fe6c5821d1b2118961d286251b3d10d621a8d8d219a083c6c54435886a368c1328533040e005480544359b22037480480dd0672365493f83a700b200fc6c5820f1b1a0d046ce833f2212366c36986d50b7a035435386ef07a20f4c71b84cd1b3e06841da8435232a363a945c2d31b2949fe93f90691b0949fe2199275868236728efcd990ae6363a8c9c0d50b7e0f4a89cc3411b411bc69758d8a800f085c10782151b42362c6708007067e366a003c2590a4a0e9c06a85bd000e368410a8ce1068243346ce8d8923be44e43784625873e0e646cc8d9b00f2189289cc7150b29001e12880d50732015c1108217043a33846c68d8b219a1d146c48d93031649d48c980070d021b1c89c527584a21b6438a9138a4db0614096452f8b763642295c52f0a55494626984cd1da546de228845317113946564844f15cd34ae7778d2b027639427eacfd51519) (ReplayFast.packedGroup 6 0x343a68cc06b1a31068e03990b082d7068c0b5514f81b6453a697c1351a5d49fe0089396a4fb15fca2c5275897a4d22936c08725691b9e2ba857b07761b9a933c1f103e60764900523181b23a7a363c4770d8d41460249050a45f044408a804b071948a60d291a0a3ff066431f91fea41b122c22b84eea4130cfc19c87dea40f098c1054f4b85e611347a551fd89aa11941e0834f071147b697e86228caf161c7df44758bea17b49b684752041140e27d85030cad477e0de82d0852b162414a932326f947562c38ea1048d473613292eaa393159490b51c39dea18ac776469983421a6226cd35b059e0f0426c45c38b1a170c98351bf88ae109a81cc48f207146ce2c682c0a2a7123c8a951af89f640928d4c3b104ad469e179932d2622144a89cc48d268539260ee8e48a25b447c05f84bd0d49447e25d911e8f67169c8a1857d0b061eca891c3ed08b9444e2bd857504c216d234ac58d0d29441e2488424a2030804877c1230505432645a90c38416098c14b5033894240ca85ec23703cd42ce76c8e6f026e351a3a1c1e921211ca63a187292049416635b827a9fe30e641e84f6f89f2175490485768cbf015c32f4f67888e4aba750c1f103e6161c85d4e55a1ce44026b7c53310e916c630b84b70b62193a0b4c16302d2069c23c4d6d9ade0dac6b64ddb9b563a826d1c263222d027606c809c9b4343bc3294d9f9ffe0d146cec3ab06c9366e1d091a69b33010c99a4d9781b2365602180989b272eb45fe4d91896a3c426c7c581254136362f190069a9f156416048af915e353c69482111dad353e10d820f1a4d22be7668d25042a3b2a32fd1ed074e197a3b9c609269642648ae8773026222ba6a5c5830462091269ec3c70b8120e639386b1245e14523eccd8d0fb220e46a584d11a79352e78582191a811f663ec821f0426353c2688d4a9b1b363476a8f4109a23cea6c6cd8d1b1e084476f84d11edd363e69984d11b0136369338f669b17166c3284d898b32127a6c3c5870ba536162cf91069a570bcc2894d138b12091a670c029002e044261cc10912a52f9e50e8a0b078e276a400d2c1100211442298b7097a311448964bcf80f20ed48df4bb780a6015c6ed4801a58220045db41cd87c20732400d2c1089e2de23a3ce931c4204cc6b146f189322f22370cba909422f3a36bcbd127aa2f9a363c1a7279d1b16a3686c51bb2050468946c5827604d467d4699a036131a34ac54d09f62002348ce351a551a0e18186988c4b0ff482c45978ac61f2a29dc443265912be2f1863a886b45ec94b8ea927310d5e0d684c68623160c118857a85570d7c890427d8b12483212ec39b03321b2212bc267238503ee08a868481a3034407d4249834a516a067c0d3224502860238e54801316d41db857a800f16048a14005888e113458240039b22000c6c680cf042a3382001c0cf19c236441108da10492365c12e8d95019e33846c882570436362c0038d9b05a64b7c0678ce100a20014001851b0e7204a436a80a11b09001e12b82651b4636440678ce10436362c1108da1064a0cec1988d971b3a3654004800684bb033c670821b1b1609660eb919884af36440678ce104361bc2124c3291b3a033c21a8ce0824b010480440fb84a219ea067c0cf1b42364410b821d1b1a227c6c540cf824a36242578d85027249d2065c39921850286067826304ba09946c98d8f1b4606540378310800f4b7c00340218b06091a002cc39005243246cb80cb1b0e03ec07e8005072a0e9c1d2839f0732368c6cf8d991b3611dc1b285710bee191c1f08ff0800b00146c6825705560d5c6d180a104fa367c01080051b1a43246cb84af1b0a014c1248189026e19ec67081390daa09621abcd912192365c0028007800e363212bcd89024a095a155cd91015200146c680130e8d001636390b304fa367c12e8d8f00de09246c886d7095e361402982631b26065434086e106ae19fc36280bd000600140ca84c90c7a048c15543578196361c8648d9708be11dc1ab8d988043006c01080030182033c05f83af1b3509f6013827d1b1a41dc6c9827d1b1a364436b84af1b0a065c8648d97086e009c1048005040909f66c884af1b0a065c8648d9700a6092436b821519c204946c4827d1b46028434081390db6096612c8d9c84fb43240038d968197032c6d184af1b0a063c03690c91b2e014c1248d910dae1a0c34086db04fa0edc1de8d991b3e0b5c21b830c84fb364436b84af1b0a063c124806d00a61a0c85a86a704fa363c89c8d8d03aa0924114427d895e3614001814d0196368c6c886950c4a44e46c6827d1b26165c6cf86d7031e092403680530d0642d434880e50ae614ea2cbc021003600a4009864d058a4df42cb829c8d0712bc6c291391b1a189413e8d931b221a540658da3029a43246cb80290026006c0108003074a0e7c6cf8d990c9a15cc162937d259d18966c886952192365c2578d850036008400191131b261a0c1ca83990c4a42f405f46839b22444c6c986d70196368c89c8d8d095e36140c7806d2192365c029824901ca006c01080030d021a0c36d84370866367c6ce83bd2026193495191cf04b2038a889c6950dae444c8648d97095e361400d802100060e541cc80bf1b36037c85ed1a921791a5636b80cb1b4644e46c684af1b0a063c8648d9701ca000c05e826704c2)) (q (ReplayFast.packedGroup 6 0x21c95c4ce984624c24188456f8bf6056c855926f0ade0a6a339c673252d215642a82930c81215e1de84c690ab16041af82ab0af2141487f483fa2de3be42f8882b890e0d7c1558dad08f91f860078ddb0fc200b22b8c483096617c42f584790ae21ed23f4c00f21cd1f8e00784b323f24f3c3da47cf8b4e127a3dac4b30c9d1d2636385748a07142440940b3890e1c1a02fd36d0bda120c3bf405d8e9234f202dc48706be16048b7847d1fea10240b14059896613c2027c5a7217d007ea2e8182803b365c0ba8111022a03cc360401b9ada33a2007c01d003e017402d80590036003c059811103821f3c7e087cf003e0074007801b016604440e090ad009e017c02c8139027610cc696404f803e003c00d801d0a0602cc08881c10faa013c3da926300b601641bb8e4a8f9f013c00f8503003a003c00d80b30222070494987d524c601648818d3f0f6b160c3e740b39056007442b805b009e01646f782c7003e140c3f491bf0bea02cc0e08fdb0532122c93188550fc61ed2415c01f0fd2122c027842d0a063eec198920d1056160c941926300b6016441f8d130f9e4a623f4cfbb009e140c00f801b001e045c7de9283215a11142b287e8a15b007c281928725013ef6007801d0036045c027801f24c6016c02c8def038248dc6894fbba4c6017402c854690af013c42b801e809f013c2814f6da3d24c6278dc2d305f13c2e14590829e0b3e5c7ab85251f5d3ad62348d3d092e4e82729c4471ca5359e79e8d7d04223da26aec2151cf534861078c1e99cf33ec6908ce71aba358486d8d669c9b08042aa92c29c0f160c2bb4503a4c60a2c2814d1380ba01646898e0719ee083c67c4e078422086c7034d418bf6122c8b24d1380ba01646fa8cf5042a37da629ce0719f208446fb4857803a003c02d80590d8a006c62986908fd34a3c42b87e9003a017402d801b001e048c73b928318a6017402d8059024639346864c5383820442457c48522c5211e9eb8e1a908734341078d0a907f050409d82111ba520ee0a0813b1bad20d64578df1028604e41bb820f1a1920be1088e6c8cd719ac22b85ed25b120ae22d85f921ee3ff4246848b2819209622f83648fc7016c02c8583048e18ec6cb8c3118a604cc6314771812a344a34ac6150c61013e22d801e803b003c00e81f3009e140e02e80591a710bc624584ee809f013c41f82f1256a1dc2178c4cb003d013e147882b009e211c28182f1106a4a1c41d8695096620bc1fe84fb23e21c949a287e28d2b017402c800f003a07cc7828f1b1a82085478545038a0620ec2aa88350a0620ec27d8497215a210c0278847267e162c8f887250e6240943f14503a15a210c943801e8a0314142d3930e816b1404281404f809e1a54a1f80b5051d1e2675984371f7502de10d8d4c816b16dc31e80b7016a017c02e805b250e116c41d85b50c0e16344158fbd1d6a3db421b852110491a5641586950f1120962e188348d2b50fca2786950896210a34ac48f087e4a1c277883b0782111441288350d2a345417684a9071a20baa27c43f287e18f405b80b3092e13242258843250e20ec983876d0e4e1114412838d05da20d4a23c4fb0a9a144aa1fc83f009e4ad614383ed00b2159c22d92b4809f18f40275421837a50829e1c23705394ea602593a8a2ff160c8bf91889fb710047ed510f8be617bc2fa85452786443aa1ecd1d10de4ada7c5c4930859256e4b3895b095225ea2dcc5b90b7e3e2a7e3cfc71b9603546e04fc7818e03247bb4efd9dfa134c7e354338c9e0b126dac06b00e236d2239c473076a0ba2a11c39706d60f3c851d0a300fd506e22a9407891610b283dc2d320f53e0621984311f0141ee02b83a720f550061fe8b069d5710bc7484ddb8812101c0164daf9f5e16f47bc4dab9b56376c6d7836f1d554fe632884c896672ccc2ae8b3a873b0e742de83d2a7e313dc0d084eea7a74b0488953cf8ca613c48d484eea73f0c441db9166a73301140f943f387e617429cbcfd7173d094e5f68bbd0942301a0eac1d504a608a29c6d4471b014dd62c1850b045e15da9aec23121bd451e93f914722651c7e03b871e8ed701b43b547a58ad20ca48014291834a0a443d25359a6ba2fc29a5c56705ed4d262a8855d130d4d0e9a18ef5099a3f229a1c4cf1f914d0602083088cef0e7433b4fc59f8a16ec7c25339981e30442a68c08a30b0afc9be9184a18f05ec0c18489289919ee037824b0cf50e7e1cf90c70471106617984191a554cd61db924ca6630d7c003532d880a04422e2c3c70b894cae2cc93408b43158c2d052fd889a411a97bc5a722854bc630085570c3d4b767938f79041e3d5a96bc3b706c936860cf8da0a5a704244ab52c18b56450a95ac05f06954abe37b90469def163469e4df39be6521c72c4eeb9dd63b942dd8ef69dd716fc2dc8eea968711445a152a3847e08342a34b9f97f2113c5cf52a18b9e4a2e19f85d082d305a423f4a99a7ee184454c51cb975a2fa23d9c5050f6546a607091a89a6318249a5435b86b634c2740c06f1d011fbe2bf87eea22b08548e5439f873e4452101c369040546fe24591be9b1b12346c6527f873244228e7c3b9239d215624888549d3b141474e42338a0e08ca831c0ad20c51ea61d587a88cc310bc33042a78afe0a9a012c02524fd42c62c382469b2f05d46cb4d0f8afe) (ReplayFast.packedGroup 6 0x347c73d82151d1d3d267c482d09e333d5c09d8e6e9e133e9c7ca836f1b99002600485768fd315dc2bc80790fd13bee77d8d7f026e3aca69fd077059d02de05b929d1e3234fa05bcf49016e3c227e1c1c322e5211e7e18215108d3f0e70981331ced3e268ee941e8de302a405c81c680fb0ebc278403390fe00cc03e45b98b723f2c7c485bd1f851b5e37886d697f721bc68e86528daf2ed45fd84a90dad1bc69ea86f10dad421e05e9086a95306b41ab80bd0589529e07083f49f3b3e747ae85211f69529625085c28e531ca469e44198a9a13ec20c405989060162a51c5db082d34ae695878ca7f7110c6d6424580ee01cc1225185a4224614016534587fa4d12148c2910bed3f169fd8fc4a3fb12648fe54a185da04047c5549f968a0f1c5c4549d821224a2a2ec8750ba146160ab928f2309224e096919110ee224aa2cc48328b14ad615992b48baf11342eb439d81aa0e7254cc6031531170e30385c2a217034c88542918bde0a4220fc41f28b9413e244904e86b7121c1ad4db580da36d233bc2510ced170e2ad85c2819f0634067452f874a14ba885c39922151e669c18798a4774e0c91d42918bea0a442c8549b80960c22a4cd13b02f9525e0998eb2a80310fc27b8800a2970aec15c914a9f8b50045824da19b42194a2dcc5b91f89525630d8f0aa3af157457650e9a08e206c87491d6a783029c9e04c0d980e153c60645b38b6242fc2d9923ca92700ac1728fd8a5b304ac43b840525b15246096886f033a0b325e1cbbd0a9e2f0aa47c44b08a22ddaa46ca890a9e2a3aa45c3af076250ca9fed3fd08255226301860514d951fe98f93588c0318143008a86a603057c980847d0bea3aa2980c15f08fd443e2f4910e8dc31b8424e9300a8fb2e742268bf6a8f702a405381bd058a0b3aa2cc1bb28b147fe1d491fea8f30c5c2605439a8720902a3bc0d9048545e62c49130852312cc1484ec9851645e2148c2910ca5376e5ee8499178105766ed815d1d914dbe05c936ea8db12dc05f54698d3644943275467811a0e3aa32c0450092060aa31d0a509ee0fbc3b3530d8c421d5c37b86b1261a09eaa2ec0f32861516e05480bd07e940fe81f83f4a8b312d427945cd8b9a5012a2bc0a90131514e2cc87caa89f2afc2238ac2800b001458b84431611173634d85cca87f0ecc17e5439a66e090a9b1c2a126c63f8aa0fc7cb1b0e46a68d482caa81b0ebc2e653df890618ea9a4d34911dd026e009809aa7af15749eb53498c364d229acd35917994f5e2ab8c02a79f15742ab8a0ea78306dc2448155244d2f465e8854f236d07960f28578a77b029c05584c4a777029c9e052bb8daa4aea9d8c5fb080217da9d0c3dd07e202fa9cac57f0b3217329c5c4790c6e17da9c4c6350ba54e1e26381a708fd4df648b84a912314dc674981371ac54c2e1209399048538a67148426a61317fc24e9026a59b18e42e74b338ab22cca961c45308962ed23f1c4830fc512c6258836108f14ae61de9262a45f043401650dd8942111c3344daf9b5e3e8a2d4c49f0b5216ac8889415017d3f0624a8fc0a0db067c83681c6882b048c20a50118b5216ac05f47498b3615fc6c590dd0bde17ac3a482989f270b3c2cd90dd20224d6a7c8c5fb092645d2768c3c71d25392e31c82469b9736fc9174dc9878251f26e3c19d025935de05580bb038934961bb8d251da204ec7254d2586ee34921cfc461073d33ae6e58ceb06d60da46e34ceb9f220dbc6e4401b803635dc1b4836f19d5372e6e58f9f06da3e4a95ac7b9246d007e00f8180a53312dc25c9293856a479a8bfc15b22fd4a3e0d29388a50704249154f6785664e0c167936b1ece06dc2b691730ca13d9e1599383059e4dac0db91730efe4eec2f587ee8eff0acc9b8936c8e3f11d43bf4665a4be19947b3405f8966017a007c00f0e3d4a0600794789bb7003c6ed5051801e41428c2c00f23091b9e00786e6a353003c8d45229801e48a2896c00f22590a5600782949cab003c72a4bcf801e2f3a91ec00f247936160078d84a0f3003c83c40a1801e02823d6c00f0f59095e0078256a4c7003c9ef46a5801e1a923f9c00f0fe5341e0078d06a477003c9ca5237801e51da916c00f28f5423e007908e8d5b003c3565173801e45ca908c00f27614836007938aa223003c88851e9801e50e21f4c00f07d1479e007941ea183003c86051b9801e4df28d0c00f270d45c6007922ca2c7003c8d0514b801e46e28a2c00f229544ee0079170a237003c8a25013801e404a05fc00f017d3f9e0078fe6805b003c0164fd9801e3f62281c59b0462140a881c59b22ce08c42f985eb22360a74363864ea1ff0da481345038a06193a873c48f22e9436e3f49166a15b12cc8b750ab8b36437432785ed0bd611ec8c682a69feb166c25987b50ae243742f682a7231a1642691cd231bc1059e0b3847c9f83003c04a91870fbe44ec35681809a57176c6954fbd8b1243da7ddc2f311121c6c3a08469277a34f22ebc2f31e9617542eb92110a2536b69aa92cc8c83114432048ab83da154445547e7801e505c8ee92210bca178c2c2859b1b161fbc11685d10fce193a404c4951011140e88d8503054d35b6221861c9a5b003c8ef94789a27009c8f34641a6aa4c2a1f5c5050b4e15f20b0c6172475021e007864102c245bc1af857f052639542bc901307d6))) (q (q (ReplayFast.packedGroup 6 0x158c795400d911242743ab875f0e421c3437b87270bfe03a469589d30f821efc0f690d5089a26a441c84fd09fe0404085810524d600344e8869321d103a684e87551fbe1d5c38687270bfe278c4ca87c50f8607b486a89ab107214642ed84fd09fe040401c926b13c21274a388467054a03a2695cf4b05e641d428c4889a13a1d5c39388888ccb281c4f2866513e5286e1798d2a8f1b176c3c642dfa92a23dc50d909d0eae0b7c22a861b05164b640f68e5f1e4e04d441c4a1ba92a286a7cac61b28913c260f68dcd85e6146250dd09d0eae1c9c4778889a5964b5428c40e78c36039c44480c50afe3efc9a448899436039c9c885fb0c360a2c6e68f090c362222784c49313cd373684e87550d722674507827104020a0c09189f2943728540f690911435279e0f6909111e122268ba856903da3caa405c2ed28350b7e30d8f0b11dd039e9e780e727220b7c7f694cf03da1464635947d213a1d5c41c841113cd186614582ca8b8f056c993926f092e17a497f43bfa40e0b3a16fc61b05160b2c90392dd11b607461a08d3881cf186c14590830c360a2c08a81d10c360a2c07394db077e18642e382df11b5171e1a08d39079b082c13182ca877f045430d828b1e2a388a16fcfe1041218d4a6640e78c360a2c841861b0516045407381d18ad20314a7740e78c36202c30d888901ce138ca2440e785be120c30d828b07da516409694eb111216dc08a84cb09e6155c0e1809d29aa429c05e839506c2082c1df8f951c4e3c247d38e991e5646f46e68fa11eb6039c1e6806b05aa074437543bf86520efa175d27105d50efe2ab90a706c211e41df85e70b8d429e88882ca9113186c14592cb1e4d1876661863a8aaf01d403c847c85bf0bb485382df0c3a4f5c5e885568c3b203444442df85da429c30e861b0c32435c9e0848902520a2c400943108ba32fc9d5815b05be4d04362461da72253a49a4861c8aaf155c829461d8c3a1d5ca7688eea14f186c14590a72106435ca18861b018a0a2c2b494ef9e2a389a853c61b05164e44a759083214d53ae1f6854b21c9429e30d880b29d5155e3ab86f70aba155c5c990a717ad533ea678a06a9db1c9c965851891134e4430e87570e4e1bdca7683c51112279aa76c9ff214e2792a75d0d728620bb430e87570e4e53b419a94eb1c4d53b671194eba4720f1467154e9a7222f447f694e9089a239aa74d0750a3223baa11c0c9284501f603e84f6a9cf162c402409b81364c6a913c1c1091e489a681ce051c3a086c68154e5898e51441de85d0a6430cd4990520d846e4832989c3312625538e30b8eb48ff70a2c3fd54e1a13e24623a4c2b30e9135967938d6504363de27e1c1bb1f85537e0e18d84a9bb0e3426454db88a2239aa6cc1a7017d535e241847aa72b158c9ca54d5923a2454478887b05e626a2a69c5991b9e343c45a8fff0a854ed605393b4a9a343041c954cf889a2792a66cd1320cd11ce2ad898887d7013c23983eaa9970ce41c954c9a19e090a9bfc0a726fd275e020900b13ad531e1d883af0ca9531645f8d49041e3552a61c59b274217420e9c54b1d3a074aa56c359017d140e11894ad0a05394e47688eb1ca623a2a60c5af0b5a02faa3cc8b51ced178630885e0a2c31c6c3a08eb49fa7185c2d3804f0ca20c5c7e950bf8c2e42fc328853f035a51e25b3c57f22c12d2e5b3844f16952ae65728ab915da175c56354bd84022b6a260c6170b06169c97b804f0ca20ed415b84c0a61f06bc16847b3a97a25241fe894a862f169c2828317076a1ecc98754bf90de04b40ce82cea97b0fec1fc8958a9771bd435c82828bc317849d354b9878e394a7c9cf930b360ad415b9135a7424d6a3f1c059226a1f8aa5bd3a711d1350e76a8e6b026e350aa5ac209116a078c1534d699c4e3a640998d6882c70adc0b14bf786860d241d58bf6a9671bc416754b191da23a47e888ea80bb017401154ab87c236729dbc5a72062013c9db822d295534a62cd8d291b1552be1db864ea95b17ac153532fa65e2e5aa55c4b90579525e45783350ef1523e18388aea90f15dc2bc850906c9445e25e8f109c9f16b42ba4deb9b2a36640558be29a53445c327437b86f637ac69481331c9d513e6c28576a8170ce4212534789f614a2889c3bd222511962328fcf07f62dca89ac5ed226a16426d1c5a70c2e013c6d18650950f2a242a98a86a15b513c221844d159920ae2598571215a20ac9a34fe98b023fa29f6cd91017d0b0e14b8ce505854d66a47940aa53b0ef42644df39be64a74681533989221c1a990c33109ed4c7e17f858106ba0f841c4529b82b61224203836308fd42a605e93208a4f13ec2938c0d919e14525fbc0df07e91b8605480ab0b690c4e3708bf685c70b8c1899112917322e499c43a38b7a0e8a5b5c51918d60bcc5b54be386320d1245ccc0d0aa615646014895a1522f72439cbe30dad07d60fa88731172110444a51cba8b60d12890c35d224138fe25f8e3e9cf34fb423d4e3f8dae3eaa6edcd9d1ffe0d0a6c9cb9b089e2fd25f1cd930dc2153498f8dda8dc31b845f184991789364e5fb854d26b12fde3708bf6975b2eb46c991cb09322f2a71bd3910c3d35fe71f94971afd38b694d82111cf137ce6f9813d026e3782715ce371c5a38aaa0fccf5041e33da9ead0c7059d46a696691a905a14a76a438d1e9f13) (ReplayFast.packedGroup 6 0x7c247dc97b12ca4e9c4b84571943607a448790911212237c3e788f881cf286c0f485710c0a187c07387568ae3350446f4161943607a40b088fb0c0a15c20b0cd2b0c0a42446e5861f0eae1e344a881611229372e4ab82f3237534ae47f82f30a321cb437e853b12012ba62ae8a1b03d242442ff863d213a3fbc3ab875509f2176c2ee87270d621c347ef851905da0bcc13d810115d222bca0d8bd11b9634ac31e909d0eae1c345e8875f0e422acc729831122ce0d3c2c5922321ba2562729c921122e4df43e24dcb923e23c44b583111a5b0d3c9114d2b8ac6534a5e8c91b11da259c4ad93e506212ba647389150b0608c47b782a1052e076c985499584e6265255ac60327f5105e1798416956723b472983c711e515c649493fb12550a462fd84010ae20a4250fc58d13a1286e00688e3248e2442506c7cf276d27f62bf80b904be513a4fdc54b05ed27c62a78559142d27be983842f24e50586159816093db115424582c7035a13dc99083db29b927462a891ae932b142c85e415d80260572430c5fb267121562849120907f153c43047e1891e5262320c25b23fd0d56069835482bb02b40ae401d808600722abc5570fc1021e0438855107d0b8624b9342852b01d414a41d3890a372c3bc410b851634b2006c00d03a6042c32091e50f7e0b8415982b7132a2744a604995856a2652170c00d03a6042c32082e10f7d27460de946f011218e48f1818301de5132170c61b23ca160ca378247246e27441da85750bca0b824e8c5830c36193c2f182e185c251224cac4890b0651bc31d91e10bc644b2325c5ed284d1906006864b0c82186c2d389d10f7d192e3258641001a074c085861b0c320acc785828b1fa6186c4ca49d185162656903856911b5192e00681d30216186c3df82b505661ee414589950c96477c89649958f7e0034437861b0516074c08586410912013c3278569240e17b47ad8fb51d323ec423c83b31f361e4c21b89f48f7f186c30c4641801a186c88c857f07d7186415b82b52985074e30d854b05ee03140e986170b4e141445a865107d615dc31a8f1c8217274447c800d021626543df81ed13a2181430f90910eae1ac4320948126320bb4080891f115e13024cac10b132a27444ee861f0eae350432049dd8c0a23e24e8c10b0f0a00324cac00d02161efe48e87858566199611888c725e5171e8ee85c71f8651222e3c3ed26b5042e08588e084d70fb45b3410b8c36003403dc28b1ef9003603d855d001a01ec2e3826b0216491c332855f15d919962c1854b0c361f2c7df86190b322f449b1426b80f6186c785855d0217265448e407b80f6042c332800d04d6491c40585d7957a2ba42eb8aca8ccb186c785826b932a01ec492410b80f600349238af080f70034135880b001a26543df87850cca01ec0858aae80f7160c84e875d0cc61d5c37285ff0f1a1f1c5638d3d21aa162c27c824700f615d2332c00d132a1efc3c28ae1156e160c84e875d0cc61d5c3728aed1a7a162c2c68aeb0cca091a3e2c44708d1039e39380e68217427408587568f7f525413544b1a3ea123c25893ec8f0b09ac0068657001a09aca4a85870f0a265484e87551fbe186c4e889dd0f7e2abc22687c515651efe84e87551fbe1d5c3c687bf158127762c3926f100211744e9c28b197d274613594950f0a265455a87c7a13a1d5c3c68ac28f0b09ac7c8800d2162433c4ca826b0b0e525484e87551fbe186c8db8ae10f8a2b64937845d07bf30c4658821b191509ae84e875f0e421d547ef875d0cc61d5c39385ff07be1f1c4ca891d123624843c387851226171425291f103da09a413584fd09fe146441c803902061d4c22981b1004526a6188939f06c91f1e1ef800d0c362204858828b05a20b2c80d80d922e11906489878d12290f7e00683df132a3504320478d8e4e286a320c91d122642743ab8727124224548f882f30f1911460f6948087bf003444090b107be1f1c3208d410bfe2abc228810903da4c32320c7c7001a220485883df1a82190448a47c7801a2204858891d07bf186c115828b05a20b2c0dd914505420f7c3e382c08b8f152c9eb94530aba171a4cad2470019222675484c6901717ec3fdc49322c91f1672b933d26111f0ea388e5705421f062c5941c8f7f395c2c585d108a60f0498446938b161fea332d14300f701ec1a7915888cf0bcca228dac81cf20e428c81011015003607384670019171e2af8c0688cf152c07482df8b320a962bf85ce81d315742af8a10801b039c16f800d01d20a940f68a0d134a2774302861f11ee1d5c3af8f91107252043908a1f02020bb47c588af087e27ec23442a581ce0b7c00680e9213a1d5438085ff054a119c4c790d5135a176c819446781ce0b7c00680e9054a186c233828b0b8e27bc25f81ed1e51171e24984012782056c73c4467854a42743aa87010eae186c145846711be52dc475446783da20e47958101292d0a9684e87570d621c9c83a899b0a324c644d882ed020223b44578db313fa17d431289f081d328544ea909d0ebe1c8450389b311de114c152846901d22842152c497093a468c4ff400d85be003450a8a0d13ba175c4f6400d85be039c006866481d3158c2bf85c729a5003684e87570ebe1c8439385ff0c3600340d7828b102203a44e6810b83da042441c40e99a56278c01181ed13d2)) (q (ReplayFast.packedGroup 6 0x206c4d742ab9b1e0aac007805a879705fc0779431244a3f92174c0390b02027c30d902f0efa0ba4a2481b7037a0a2c6c29213214d0ba604f80390b0240bc3be947b0f7e27f416281b71f290b0630d92bc8073027c2cb880b05d21e1401c861b00f642b201cc00d03d2188c3ab87271072145428c84fd09fe00e417482c10c461d5c00681e90e4e31ac3af87210eba198c37b87850c36119c03d8ab9158a538c56142e9801a07a404f82e9087e10aca4a83cb0baa187c3ab8839294252021e5cfef0bfe18141e58a8488570ba4215861b100110ae174843f001a165c160809f091e0704a3281f303b207742c1842b26ea15ec90a90968857160c2ed848f038240e4a0994650bce07cc0ec8233281e15ec25894aa85d300342ed92e103d2165c04f86230eae1c9c41c81012566146427c82ed0bae124c457842b0b0626a400f823b0af615dc1db82e88bb700ac97c45d7801a07a430d82c10f0a188c3ab88390e4e027c14585d72566146427e84ff007300e40818109109a212c81645d7801a07a431187570ebe1c843aa8fdf0dee165c23392b309f2175c2ed930f0045176e4368583158e2e849cf82310bb61a4ea0791108baf188c3ab86f708ce2e443e386930bad1e1630d8f0b013d1d860e091f522a6425c02c927925311d0ea60941c8d2742743aa8fdf0eae1c9c3c688630b06491c11881e9281e1f3428a8f6f17160a8424f94152021176e118941d0536162c0ad8e571705175e5b2935517190d6e1ad92108b3f4644094827505310fae8798bd28137489c04d8fe48583186c160800d0b2e476c2c383ea8583027c16086570b2d0b0604f859723ba186c00686190542167c2ed86930b16167416091110bad1a4e97091dd0b0e4d6c9ba83dd03e64c2c888808f009245c49ea45db8b0e51ec118940e8b3f4b848ee848f03824b24a3285e70bca07cc8ea87ef00564dd411780890b3e395425883648b2f07c4006444d8b0253049094295a10e095c8b8919e81cf3f7445a8e9c813f157422680e7013e238c48887cf052a1d0c49942958b0208c46a58093011a215403991b9247633948a594c106b215e204fc0e7089a027c349893911c624d411888550b2e353c15082948b2f238c2c5858d093e24ca04fc0e70b02165c04f91190d26199415d82b92985027e2cb85db013e039c22686930ec21b2c1508939255612744964761889a24ba365c23110aa0a568b4829505351a4e2268910813f11342ed80e70b2e027c48845db81ce11342cb848d122208c49548f710bd20b0a2e3c2310585165e22688e286b708dc91d415d8a0a1604243809f0b2e0d7c1ad92c1000e0aac117802d02ba40448609466894f169c28290be889b15742ed85c7094e1e144ee86cb094e039c30f87570dee1a4c48d8915089a2464823883f0982247a349c7570e4e1a4c17681ed0a311b2e07384a7105623e448a860529c1129e25380e70d961c7c04f890f0c0a187c3ab86f712ae25c48f7897a813f121c04f80868e3f162424687d70c7617a42f285708d97129c49246938b120d7c059922523c2178c2f2808d0af608b489645c78b8e176e43080e68b8f129c07385c711ee23842c088e711da113431191ed0eae0bb437b870d0bb623ac1fd92fd270a20fc1a792f711e1176e1599383090e49d438f902b244a02cc25d80db0bd2178c9b980be8b8f238407384a711ee123438385e30bd20acc810937326da51d489e43e787ce2d9a2c2c3e70b0a17422cbc093060a4892253c6930b8e129c0738581213a1d547ef87570e1a17fc2cb85db1cae12742c5864505425074490858d123e141432c83fd122d176e84e87551fbe1e7c4b689190bb617cc2829169274a25aa2edc23110aa16042b893232371165e34984a70b2e42743ab870d0e4e18f44bb91f109f2176c5e846938b8e039c30d83e30d264d6a2e3c4a70b2e039c2e388f311d642743aa8fdf11da395c2c686cb0a0a23c2365d09d0eaa3f7c47588ed1cae162c2c087570e1a15d41a794b08cb3395ca7392228b8f039c99589e6894f129c073408786be0c4467485f1010d165e0738581091a129c38391310bd217943eb85c70ae2165a2e3c8e711d617fc84f45978bfe246484f89148ae308c48b4939f232e4442253c0b30bce17946c7916f0b1650da252c231093e16ac16143cb88a64aca17cc4a112b10a8e2cc859682c306eca6f41058e622742073c55d02c2039c50d81e90ae223f430290911282187c7f7875709fa13fca4088e5128624f450d81e90c0a187c3ab86b104e2244c3c7827b00721d547ef875d0cc61d844438583093e1f3c118858b128e3dbc3ac85c1094a129c15183cb04ba1d4c365810505f115c60738a1b03d242444a085990b2e07c20b0c55d01ce249c2b880e702c223f43028271143607a43b088870a0a3fbc30f84fd09fe1d5c3ae878f11ca250c48988392902198c6a091670f9e00e449d858b128e04146a78759236a170432c819905460e6c06a90b48ae3286c30d857f02c2373c687859903e242e42e3935b045a47541f99079002e06ec6ce82cf09064f7c25a9093267505860738a1b03d242444a040e78aba2ba450d81e901ce24e4848893311c61f3c48840e7943607a4574816101ce15c484886050c3e1d5c3aa883929021c0408082ed115e23ec6958ab3098226144ba895f297225aa695d1191f26) (q (ReplayFast.packedGroup 6 0xe94066842f0da208e25e8c28f0d890586277848f0c724c5c27a91db03e21f1c85c816126ba24423b2c4a10eca34c25d1c47710252d9600a8de89667117c25f4ae9837a02fa55cc1ed14251cd61fe84a90e692ace305827f285a41322b8c57f046222049ae930b25c2176c02281dd04e6408c72a939f0ae2492a4fec5db135127c62ee91f093df42b4728429fa3720a7a4f3c9e713de35d410b8d4893df088410a8f6293cf3e0c6aa82191e8d27767af84311ce526be3e382ce92f7036499b453984ca082c29c8533221d255e33a86f30cde1b540658ff10a3616dc2b44947830605fc077888e928707b44e14895912a51fc5e0493d827204ec69943e587ca4c1a493cea9099124968c485f306211dce22084a107f21dca490c74b27ea44a211ece47047a3ff248dc0a9014e0af232cc7570eaa1c347ef86589233031c33d474b872e0da43a549139a26406244ad47f112923f6095812d0026029c80448bf9f0e3e04746842f1d0d20be41788bf11fa083ca6284331a1923f669d84331a1522fe45f821b042a4a7a47dc19f03424ada479d24f0dc24bbc2da438b82820e2c09d8dd491cb37bc6e888e51a5e04fc68448e59ba233c4679485590aa3a1c7448da923063a12457cf3d1f0e083c7b44855827222ba173c2e728d120be42a84331cba20bc68848af9dca36dc77091831dc520d641a80b69143138c3b494d6910f22d42a3486383de218c44381350282344410b8d0c910f211c6a682171aad218e6bf81350282347a42bd2e508512156a628f16909b481c43a904086f70dec6f981ef10fe088410b81311a19212e10081231ba920ae1d885b490370d04a05480d9ea20e947ac47ef98724b4c2c68ce28fbf3bac77a8eff0b7a3ba217cc49d05f11f5e67092548f8f51dca1c47b9a94e0d123cfc49d2096411a3c7c4871f791dc63b8881a8f1b125c39f4771a092411a36fc5f9282d1b061e384a109aa2284983461d8e3611a22d9c7df04fa0bb41a793028abb159c31745578926043c9d48db288cf043c1838db2889b043ca4743e5a10a511a1c4cb6d05e62e8a1acc48506b10d769288f3886b3100473c431581560f945f142ff8afe513a119c7e90af60edc12b41cd845e0ba20dccd8522690246399876d13dd0096360932d0d05007e00f83e3004a007c04f80950b021dc40488ea0804b007c1f1809f003e2d9c18a8581039a08cc9ca809f007200940dc835a846716041ae82ff071106e60f8861b00720a1c9ff9207201234e200fc09f089a007c3b891e50b02377c04a849517a606e4233401f8aae007a048c49501224b4200fd409003d073624a80912521007e01c809f039a007c36f9416803f027c0e68771012a113424a823309c621847fb92e1234a45bc00f4233812a125422a8bd2839b11340e68455046507360e682338c3600e4146844d0b02027c24a855d1f5a0f8411990cf299508ce0f88d64839b113401c87d70c36027c11981cd03e21574146849506b2330c3834359837e06e4146856906821414808919f116a34e2119c3e1089907362ae861b00720a342268581013e125430e8335046602440e642338f1a113404f8039263e1f5c30d828d0b02125419a8341039a0b8c1c483590f1e0c542d9835b0f3e46149478233017d1e7e0f8861b00720a349e2802720ee34e23c7cd1d0e0e33bc639813718b91e3622683e1013e00e430d82890b021254279863b1a3a31cc62e8137184a27c41a08cc28f0b055c14e45ffa22615d2226c0390c362ccc22645d586ba00b2226c039013e186c226877103d21754002843f0d064d9c96145d5812a0a242ff835f244a175413e45ff8ee24b8404a8581092a3efc8d2801fa6ba007a2eac32f06623eb2226c44d0aaf17ec3bb809e889b00e404f844d0aae269a226c039101a26444dd8605089a042498645578b02125497685d4889b188c3ab86f704f2411c4df43158072269a174c48922ee155a171c3e520b50b362a483290a8100e62ae8038852b16047df82cd1efa06dc0de82e30b0240bc14a82ca85c7160422642cda6ee1ee42c082cd205e0ba2155c31505c500e615588610071175e5e794ae898b12542c491e1095e401c2f483cb205e3fdc04a918702fe03bc167944d1b1e19348b743cb85664fbc9b9936d25721942155c2ab013e00e424a861b1f2a06dc0de920f05160f2c226d02f089a4a021e5c58100710ba615982b705d2022c22692b485d312541e592be8557027c01c82e9098a0aaa2cfc5691985131624a920f036e119e2c48095092a48843b8822f045a07cc18294d08857176c82842e9813e00e4155809526ba027c01c82ab0c361e148569187012a12540bf80ef28624644447828b0fbe50ec19d8e351ddd0aae04f8039092a160417482ab0856483c2eb861b051606f40db8581092a13142b4861c885700e42c0809f092a175c01c858108564434905442b8556186c3c282e90072160404f849505162034233842b0ad21314045903524da4afc0ab8116898b4044262442b83e23cac7d6842b20e9119e15882c888573bcc21584671f6213447d390c1067a0abc2cf943a855700e42c0809f092a3e5415585d78bca18ea2eac35f252d13162c0919f0aea08d4a5644678b0213148469212885712541af8d8f1df24c0442b42ab813e06f40db81af0f0a00e415590ad0c461d7c39089b71362) (ReplayFast.packedGroup 6 0x2e64b863a8003035c6de89871eaa002c7a7836f00023d440178f5701ba3b642698f45018244cc33a86f307aa16fc1968f5a801700041908f508003035c6de80dd1db200bc7ab800b130e3d5406080471e9e00041b3836b1ea60b746c18ba308be3af40c3803102a20394075812f1cdd00c6269868f0d2e06d2000c9871eaa0e6406e8ed901ae36f40178f57014e442c37786ed0daa19b40188e09019e0004186843315e5033e06b81cf1b79011e06e8ed901ae36f44c38f5501820dbc01a90a3221500be4c38f550182033c7a8818d1b7a00bc7a280471e9e0dbc01a83411eb616fc7f886ed0cda073a023c337005f06346de80cf1ea2351c7a28203222a34e402381e91e8a261c7aa8399222a152c01780c105a6020433786750daa1b3c379927f01960bec3a783d10c1a4d1c46787cc840706346de89871eaa0dbc7a783351189073e060807e831b002c06b80d91db228646a340cf86520cac462400b930e3d547ac800b09a2133476c8f5701ba351c7a280cf1ea20ca488a40cf814e02a405589871eaa3d642688ed9228a36f406e8d471e8a13347ab80cf06de3d3c0b5c3352229033e05380a90156261c7aa84d11db245146de80dd1a8e00bc0288f45099a3d5c1cd80c1010219bc33a86d50de644541e882690ea2128c93f8047866a3d3a005cf59055a3d440238dbd019e3b6406e800b17c23d4a005c0dd1a8e080c4c38f550736030400583cf0dda19b4040400b9e8a03746a3806b00ae261c7aa839b018202ac053836706de15cc7a78f43249a092c00586a70d5642d492281930319002e12582dd00ae08a48ca81cf00163c0c3d6840902d624640c981971d7a03d4737416b8daa0c3488a8437226e43ac73740cf80d6015c4c38f55073603040b58355019e1bac18e83cf1a8e0dbc7a78f450b7e0ce47ad416b8406261c7aa839b1e8a093c1258f4d1e860d9437786ed0daa1b742b98f5305ae0dac11c8d9b06a610dc75e845f1cde0a4c0b54365930e3d5406083cf06d62a4218ec061035e029c46942039eba3d140358057130e3d541cd80c1014e09441ce86eb0d921dac0cb818d9d7a463c7374047855a3d447ac831d1ea6035c6a389871eaa3d640c680471e9d06363a586ed0dba080a023cf5305ae01c406c8ed9031a3d1402b89871eaa0e6c06080471e86092c33d83550daa16fc1868f5b085e12aa023c04701ae42dc69c431d81b23b640c68f4500ae261c7aa839b01820c748c9839d1eb63d742b98f430cf612b436a8364895b036476c80d71a8e0b4c0a18f4f09570cd47ab4365930e3d547a2839d1eba0e6c06083cf06ce0f4c2db80d91db2063406b8d470156029c1868739086e146c73785730dc23d0c31e8e810e2612b422f875b06c90c7606c80d700ae261c7aa839b01821bac38b84aa855b3d64156831d1ea61c5e7a2825104962cdc7ae431d930e3d541cd831d0dda19b47a289871eaa093c7a687171b7a44cc7a7831f222a0c846a3471781ae03646a38ed9027a42cc8578e08863b261c7aa80c1079e0da47a78c011e890ab64c38f551eb20e6c18e8dbd01ae03646a38f450e2e464c1568f5b1ea60c7c3a58f4e8e2f351c02889871eaa0e6c06086eb09571dac60590b2855b261c7aa839d23263d741568f5a863b261c7aa8f59073603040358b9b1cde014c0cb86c90d021bac38b83cf06ce0dbc1b58f4f1ea63ffc22f84ab08620c747ab4b9b930e3d547ac839b01822e6c76c80dd1a8e3d140288be30ed6302e8c88ebc9803464c18f8f5a97eb05047044be3930e3d5406086eb079e44541b7831f1e9d2f866a3802f130e508c7aa4b9b80d6261c7aa8f5907362e6c067805111fa351a5cdc9871eaa030437583cf06de3d3c18e8f570642050c6a34b378ae63d0a579c69d1cdd2a462b98f52930f037c07080a7130d2866859813d1ab238224c3ced91a8e234e859813d0d3a38223b8cc550c751d0e2f28d8e839b160c1239081011e0732158d163001e4fe2157cb37130e0abc50c8af30e86195c5cd86190566303c2c388d3051604241689083035e06f45fa8d930ee2404c9938be0855f286457987430c320ac415788d3226908ae11582428e871d0c4c348c78b0608c4a0e8ce9118e4b1437094388e872a445798a190e8608ac14d8be302de437a5f1ca91059d1d0e5488af3143200245488af31432234c5f1926301561d0a5f1c15304620a6a004c58322d208c42f980089523300457982b3181e0abc1508c0b14322a444698583046200242f885f30bca17ac285829d029a2f8c2c58579130e5044923815b02ae2fd43d6842b17c236cc84d8b9a97c72bcc27c82b3181e2a4430582a10c861db439391f097a3145c37e94a296bf1cbc138905887d70fac0f8482f9556007c55246d184ca0834004467d9eca3e1410a8d7885e314cc13291d282c320bc05b409d89ea4c5c17884ef091e0584368859d022a120c31c8b5f013a091480e82470f8e159c19680d904c2451433e81bb17a102762778483262e13d4178848f02c21b445af8fff0c72027408a8a1b203a159c8658e2b13b52d7e2ce8115143618e49b283452196037489f90090026005c12391fb06ca2ae46f18e2b1c0637f42308b5e8da34c5c2778483266a13d4247923105e204540b08a1b0c7216dc265901d048e159c19c831f21962ae46fd8df71bfe38047018cf51bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36448d845b00be4d74074409b833e017c8fc84b30136095c13383b7057a1dec0e2409b80be1ed42f685eb0b22463470384b300be4cfc074405f80be055404d81c111c1058e2b480c51ad1026e04d83ef28e5026e04d8155256a0b3a04dc1550966017c24180bd015602ec0b1947307560f64a6383b10136059a0b1c0bb0966017c24181c106c2059a0aac4b300be120c1cb815502c611e41b084830966017c1cb815502c611e48fc91650bc6194c08987b5225a48b42b9947301b6437a0aad1f90966415c1cb8155212e0ad47f341638bda10240b18652872f120c2c885e722c90e16a6090da86f34ecc9d3436d877246aa1b5d003058e4ada1b3d03922a60f043c6409185e613ec2a69447234e1c9c04843658c26116c8d64355a0964f621a9c26524650c7694e90c50ba10c3678f8f28813b13ac26f809d0ba10bee0f68a1485c32ae479542dd8c7617a414b42d5982a30746a28c30855b404424f4269948e298c53086c114b1092e011904925cd090e52b83c7152d08e690d92e6813750cc04d85ed096108a68b281f08407080400041cf889e3eea0e3c4591e0106d67018e15042234020c6c109120e3e2c52f4181811e090a0b5cd6b042a3dfa093d4851ad504164f1818114ba2c240938b8b28962e242a881ed02d6161c0828567030b3f84786416b94ba049c5c58b8909f606045848b8d02d647c4309872515861cc4159920513a1049e0c089e32856049c244894c824f060452e856516e2048c30a862d087e278c5be84a707fa2e44a1a90990b160612082cb8b020a0b3c1508a5d0c1e512c138827f0d761ac498c810115862534159926b172250d4559410594ba512c96f8001219a0604082862b16e2371c0918e7b1cda088468641059712060452e944b25be000416390cd171613ec9708127234a218c2b38b8d02d647c482087250b1604120c3c5831c9d061624f8ac283032e245c78039161105d60cf8f0682df12248bf416b97222e340f68b8b11a2512c52e4151a32234749dc847a81d305444e480e9138e270c4a181f1051e3cac3dd89c10f7a114c2ec81090c464acc793810702061d5c27f84fd0676520479283c7205905460a881f11392250c1478f27089626f20a8c0e91392115421f86230eae26ec43389bc81d303a44e44129a276044e25987b504ce194a079cb73089e2ec2072c69b24e24f32069cdf91c32086c67d40cf85c23bf47e440c180021e4c7ce40b59c863ae409a8fca80cf4e1c25f404780f2361201dd1b9053900de1cc836f008d00c6038839706d24002017c3bd017d00060178ed90002351c05a80311eaa0cec0008d47222a3d12000c0311eaa0cf40188f55005e3b6400084e51eb23d5c1998f4f067e0c9c7ad8f510cc21b4c36690a5219a382401b8f02800300bc76c8001214a3822005c115022203cc21240019eae00c47aa83331e9e00bc76c8001020204d42088e6f033a403445d8f8b0076125424481711d7a002c7a9807920f20cfc8d4945a80173d5c0058dbd06da2d045a1846116963d6480b8630807704040178ed91eae04d4737900d001646440c0400b80623d5401d8385005e3b640608177001500ee0188f55005e3b6406081751c1200ec6a381411eae0cec462403b819e00bc76c80c102de05d4704817700623d54000833300760cf419f8f8b1eae3d6c09a8e6f112e3d147a483f500ce0ec42dd8f5c819f00bc76c80c102ea38240188f5509da3d5c0a080d2818300c47aa802f1db200048678d470182071c2768f571e3205040678e088183433c6a3805100623d548a78f4f005e3b640c2819b0342067c0ce8ebd1eb23d34737806d026638246cb8f4506ce0de4066824f1ea60b541d086791b3500c601880c101a7433c6a340c181a60304018802f1db2000407281c709d212347ab8d9517e90396060802f1db2067c08982cb0391034e00080c1005e3b64069811301ca0712089c031219e00bc76c819d1cde03046a38f1902663824075c4550229039606980c1006200bc76c8c97037603946a380eb20e24d447048013026604a473740eb992e00c406080e521e634e2072d13f200e41fa069c031219e00bc76c80010182071c0ce8e6f0062325c6a381331c12365c8039070818300c40178ed902ea382406090cf0061033e021901e8183351c0998dc71cdd01fe1b5839e806300bc76c800100623d3c0928d4700fe02d67ab81411c1243ac78c4081a3b610aa03fc00100623d3c0928d4702d63d12033cfd7200a2e7a023c0c91a6a01fa018c0311a8e36f403386cf0062351c6de804700cf0dbc3378080808f3d146a3805106de00d4035802f1db21b5488a82211a72086c0238e090092019c05a8f5121d60ca478c40b59c1200bc76c82d307320c3c78d927f05f6183420684fb022643ac460816d1cde1ccc75e818f0cee4d1a033ce0900a2039407680ef1cde3c6475e818f0cee0ca47a882d307320c3c93f82fb0c1a02d46069346808f00bc76c81331cde4b8409340319b7a011c01f88db06820cb47ab91831ea100be00080311a8e00bc73781310ece3822023c001201100be0188d470002011c704813f1eae447419b8f4f025e3d6419e832b1eaa203406984d1005e433c6de40478062351c0008066806301840d7813d1c1221dc859402f86de4f8c89940018002351c0178f571e32050470480a70d39) (ReplayFast.packedGroup 6 0x201c80186310bd617bc34a805f14590d66802854b04d20bb402583c50e5e1adc0f69318860706fc31885eb0bde1a5480183030ffe28a402f899c8607012c18183e505da511c3928fdf06b10c0e025869501d6400c546804b09f60f9417690050a96144c8018a7304d21a5419c8331079a0c0c2118a8486071c9c3a0872d0dfa16dc46b8a670606295c121935f0b890f9602582690c6217b480181bf07ca29cc54684fb23e21cb437e8423150a235c53384250926243a211d083121d0f9602581bf0846164413486310bda0f922c8c48d0095108e2468a6c87cb241c841925714fe456c52f43598ede47120dfc3e5009718c42f585ef0d2a400c0258803133e28ac02fc1bf2855012e02586310bd617bc34a900300be22cc504942b02aa06fe2b8939f22ce43d48b4405f837e40142a581ed04d220e43b6805f0892012c31885ef0d2a400c5e289f528560d6482683130912257a1acc2a122d22b4202fcf2725c209a4711804900be18c42f69258837f017c02582690c621a548018beb1776300c25081bf1f56405c1c6915b172506fe5dd844917d5017e802856700be09a434a8a1705da283c4cf8271037d017e2fc805f06b24c54a4d941702290d6602f900506720d6486b812b0d890d6602582690d2a400c3c7835880bf18c48bc804b0bd6400c02f942b090a124c926831105a241b41654359897e0c4c712405f8d2a012c134900301760c1c211877906b2017c98e4423897e0c4ca1584231c49012e2c88d410c6217b42c887a7237e420c0258111004e2174245869528c6082469c409d8bf24aa42c3809d05a1164684186950b2225448418269200a152c31886950bae420c4af83f911e236344a087d30819175e34a897c8b23420c34a891e881b0bcc9e4841684d309a4206869519c62024134840d0d2a16440848b468b2309a4206869519c6420c2c890052006159c0848b9d173204141e384a108923e8c8e88faa84d340142b381010c6217b42068695200646fc3bc831321f64fac2c8826912ea25044b58985078e171e1fe84328b23103431881010bda1a540848b7527d6257a220c20111a1103613483e58402026e34a809a85f322ac5de4269821209a417c88fe84d30f9417c93530b221a542fc90830212296453181050892297c13487b1282e10821f2c2f90d2a042453042f9820218c42f6869527d6242431885ed02021de487d91bf08524fac20693530b2217f4802890505da400c080890b0a960be4524844107ca293a17cc58d078e0be439f4591a006243c8018631020217b49f5810914cd1106250849914ce1de453e42bd888210342fc82bd0bae16ec2ec85c7282e164215ec2bd0bb340dc4ce42bda07a0af4a5f8441081a176497091a50bc2159c43145e1a19e00fc8ea45d9a07a42c415e90cf016d175e81b8a888b8f3474220840d0dbe045491c8ddd0246241a2ddc44124be40dc37b861d149d164608a92391c79158668d8d7d086e35c22a6c49912e1118e382837908c6178228cc54d0ab21464a46454d8a9a2a1c0918bba8a9b153c2a98a870a33048c5e145098bf23fa2276c4ed252a355a276c83b108d0e2e27e838b09da04d442144fd98a6507c10d82151be902861d980a10689006e6d5813b003513b61c5929489d335446b144df835e384c098813d1cee35348c8912a896721547738e8b0262386a258c4b109663b5c10e8ede8967084c1078ee889633b3476582171da9054653f81ed0962156c2a88a8302a22a02258c905095b17e4255810514d604248f586fb0eee1cac6e68a4c8957266c4058904891b07b43d8443388924982063cdc301aa031c676442ba01241bc953828a8017002c216409d89d202720a7c605029d104696f910485ff1df417f439f81760e7a204c0f702550f6603b920c87ab018471643d1a8d653421e7c5550e510e868db932e85571424155439f817a522a01bc035006d07de27d82f303ed0e5e11885e91ee2171a16fc17326b90af696f820d11010ae616392071a4e353409f813919ee42bc68642918d96231a13ec1331d5d066e1af93311b9209f20b1ce8f1ab604cc70e415595c2066c0b18ae5284a0554941810483372b84148815582aa2b9c830819a852304142228acc837f156c0f68519240609ea0b1c1bf02a2058c0df42899c4218ac71c41bf95ce0696551803915c1066e0b18ae5144e2b8c30784fb0402066c0918acc833750948f8816785061ae43924163944e2b8c5708567159a048c1008551154626c43e594bf10ea39ea0aac039154505462b082de825304247b6928c822752446ec40eb8402026e1e6800080bf05b4168405980b212cc027405980be026c22d805880bf017c144809b28e603ac02c8483067a054434240eb8136016407581130bc6184c02f84b3090642ac8b280e88227026ca3991f9022604a46c88fe68253026ca3981130966194c8fc8129034a3f9a094c5e70f6a12cc241847d0ad6504204dd1f90966120c04d8155037e05b42c8847d0bda044c2eb812882ab120c259809b1b7e017c0aa8da10fc617b44504155890612cc0aa85ed08f216440b184ef0d5a0ae432a857325e5058e075809a82ab026c14881148137017c7fa91f90966026c32986550bda16440cd94c1013612cc32985ed0b22464495b805f01ba0a240b140d9a196027c91c409b80be12cc241809b0ce2)) (q (ReplayFast.packedGroup 6 0x1b5c3e6872d0dfa1c8497381050892136a311ce3324724b4c61c8d1519c50e1e2c4942b030a034c31685db0c2a0d341c3830524cd06162c48185219e091a30ec1ed1129130600482cf02c20db491b41858f1e00940bf88090b1206142fc937f0986104668e88e4836b22d41204185801217e40c2861317f64db4260933f109a16b40728160830b012c0c2861d082207b43168895036a35bc2b293750411061691c843525a607b40c2862d0f6622ac2b28ce2830b10d4313861519c608042a8818511a230e2208c615082118760048e0109fb1114224810485cf17e430982e689570ee489285650e7905fe012817e87ab045486790a5128d05fe4048114804b20240124145a19e4294850946102fd00962488fbd0d0621dc0809061004a2d94104814500122d94104844903e202da1bbc12307aa346a0a2c1f1001241d425593190d6a1a2c1bb8123028e00241bb812309fa0512276cd1f0286396226fc4df1db912b62b3834c86cf3a2c0f4820f28f208fa17cc1f11bba38040918420812f1bc41054009a5120be400480971202080430e92e102564b7c39d84ed095a0d9a276c2f90012025c48082010c3a4b8409592df0e7613b230ec1e900c22404100842312b9175e0998e66812f002404b895e8847154497140978012025c480895d0aa223a42eb90b112c1009608a803d0049025e0048097041a082496f820b002a02a42114097a19e002404b873b03e24b842ed804503e604ac0ed81dd0c3a25ec472461d809604ac2fc86830f1e102c43185d98c4e17da04bd0cf0012176404b861d0d06010c012461d80120e0e08a8288812f433c2fc812b025a004c01480a70176025c18c85891f7a4a941c183448bb352fc86780090bb248c441a45d9a19e00241448ce11bd517160f689d489fb04ec72d82151cb913b67098dd5027633da1c5c4ed0716085402a8d050cee33f2208c4fd041a0824105841121c60054a2b4593a4ce091a2aac20d22be430a294c2b71fcd12b60a08846886b042447f4423812e438c04c43cf8966083c6f38e010272374a1c5ce0b19ee384c7088e0f1c2a04ec2668dd5124246442308de486cf353409f81351a4e371c68642f98012257a15cc1ed05e609ec35986b50e562f42144c38b016d088e28285311ffe15d20e7ca8f17fe2e640f6810916be2daa02fc3c722ae136a004c009039e017c2a58565177607b4111827f90122d52111d42b119a12242498bb317524f2c5ba405f839e002431692a70bde17ac30a888b00be2b420e7c009039e15944fa41cf801218b430a89f4831b07b44f94009857200244fb899713e603ce2aa85d680c70efc2a34009809600248678063254e03cc0c6936b0b060f120c6c2c7030605ec849920081e718b42f785ed254e23f428d90cf08220ae43b390a501564dac83780df0dc240e49dd84350b063efc211931506323d8436b85550fbe16e42c681391d71018e28d804b0012433c20882b90a96189c19f832d241203cc031818d02021d9c13f936b054239320c6c2b90a96018c81c83391f1606342eb8a59021209fa0c6c339219e063452f949f040238447b28135027e39d48348eda831b073c1008a4f14fe063422783c70511073e0848e11000638348a38e0a82f307b4531860f04e208040e740a1a70647ca004c1790096189c2a582b901e6181c031858d001229b413f81ed0b8604041b384ad093a29a4084877914b1002602582b902f2152c31380f300c618f428d85f91c9a175c11182a1110a13e45679417119a017c004831126ba09cc13a945b014109fe2c686070bf229b40f6883906ce12b43a087771a7a2922111c2b900c6163430385f90bae505c5a98367079d018e3038a6f112222345de82f904e2080427d81ed07ee171441c86a10d3e1aec3998063044609fc1418529049e06542c9865c8b8b040408493eb16ed03ce15c80f314de2ef43078271040207b40e7c5c518d503ce2fc858324de073c2eb8bc1174e1b7c7df941116a603cc5b98bb122c2042495745d7840209c430784fb03da47c42e2c7250e5e1ae435186b7050608942c8c1332631073e2fc8a6d14e607b436f8fbf282212b452481cf14b10f3e1e78bb082f3160c0bc4423979229cc5bd8bb90aaa08042278f6a82f317e487b8fbf282e146ca5f817925460c0e2ed8f01069905e60bc817711c90ae628d903b0ace17ac3c886390912123c7f0901707ca0c0ca5f83c5057205e443142b98096146c31c8fe1078a1f2ca5f91dd091e124c9008573062236140db82cf10fe092498a869b02aa279c2118521057208846f844239df6133c0a18d80878b433c87882468607146c2b3903b0c260f943c8848f0912405c31c8fe109260c0c47e83c487cb0fc487243c5a1e21d9c1e288af01e615440f68f40878b22542a881ed1e7e381409a8e6a86071e4431c851b0ace3f84134c1f10a8d06fe02582c7016e4b848d2908b11c9034e867809b848e00fc933404ba6a606fc181804b04d218c42f785ed2006034c04d8201152e29bc71183c5022a420c54184a1145a3eac21a9016878b1e9c1c68e3e81a74d4c18181bf009609a431885ed0d2a0f1484187a7022a034c1018a6f088a298a069c20925be082c00a80a92012034a1e2c0eb14de11245414359a5c246920dfd0050ace06fc1ac830315110d66181835926a62684181835926a6) (ReplayFast.packedGroup 6 0x33e03183390082002c00484931126033a03ec42120ea11241bb40638082002c249804b0c5a106c2f785eb0c2a12bc9f58e2900c6433c09290a50602028c9b591e3077e47a4215829303cd018e004802500160104316861508364fac08085fd0a8e018c0fc88b50aaa365c11f8e41131e09c498c86af0d7243ba020c00b092619ba005c04100fa433c01f92670e76002c2138339083501f6020804b0bf201f402680d30c4e07c40f981db03ba17dc20e916481a70104316861525be1cec970812b10c501f6012803300821f5c944834d0e764b842b3812b11ca406c18c87b880830104069807d03a600cc0bf842d10ae10a431c93b902220a2447286f12512082a088c0330012433c19f832d2382044479c8f351e7a36e48c18f3082ff010403e800910ee33845b28229219e1d9c01e90a5015202ac06f800b2512081418c8639048e4b2c0bf80e51d9e10bc76942298452002443b807d03a6034c692823d03da00cc44a8d67089225ca11ecb651a7d08a65b28ce1001221dc01986f120360814944831902c104464ad84a10a990106020804b297e04441148627251200cc2fc874d0416107c37888e4845300cc3168615240e52cc10541e589b6185429b862c822352fc02080090a8e033e18f81608083034c03e81d30066002486788fd06420ccc19c8041024a4a241f2841b201602a410584b1059e0a840bf82470c72109c080811103ca033c439821d117d0796019815103da2fc45f68e4d17d50446258807d00660024072811102a24c6413886af0d7241120bfc07d0066002496580e5022205440918e69085e398a088c4cf06b9034e03e80090bf24a9c309933f26da2fec6b780d302c20ce403e80090c262fec953933f1ade17e49b680d302c2044431c842d007a002a088d2a700fa00243098bfb267e35bc2fc936d01a60584867824711c103964578e67086e3cca069c36d0a62039203ec03300fa121425f8111070e034a088c03300fa12149bf90f10bf218e42618d1d0e762392069c5f900fa18e4019848526fe130c9b784bf202e347493c82cf23e6404c91b84c1076a0f140f2407d806601f4200936f097e17b4316811125d608140698b6508590446019807d080212fc2f6862d26fe100c2fc8229001212ac68e80d302c21d9c21640d38012347419c831f070e058203ec0091a3a00cc714842719c204445b2942b2292109c94484ab041205843b3881b254e4eea019c009250e00cc247848b022a01f403088fd01a605fc953884d065a08f40f6923912fa212c4834383886a338c10081231cee39cc7388da7230639d211ec115081105fe01980d3001201f447e90cf00c2122c247811509064a1c012817f09ba4fcc0929009002e4494409840903da045491c8e2b127d05fe019863901a6002403e88fd219e0184245848f022a4a1c0bf832d048e16220bfc03301a6002403e88fd00c2122c2478115250e05fc05c81bb041613d41e083ed064e20ac3118409016b084c91c8ce30fde154405a42139a46084c709842f13b905fe31685eb006618e403e8483004a05fc1f683db07de402400880171fce36749e94185a2220a620bfc62d0bd600cc31c804b00fa120c01284f5058e070c80580a1024a501400b8ddb0dcd034e03e80330c72034c0f8407d8066122c943802500fa184c0c2817f0bb6476c78092b7290651a42948344830b01f43098bfb250e2134019848b091e0e0a03ec0330916123c08a81850822061403e9287001213d4167886f240e05841928546830b01f401984830916123c943804b0bf2070c27581850412457c26d81e31a261764a0241859b8e0e0a03ec04b0066122c2478483250e00940bf807d058e070c275830325be07a408a85f90c4e159c48985db25c2476c780802d0256367c02291fb068a39146da869b030a48e421a8ce325a6110461c41859c560e2a03ec07d059d05fe24584dd0bb63c04255834480fb00cc245848f022a21bc472403382fe0614335850925c200cc8d288e48067061427884f700fa012c28491db07de0b3c91b81ad218a4a1c96f85f9004a08f4335838d13da00ca284c66b0a120614004817f250e0efc0b0466b8a12061427b83ef001205fc94385f900c2433ca3190f1067e19ac8a091650b134b2c2044509830a13dc0bf8589064e0c6c014801705ca496447241858a120612337d42b03e1162694385888a130704004817f250e518c6708b650e7608240b08547095630820c2c17f250e061426d85090b1312ac18c83db09dd142600b85db20160a2226dc20b017a1afa0c2c5f922ca0612264cdd7041e3752204d235086a338c91c8201084506160dd81c1001205fc0f8840925960612204c17f250e501c20489d7109a0a22204c17f250e501c335877913ae4c4c2648289017a082a1ebc1a11e0d0e1e944884c804b142401241859e2a48d20bfcdc71a3a13c2012c18503e24a240c2880902fe009400484fd070e3c5470d820f1c26155472043879e2a380218ad3b9081217da0c2c17f0b1250ac0c280d30f1e2024012804b0bf20e1c31385651226176c8ed92e103e604ac8cc8045062a19bc1a283d709b61a9426188e489b70e1c2b2818528561e3c2fc80250096189c48992e1233207cc022866f02564ba40bf858901a607a440484da8cdf0c94a1f44db801212fc1a283c111ca06bc31188950626))) (q (q (ReplayFast.packedGroup 6 0xba201dc44d2536056c1ec803a81a7314462685bd18ad02c60259262815f386474181331aa501de03b8079015e02c446c40cf814607ca064d0bb048d02de49b80b5813e24c2051c02b0b06142c11780648143161c4d7409b83e6091203ec0790ba901962bb92d70af5018e77d893d09d9017e05380a901464e845b3404b836e0b3a01acc4f0c7500be0bb82d0804b0684017401ba7ee2a645e54009a5120022005c1d7273100260058033001217e400d90cf11fa13f402f92a70c2621341968025022a223c3b390a501e20f5493c8e49091200849bf8e4101c90096004801b00be4a9c196833f06722134019800b09fa23f4867802500960e0c0018ddd1c72384c7178e31176e01ac0908123023e03241b7803507320b4c52881fb03fe1d4a025c04b0036017c019806300ca0b1c06e81b720820284a6040658c26433c92e817b26fe069c80493d10efe004c86340638012006c02f92a7065a0cfc19c884d0c2600cc00584fd11fa433c9b692b706d6431c26f84b3041e4b84072405f80be0024019800b09fa006c47e90cf004a018c3b39009024a43c400a80170412019425591d100fa0f5c1c183cf1c2501f600480250066002c02f801b09fa018c804806523a2005c25593290a9602dc25f849721e21d9c867806124ba413c0d7802109ae1c744c786890295019600d8063201200541048017001200cc00584fd21e204943b3805f11fa0094457806500fa026c19683b30d3618b42dc85ed284e1b5a04dc009004a00cc00d88fd001613f402f8063024a402400a820921e222bc3b3801700ca01f4867932901ca152c05b84a105f60d9c091843704863eda03ec327067e18b45fb85ed284e21cc3c44065915e23f40328327067e516c072882b0169019645788fd219e01f434d806480fb22bc07283831c6210dc264406591fa433c19683b30c5a16e42f6807d0dad018e019801b0016433c05480ab01be019406e93bb0416018c04d80cf001200cc00584fd003623f486780250bb63c0418c83430706152c95880b6819f499c0c1409ba5c2223a031c0a9041600cc00493bb0156006c00584fd11fa22bc0319315022a223c18c91770c3a0392031c0a904160024019800b09fa4eec457805f0dc2006c06e80df11fa433c0318321067203942dc82130dae497461c40638152082c0048033001613f49dd88af00be1b8400d80dd01be02ac47e90cf00c60cb41d983190b720b9436b925d00fb11e461c863901360be2031c0090066002c27e88af003623f4867802506860394259854b041e02dc76e84d11ec9017e2bf801b00be152c95383e5201200541048017001200cc00584fd219e018c85888fd0ece0be42fc85cd064e01f42a8923924de12fc44a8fb880fb006c804801504120024019800b09fa433c03190b111fa1d9c17c805f0a964a9c2fc8ce324de12fc18988ae80bf0024019800b09fa006c47e805f0246159c759405f8036018c2b3805e80c717840f8405f801200cc00584fd0036433c85884211e7d010630882712201006e00480410a96033c02f807d00960024019800b004a006c020854b016e033c02f84fd09f607b4031862702f247c4392872d0e5e1c9c7ef87210d6e4ebc0698aaf148e2d342aa812304022fec73b40d3801200cc00584fd078e45840118d7914ce04f498c405f819e012c00480250066002c00d80410a9602dc03186270bf213f402f8a5f168a2e540918201078e3ab407c8f6480bf012c00480250066002c00d80410a9602dc31382bd092e128402f8aed26da301a02fc0090066002c97386f70e361bec331804b004a01042a580b7057a128427e862700be2bc475a8ab680bf0024019800b25ce1bdc38d804b004a01042a580b7057a128424b84fd0c4e15549b681bf00be2da2067c04b00120094019800b003601042a580b70c4e073c0678b930b76125c2508aeb26da300a067c009004a00cc005801b0082152c05b81cf00c613f40678b47158a0f1c2aa867c819f07b41fc8109245610341388a50816f04141fc80b717d62d8c0f68109081902de306807d14fe4b9c1388123040252ea03ed3330e5a1bf497340638082006c2a5803300160094004945b04164ed40968063020a13f497386fb0e5601f45f58f0916c501f6999906514fd018e012803300364ed4096800b00c64b848d2807d294e239203ec00908920ebc031800b25c2469400480250066006c9da812d28b6082c0208325108e1582031c009004a00cc00d93b5025a516c1058041064a0582020c01b001600cc01280410606151a020c1e50416516c1a5401b8016009400d90d70ace04aca18806300560102031c0250016006c2b390d7286204ac184801500830824431401b8036002c2b3834d06924c540f28862803704ac01484ac8017002c03192570bda40ec005806324ae17b4316800908063e2c087807d201601042498893004a00cc94480cf02c20c9405b838d1b3e365c1fb8449003605445b188ab16c1033e0f291cb041501f6944800b00c63e2c08787630fe6495c02080090926224c01983bf285626540a2807d1a49018e031804b019e07e4313854b05da010400580090926224c01985f925120c7c8af83bf109a1554104820b03c602f43a693b12852107c06981ed112a09e471940d3a46a034c228869f02aa089422485d681a7225457084491e79) (ReplayFast.packedGroup 6 0x5d630d932b296a007c143817482e705cc4df417594ee080c5eb41738a062c9a019c14902e600cc0ba8b231542491c0f490910f9e2c920bcc0a90156479a0bac17500722b620bac5b705664e0c036403382e605240198175114e16dc56f806d856601b43e7829082eb05240198b2882e726fc0a48033140600e44ff4167941a0012020c61317f617e43bb8175022a04246f0403382ce010422d803306c90106309804116420414004843f174a29d40aa861102464db424b8238808301045b78109089e29a4138922b174d010603884490c264b9c37a86b902e605d4253804126da1dfc15981a1059d0106512804115b505d600485650c5621347be8001297a28920b9c109147209c49158b2282cf116400485f9125a1fec4df414982e62fa40b38a7d04e205cc5f4843f08b611645d78bd5170e497c30881230212219c37f86870d761adc0a482d9050505ce5ee80391655059e0048b2a82c315cc17e4151833a341a0a7c2d1242e053c0a887f70c66037480490cd05960f1411f81750c72424c83e4151a19e485c0a7c3cd1189052e30b8613055e17ac1438203116a21d470341458c26186208fcfb10a423e62038cac116fe01c45c28039160d01c65bf81ed0ab617e452d8271028a04145838b6f0c22048c4a58777023e052c5c086150aca01c42828b87097e0c549828eb682971f341008166828b116c0048b06823f17cc4f080db93fa491a038d36d1d521dfa037c3af29b101b6159935d04624bcca0e80890536069ca60406b846216a2034c551266500ee034803b007201bc036806b0076036c465909d0a9601c4978846c81b700ec3fe860500de15fc0358069102e1d246ef8865110627ec6b64071a656534a037c06f0076047c034406f807601ac8fb806f007501b601d806d00df181430187f080db00ec036806b23ed01b601d80690072230c037806880d701a4035814500da01be0378039007501be40b87a3081e036a036c7570e1a00ec0368071029600e4037889a829715fc7df803b00721e8a0a2c03b023f00e4461406b80d200ec01c811f00d61c8c40b80f185664d741188665053605cc16e406b8eae047c01d80390eaa3f7c372807100d61ff44658605102e08c43d1814505424d740788095115a456442941458c8647142c5903108d9047e01d80390fa101a63de883700761f943028069108201b4038809f0ab2187c3ab870d101e05bc418846b07fa20b2034c0690f7a047c1358848823f18f4034878b091e45941cb880e80d300ec0028836807701a401d878a81f31f9c28140698076211401d811f0f7a203c9ae8069101d01be8a6886480d301bc07c8089011e01a4092d189046209d414d82bb070901be04a806f0b0e195c40a8849104620dc036807100d6049444c8105229a0bcc41e4125906201b4038806b23021c44374837505e6209a037c09502962104037883300e201ac09286e3028901be07c8089011e20cc034806d00de46242c18925046217cc13a87a90fd23afc14d823320263aec2688ec0829705bc4074145a2b2208a092c8310e1601b40389181155903e60b9942a807700ec07c812188b6002208fc40f0fa903e63d5803b00d203e43ed94130bca2074088d39f021f160c118869281f300ec40e87db01e3504c2f49168807703c401d80f9114a103c08788711f7e1eaa07cc0f9021e0024038845910b20de43f5410f80e201b48a6870f0df247ba07cc87901f2217c3ce840f1f7d03e6004843f0bf201c4035810925ce1bec37f86e90d1a1fd43ce8123206e1ddc0a3837310a103c601d88b7113221f4004843f00da055407887f90c264db424b934c81e322f43fc887d001210fc03684a9269900ee01d80f10bf203e4207926f0f421ebc3cd93930f0103e62fc80f9081e37b207cc40f24de1e52078c7ab00d2207494d815b0fb608c492391891a3201148dc40db82b61224034806d00e201ac037863b264e17a46348c6d18760ed40c2857301b6174201dc03b01e2207415984750f56056c94b856d053615cc32840f1881e17e49378ded0f021e543c3861326da125c81b879a807722dc3d085f9081e49ba011d1dd00ed001601c803b000a008c00f937b0eae03e408789b901e226ea087c70d003e027c01c810f153605bc08f8afc821f1c3404f803901e22a740b7811f160d03e601d8023003e00e457f80f1020900ee011844b00724dec3aa86b90eae1c34011809f0076270451d8123029e0a840aa8ce90ade08c41a78b2101f20ff49b4403b8eaa1c0404f80230072043c01d811113224e9c4df4111813e00e401d87570e1a1d54011811f022228e208fd3bf01ca3f42088c09f0c3600e41468493112608c435c802326f203e40918e7d04e2053c14182a104aa0754674941d0d521b1c2c586c31d2e437425182a8821f027c01c880b134d008e01c809f137a008c58a816f153d008e01c801f15f6117c0118005160a3f14956937a804700e458b8a37137a3fe43aa8fdf153e008c3e18b1e804700e404f801f137a2c5c57d85fb0926114c51b8ff90ebe1c849bc8a9f004606c40d9875d0cc609c43aa8829105a1f3c8818b1b163a13ec2a7887b212211a469e865b05ea0bbc0f5849b0b1e0ffc3a9402380464aa458e40f985360a74150826f208900ee9c0803a81e3180c29d844320b903960a6834f1249037e24481cd28ca)) (q (ReplayFast.packedGroup 6 0x273c4c9850f27cd05c698689c3107e27120b1c16304d602fa0b1c0bf00b218f401981630c264d5c30b82af01be17f42f1810925ce111437a8fe902e22a2c54a841914a905c638086b904e24d1409182830a4610f20b1c613017e01649ab8617055e29c44558bbe828b00444dd40df817e0164309861701be0abc9ab8a6511562e5a06fc01101b502fe05f801101b6037c05f8005028a058c0088b23126215b4552416387f600442fe86210eae1bdc386841302c62c0458c849921fe3f420b1c0111659051605f80110b02051400280df0bfa058c31087570ebe1bdc3868721264a104c1768171163247f44984171817e00140088b2282c702fc00880051659052e02d9376828b17ac2f68d8f0c8e45ba085c5eb0bde45a43249166817f184c08581451516284c05f814a828b184c577410b8216184c30b82af11564d5c0a2856d12aa0fe44b141458c26185c15788ab028a0fe456441458c262b52085c6130c2e0abc27d80df0bc629945388551234e29543bb890c81bf184c40040bf85660512059cb431695022e0f781331aba058a02dc05b0c2e169c32882c72392016c30b85a70ca20b1c1598011011606f4491408b8c2e169c32882b324a6013c18b928080b7016c04582cb0566481c00882af040628ba04dc1f105c1022e145805b8012184c47d805b05664e0c7be884d0ca2362ca60862b00da0374134407f84fa35ea02dc05b0b5e23ec00491f32982423c06e807f0c56022c43a8546811716bc47d85ad228a07c42ed92e10b0603240e3827705ce0d1a03fc8fb00b647cca6081bd01ba16bc847861310ea16b48a2859b00121fdc3d2833517f6116408a8d39000207c497085830f8e1da416585730c9a01fc9af821519cd01fe7bb8f7b1b823dd47618f731d0610dc03f405b801217e4820933f23e6213415a82c709c6446c3fb8b670f4a0d0419a8d1d08b2016c9c7901b1a7200040f892e12316469467580af26be093410a8d611ad6357c09382d70745016e004904123e64cfc15a911b16ce0b1c3fb84591a3a0d043d2884d11f602fc0de81150002016c10a80ae80b7045467d812719c5004612a8011036e0adc16040118022095430d805b092a1c1c8e3828b0529016e2cb801184aa016c04585830f7e0ad400885e30bd612bc32494170aea367483c80170112499ca3740118f7e0acc0458255073e004424a84c5037a074a008c2550b06022c3df82b3073e016c30d80a30216004404d408b8f7e022c01c82550c363e540de82c70b0647947df9237298246dc1ca80b31b8e11740bb81711ef23a547638daf1f5e3f1c029818f04a20752059c0ab22ca53042f185e50c9e0ed40c34095a5c20032045c25500b6186c8fa81c1011602cc04a9057096e49e494982ce812b186c12a808b01661d840e091f500b6138493c8179012a194c1cf86a4812b095404587610c3602cc02d81c124f248fc0478095091e178c0e7800c81670adc764408b84aa47d402d85970166037c15a82b307d24c6c82b808b28d9037e30d8ec904a902ce15b804a80b700e4122891d0912016c25e84bb01be02cc0e9c58323c212bca6092370ca102ce02d80b30b2d037e02d80b301be160c2cb40df80b606f405982cf0c9a122402c926f0bca15d436394210b2d02ce24484bd0976016405987070b5e074c831926280b7091412a825d014e016c12a825d0b2e06f42c180890192037a12ec25d1b6248dc35286550bda445ca60425d86c2192c88f425580722474122c2b30f7d090e004944083ff0cbca2041fb83f6417c0ff423fa58e1e620b0c5cb02c108f61578201148508d674f824684672c6c5dd8233001208d422c8b74846b257c1198109037e09fa119c2af00722eea117c2a122d1076e06a839b03b5059e24e8d1481b72c2c1128b1102ce2c4c1178b0d0a0a027c00f89bb153a05bc06d422f845e2c3c2ac8a350c0a187c3ae8737143d059e1128b11161608bc5878559146a181430f8755000a01647e282710cb626ec27d8167161908961198b0d0aca4f6c1198b0d250e2c4c51a8271020a2c1411284151252122454e82a102b64fa4339829b0bea09d411a917b278e4eec5e74233961628d411780f3161d08be58581ed045e2c342a88a35045e2c3427d85150e4a1ae439889bb0c1e410c81282a10f822a72117ca9d1b1226ea114c61102461ae43809045275a10ea112cb0504e22c1c1bc8463069e13e44dd83111539084e24c843283ff45cc2e741fb8b465034893403b807641ea0fcc03b0c8107ae01d865e81a300ec06841e7807609720f2c03b0ea5078e01d868083c300ec85a41dd80761b220edc03b0cfd075601d865c83a70ef43268356839f139c879919a839b44e4809858481671d0c05941bf85e607b415c85dd0bbe145c988841683674b7c0da41b1840e08340f092ce834340a4157418584c60b220c1c5510a4d05fe24e84a914d505d631e803282e7115c004404180120a12019c149006605cc0ba8be50082116c0bf404180822f620bfc009164d01060bf8bdf09f62c9c004843f08b215445d58b83234e29e45ae8123008105fe2b284a682eb0524019817326962f6c0ba934b0afe16841578a7b26ae22aa0bad34b165215fc88c8f931f7e23aa0b9c17502e600e44b48039174e4bd45bf865713fd05d60b98add114601b45004173954205cc0ba801f17b1) (q (ReplayFast.packedGroup 6 0x1bac12781dc81eb013400586350ba24e2407a81e923b607c4178811902e2062c0ca859b031906562fc8962831b18d42e8859d0bca49f42f185e90bf2179c91e8bad1e224e2c6c28573281d062e2c585e90bf6007c0c58bc11fc608bc567418ba1221664119411980164e2431a85d101ea176c09982f1023205c66198cb3042a328a08cc437023104ce1dd90f8823332b46158215193903d6026800b0c6a17442c593890bf217ec07a80e10a6608343e4824102322ae400f82fb0cd210dc656821b185504666468437190d03d600593890ac6002c9c48053009a18d42e880e1041a1f2412083df066a063460e8c89191a31fc63e8c87190a46740cb839b0cf61b5493f40c7a33a0354611404d8c6e10fc277801d8bf217ec400400b809a0464005801d01c205c486c92e10a3617e42fd8051233a088410a8c9f194a00046498359051e312c0a0813d026632846378c59066a0ca4163812f1936327464c8ca30732032c0cc92ba809b002c00e85f901ea076485c81f3009a01240638caf184632546208cab189a467413e913306de32d44ab8cad02820ca465840c781ea07640f98049009a42e408c800b003a17e4063818b0442085464f8c3f1936312c652913306de19d44ab86f3193a05043a785310652336a0c5c01d01ea42e406381d903e6013408c800b0bf230bc60f8c13185209f4899836f186a19d44ab86f318561d3c2988c3681eb002c070c0e1031603d460e418b84363482070cc2301c231fa08cc00b0bf215a40628c35196a0854652400b8bf2002c2b480c5041a30d465a827f01db18d40eb825e801705c4076801d0232002c0f8818b186a30bc60e8533186e16f40f68a1083170464005817103e217e410d81d2823305c40768537186a086c13c8c8e801705c4076851b003a179431a800b186a14cc61b818b04b20464123418b985e16f41288c2b01aa30a4065826d0db1002e0b8800b043609e4643400b82e203b400e800b0a660d1c12c827e801705c428d801d031606540da8ccd01961b4c3369133043631240058c90836b05c42de821b028a320465c800b006e310a0cac5f9051632f20c5c63504b206d20b8c145194d04661be857481db051465382210c6a087413b8c1c806b17942fd8635003e1b4470b401d81da00d400e8221043e31fa076c01d184600d410e8c1c81a3269c01c89b2818717942f185f90a7e031200ec01d06760a4200ec5e50c6a034401a83df018600d400e80ed18fe03d610a8c7a81db086c070c2111929007601a801d01860a2407081df20ed038613183310c6a09040ea81430c6e17e431a821b18e2067c8a28ab902e203a2068c3ab076215d2061c035183a308c6908035183a17e431a80c307c2309445a824104ba0a1a061c035183a0954618401d803a030c19d8c3481870074061833b0551030e00e80350676323a00ec035003a075201dc199074a05e4330401d851a0a5428d85e3056200746118c35184e30ac198805718520b4c1078c1f0a66194461b83a7061e1b5401d8c33033218fc12a84cb0a5d00ee611803b01a2306c272825480770ebc01a86370bf618d40c581950322306c60b8c1901c23fec27280f508ee0fd416a811907210076146801d043632b200ec01d06620aa200ec295051a0ac41a4801d043632aa00ec51b043632a41088c950a6632dc0a18c710076030c00e8c4d1a8a089c272842f196500ee12d803b032a050462d8c4d01da434a158cc31043632c2146c035064a0a32061c0cd0186310214ac035052a0a32154c21b19690a562fc8568852300d4146cc35051332d413fc21b191d09f610c8217184509e631a827783ae22d412fd30b03e100d62fc828b0069032602685fb0c6a07c42ed81f306120e040644035994e309412f8cc3067632fc01a8269842a000201ac6370c6a39fc0a0803484bf0884653425d8b2e2ae212ac5f90bf634dc0f691b7177d09162fd81150c6e17e431a8245051600d2122c5fb0bf203620fbc28b0d0907562fc81d3851632020abc5f9051e31cc677813d02ae1a746dd41cf8a8a03120c3c5f9030d063e2f485f919823aa40b14187975a001444a41798db6078a0b8c3d10019055e0ab8c5c82c72aac0028aa482af371461241458bf20a2a075c51b01d5027600485f9013904961868f2c821f043c282939e813b02743159218803f007c06f410b84e64f0a00fc10b003e01cc008861b01d101ce9ae80730112023c092815702a60e1200fc01f000a0044552410b8022007c002857f017e166c2e7854b1b16042c694825f1b9e180430f875f0e42193c5b383c1092e46dc26a8154821703e4008801f000a270a07cc16f01f1007e05f80df0216007c0a2848f22ca0044506861b051a167a0a2c48f22ca0044506861b051a2fec28c8c5c803f042c0a2816302e2156400889bd156a007c4dc41718022271a0b1c0111385042e05f916b00b2166c2bf83e70c9e521c25c83f30561037e04f8011126102fe05f85e31fd2058c00880df017e016430b85fd0c7a05c4221803304660fec08589c30a9e28dc57d827103ed042e0b180df02e2110c05f85e30216504c04f8ace82e3058c00880bf0bc605c40859413013e2a920b8c1630022270c05f816302e2178c873809e82e3058c00880df017e016430b85fd02e200444e186210eae1bdc0bc85590a224ff20bccdad23da) (ReplayFast.packedGroup 6 0x4e2c1d9851b0b290076007830b00624d3c00e8cdb18c6335c66c8035886e1474119401d8bf217ec22e800b06160cdc0078031269e18d42e886370bf217ec27980dd006a4294062801d078a3c543b84035801e331462e8cc1197a330c65c8ca704a2065c06a81ea8063002c1a0854b00ae003c31a85d10bc6193c00586370bf217ec66d8cb118c613bc66b8cd304a20ea40cb84370b7a03540f08bbd178e500c5bb8bb50cda36b463b808321a23112012c1d92991007600585f9219e4504147400f828a003a00cc1090209003e005800f0032007419e832b2712330c653800b0bca178c2fc80c50062151200ec01d197d006600585f90bf60d044008cbe801f00ec65e800b001e330c1968341067232ec65f8cb92306433c621400f994e00ec65e80d5001e132c00585f90b7e00641958337197632e41cc821707a60004377889f0daa320406585110a3600d46024019994e00ec00c800b0c6e13dc27780dd004a099410b80008077003c00585e50bc617e419f83271986073c005833f1986329c018c89f043a3202007c3ed00164e241a09389001618dc27b93f109de03741de800f0002158c1a9400f8016037465390f1041e3202005c00b0bc600c46c58055001d00c601d800b001e0fc41d785e5035a458c17f400f801e00ec00586370c6a179c2e8804708fe00c432681ad253900c601885f9059e0134677828f04d2329a018c6370bce003c023847f0076002c31a85d1077a00c480790e109c616941a281a3018d011e02685f90bf601440238059100211746188ca1042a32c2023c00b0c6a1744007803b0bd215cc0238267035a4b3a023c0470076002c31a85d1077a125c2fc942929ca0b3c143818e808f002c31a85d100a201e401d83bd096a011c05480b3018f44ec12240b3859e055a023c03b00a212d40058635008e1742028c0790076002c31a85d1077a003c2f285e90bf601449f984bf21c24a744938573017202cc0328245262a1f82059c00b0bf20734167882e80a32d9c005400f8076002c31a81a7001e11dc363826b0639003e02680e1001602cc06680c70076069c2f1800f075e0fc41f685cb24521944a28400fa5c207c485c80310076002c31b85e50c6a179c2e88345001e038c2718b6706224ef40b481bd00a1031e05980cd066218dc2fd8635018e0322066c0750076002c31a85d30b9e0fc4130806e8193013407040c78bb642e41c78f008167179431a857a809b002c2f28635009a168410682a6809b013402ac00b07da00ec1d785e9111250a41ab82cf00a317e40b1404d801618d49c4856328b900c601d8497001617e42fd8635009a03242a58563064a17442c5803105e2083460e82411572007c0664031809a03b401882cf19dd00c602680c9065230c41928c2f01da306c269863709ee308c60f824d00aa031c00586350ba202cc614803b0bd2193413381ad00a24b6c60b902b031200c461692410ae64b3a076c0ed009a33bc1638c2480a3002c31a805081db01342fc861919dd03260268c3501da09f460f40b380160c6c18f9388809b02cc0648323064a0634026813b18b503b6005863501d9013600580c90c6a0c942e78221009903b63e485ce819b1d6417d40c980164e2431a85d102661f242ed80e0816700ec00586350356014602893890ba21d6c0994051807606ac00586370bc618d42f383f107da0c940fd94e4809b085410d8ca523b2323a01dc04d001617e42fd9123009a002c1f183ed0232178c2fc85fb0c6a050c07a8653026e0e8405980c90b9e158c198825502a200ec6558ca9195a32dc179842f0c7e2dea01dc051019a08540768c9d19363264127803a81db08340768f0f190a320c01d8c8682a332cc64682151946083407640c9801601340a1813707da04642e583490192095463f8221191d04de026800b023232c409b85cb031504de66b8143199e03d46638cb102320334028800b0b6e18d42e78cdb0ac607e42928ca1041a03b41ef40f58bc6050c026800b07ba0f8c1f683f102e2046402880f505da0d242e585630c9e04dc66b8cb1199e336c1d480cd04a205446318437032e05e488441518c6e179c8c8847b030d04de2fd85f9074207d4059825505e6041409b84471ca2444414341378bf217ec119909116f103d62fd800b009a0fb42fc80f5100233241988cd881eb013400583dd07e2046431a854b0032173c8768257026e002c07a804c826f318c09b8c748287013418d8119028644bc1108caa8287013408c83250286054466c813b18cd0546005804d02320c940a1815107c60fb42fc85fb0326316c6588431074202cc179800516f1064e110811882a332cc1108cdc8287013408c8325028606340058635009a0c942e783ed07e205c42f485f90bf6064c0a88c78832704640058635009a0c942e783ed07e205c42f485f90bf608846388151833a05440e5924313dd050e1928143031b32c40c5c22119b105c6026800b01ea002c02685f90bf6448c65f4119809a002c2fc85fb0232448c6184119801603d62fc85fb07da2002026c04d0bf2274c08c919d00a2002c07a85b70c6e17e42fd845d099613cc6e38c5d18b63184632828f07360b1c1e98c5f0dd6093c0f3411980164e2407a804d0b6e17e42fd8c23185e30cc60b8c31018e0e6c1948c2b00ae11748c884cb183221bc1e98193184e))))) (q (q (q (ReplayFast.packedGroup 6 0x176c0198443129d00ce0028033001e001448e89a9130617cc3124025807202d40028983004a437440c858b0542507448e40878072160c0028ddf24b6218400280390b0602d46ef8023000e18044c1891d12e600ac043408195da3bdc55b40078102001c30d80f5001a03a41438dcf0ac622d446d40f5800e07c2043c0050942409c49f83c712fd02060298007007300144774007800a186c9428151000e127c118858b0072218404380810e3e465c1d0889500d619a44c140818a0a0544003849f0b5600e41889247094a4b842fa85ef04e61eb40408fc1016900e60038231210214142ed89a904620c442c1930b021611c40284007800a0a8c576800502a200e443080310c360e8401980f50eba198c3ab870d0abe05140078465069e001c2c5875915e10516942819b02b903d60028151054600e443080310c360e84019875d0cc64a1444a825302ba157c0cd403982a20a8c2c18039019603d40028af10b06032c0a284a102a905160028ace81eb0014a4481a5028a187c3af872115da001455b87c5159d00e60a8800515e20014a44800f0546160c2828157007212a40a2861f0eb21d5c2c5870d01e9055e0028acf006a003c00294890546160c28283fd028a055432c861e82a3160c2828011003e185c2d380e70f9e21846d18501059a0c7c1c68222813f186c2cb80e880732574002c09f007200d400240f5900a3f3a01cc03901e90536064800e829311e400740a5814a003a07ac00511c6123c30d80f4828b157c8eb4143a10e0b2a036caef14262efc5458271028601b401a898080db003c2c1823100da30243048bef0266162c2bc834f22ce13e439a413387fa34c48d8876d029a1c34696892481eb030c074406d966a284c07a8133119201b2099ca1301ea0acc0998f670cc9050e4c08a1302de2bba09bc181019d04ce159803100b60b3a08cc587019103d6552801115dd015e296853500ad03ce0f78221043a1d1467a40ed8012238a071c0091221038649589bd01c2160c54f823102de028c98589bc81c326f404e892a8017002c17540d5801614e2069c00b07d502060058080819b002c8b240cb80164f7a064c00b24dd031e0058f8c8187002c8ba40b3801614aa04ec00b282d020e005941080e3002c3ba406980163fca032c00b20cd0166005924880af002c2fb40558c2243ba029c00b0eed0146005863a809b121c007404796aa048c5284033a0a63f52012c03912e500760758232801f003c00e845b00124a1c592804d004a4d4c51c80f3164d009600e800f08b6010200ec00b001e01440048459087e00cc00e802514ea29a452d84a10ee6497c084858b0dee21a44cc871b05421ddc26a84d914960f1c53c4025801e01440048459087e01340198271004a2dbc08481bf24562d3c9748baa804b002c138801d004a1284a1a81090eee0ae45ad40258c16003c004843f0c7a12fc0128105024608e2012d393001609c40078009003a048c20a8025054218a43158047297e07b473481f11226161c16787cb1b0e4c2c0258d0680a300cc31e84bf001e007458a8b21147212842248123206e0894249845911263ac2026c033001e2c8c5d3800908b611645e68b7f272629da023c071170500d60059412801f011c0058035001e00748738004801f011c007800b006a160c00e94110009003e00780e8808f2c8c007c035007227fc56c889d003a160c118940f00d6003c985402b801615c4954400f8a16002c0158015006a00440a4801d007208dc1ad8bd70542003c5ec857f0eea019201acadf140600d42c1823101464c2a01dc58b0b1a068201ac00b0eee0072018c00b1fd50096a488e96803b23ac496801d12de002421f817502920094315803112da161c04e87cb1b0e259c2c583c10eca2562018c01d12de24b44b48009087e240c1388459250601c2012c01d12de25a401291c912d5009648181750292182c138806903da080421187250e5e1ae435b8591050500764b480391259003e2a991b2801718d400590cf0c6e00942fd83d500620e4c00785d1003a17e4a0093591002037406983c501d2165c0e090ca806300c400e800f001618dc2fc8635067e0c9c2e7934f018a334463391550ee100c647e800a804b007421f800f001618dc2fc85fb0c6a0ce419083330b9e4d3c0628cdf196a33542de89d7272d00760078635003a173c945800a803b007400585f90682274a00ec01d0062002c31a803511aa00940f8403580160cdc19e800f007600d466f403b801e002c19580c2806b002c65a8cd50b7a41cc6658cd50c6e18d41c98247188e0dbc4ec401d801e002c31a92a1001e007466d8cb1001617942f185f90c6a00d4196833f19a616f42b48549113e322c45a81ed0482284201ac01d006317e466c80c5001e32c466c800b0bca178c2a0889f043a322a00ec01d001e002c2fc8635006200d42e7934f067a00ec26584e3018a003c66f8c67196a33546688c7900a60624128839d01aa0e6437981e2807717e42fd845c806b0d0400540318656002a00ec00b003a0cf4018800b003a318c66b832719b2003c66d8ccf269e00d2018c00b067e0076005801d00620d0400786350ba2002c2fc832b19a24d3c0624031803a003c31a85d10bc6193c31b85e50bd2179c66d8cb118c613bc66b8cd3199e09441d48053032e076c2de87150dae) (ReplayFast.packedGroup 6 0x113c37b871b22c211a424b804f018902667df8198810b160c04287cf0366024c14381b50001024e2c180f0810b01440ca819880fb012c040407784620a5c1398275283a33a41db829b0b0601dc04280e902be0264049807c8133026400b882481d308c414b827519d20a6c2c1816503a650e2042c231052e09d414d8ce9014e02140b281cd237100be0178094819b009c139902303b233940b240958346020e034819a80e701cc0d340698096054401ccf0b00720f040348083272a06aa041c04b000a020c0b180cd07f622ac04a40698072012c0748069032d00e602580e9007201a40c34039800a012c0668083007103a60668083009616042bf8187032e001401cc16302ae00e4408849906a90336041804b02c6055c0ca814d018616040ae8187032e0014179803910224f641b886f7069e1c6c9d1809a8107012c0a580cd029a160404140cd80a6012c0ab8f91012a065c01c80cb87fa084a041c15b001a155c249815b0106042c917939a817b06dc5744083836207340eb4079809601ec0a8407382a2012e0398035009601d60ca80cc8097020c03a8231124a462414d80790be6012c088819c80eb01d42db80830b0608c48c48077053600ec2f98111031204cc070408385be033203ac075010608c414d810f026d01d6029808302a6056c11885050b0601d49cf857b011220942ed8d4a8107020c01781368107001402980e90b0606ac27d818f01ea02f445c80830e821c9c2898fbf0349020e11880830b0617042c5818121b5031ea0c829a817b03d41e380ca810f021c7cf409b82b606540ed4031806a0662011c0230062026a011c09b006a05d404d8d41000a026c01a8045037e008a04dc0c50ad20a2c04d4045824202f402280d8817b04040e0848f02fa45040909191219e07da031c02f03350116080848b283611544108405017a35cc99084f7025e0ccc0228062817b02f408088210be217b4a0d8455060e046c0e181bb018e4024362411b9042101422a941b091635cc27b8333025e1a1205ec1c102e604040dd82c728360c1c18088211fb646840cc40a59d2604c477640879f4a1184762404583c200142ad8045010e0294022815c814b00d40b44087808a0f040fa8145031a029424c83fd0866021a052c861008a064c18d81f50a96029405e815b016902f6006832f02f2109c2a58193008a218418d80bd276a02940fa83f5212a05749ae811a814b029478991d083eb156c00240bd87560eb40c9854b0762150c05e8205116a141c2be41eb82f20522022cf91008a066a0f3c1ed0009064e0c981ab0aa200120f0c1e103c7116400441e18a9607fa0c9c54b065e090a068c1930196126406841df809a074c0ed400b8b624bdc005882483bb117c205400f88f6003a0edc47d001d075e23f800e83ab120400741d386be003a0e7c361001d057e0af800e839b0d8c00741b988de003a0adc15b001d06c6203800e832b12240074179890a003a0bbc483001d043e942810e82df098c0d84075a50a0ab2037c07500dd058602f80b48233487c01740f9a8aa0f2a067c0cf067a0022067c33f067a5102050d34b0232054406780f90141033e06788e3023302841358748819f0bdc2b3804481434d2c02f408d8402009202fc1a7005e068a025c04b005e3e4405b404b84622204025910300be08c402582a1005e04dc6e781ab000a13ec0f4802f0c0e05e406d82f30a2e02dc392816f1fbe0654322408384ea1e1202fc09d0089012e2c38083008b02dc017c0a101860114858828b005d011602f8045045a033c11d808d00920284124804a819f47740dc40a1808a08c40cc408d808a08ec8ea404580be030c8ee858721be4204022808d28720464067408d808a0dfc9708e5480bf017c04681610b0e503c05080c323ba15c483741618152029c02f8231058a1862046c58707e217448449197011a058418291d482b3014402581771a0e4802036c159001d0016002806c8077001401d41b5800a08f204dc005013506b600292688037001400d41ab800a0aba0d3c005155506960028388834700144da41a1800a11ca0cec0051675066e00288f4833300144914197800a2f9a0cac005285d064e0029360831f001446e418d800a2f1a0c5c00515a906260028b30830f00144ed4179800a2c0a0bac005128905c6002897882d300144c44163800a27aa0aec0051439055e0028a0a82a300144e4414b800a1f720a2c00517f104de0028b3c81eb001460840e9800a2db206fc00515f103460028bca819700145fe40c9800a2aea05ac00515e902c60028a2e81470014564409f800a207a04ac0051345021e0028a94810300144c64039800a27e2019c00512c50096002890c804700144aa401f8516052a008d177001d0036200800e800f161c02891dd22220b3c05887b704550016012801f0b06004401980390046001402980c9001a025405180cf2616023c024822d27aa06f40db81b8800b001c019800515d900e600280331549001e012801f006a0044003855f1c6e1d7433185b70066001401c8af115d602040aa4039804a027400fc03301a100460088033134e0094405801e80670094019803900a6027a019c039004a00cc0388596806700cc01cc2310b0600940b79247244204da019c0051385009606f800512ba001401c8583010e009401880cb1436)) (q (ReplayFast.packedGroup 6 0x2431488e111be23b44749393206e4e7447b401d80620074021802319c6011421a80250405008e02e8005003a010c08a80471c3e048401d8023086e389434c82d080bb0074021811502250096018801d012e0092023c00500120074021811506560ca467d8e270442386201dc0470075016e0218948808f04240028031046600740218115008e25842b3895d0aa2389a023c01d004625940188233091a257201dc031008608cc0758a58806347240024025830a082a011c02300863df400e8915007623e2011c01d1efa245a00ec00505a20074404805a803b001400e82d100a6010c0d78009087e008c01280470062295c1258a66808f001400e80232392014c0218009087e2dec1198b59021210645e04031804a008c1688dc7003a014c03280430076048c7688b4c804b008c16881c1008604145dc803b1509008e00291c9003a010c16881c1001210fc0118105004a011c00282d1038200748e48023004a00c4021810514d62a040488a7e808f08cc00c8419176100c6021803b0209009616881c1008604140298a4d00762d42011c0052392011c00e802505a207040298065037a002421f8031092e008a023c6070c1208ca018c00500c600941688dc7239200740e0805300ca06f4004843f0062008c7d28e970c0e011a018c0052392007401282d10382014c0d78009087e00c4250817f0b1a29240ca815b001e01742f6927680c700148e4801d004a0b440e0805300ca06f4004843f0c16008c24b849d029a06540ad800f25f6026a011cdc7035e135c458871905423f7c98380231f4a3a5c023c3c7008d008e0118b33032a056c14c85f503ad0076002804305a207040d78063001210fc00e81051742298c13891c91b8e2ddc5cc84a10246135c74b871d239e012c8b686bd1d223a6c2928054803b014c031801d021200ec5298067837e2a2200ec00500c6472400e8a6e805b2ac40df8ace804b00942c5802d00a6010c0318067145a2b1c01d8ad280cf019c16881c102aa010c5578a2327262ac2033c00505a207040aa81af001210fc1e3805d0eca152c0a789ac805b0014012858b05a207040d78063001210fc57b89b702aa02740a78abd0a960172012c02500862b2c518803b15ad0096002806723920f3400082d11b8e00241a080650086009427483590e8d0096002806705a200241a091c9079a00046e381c100c610fc021806925c2469416594a9004a00b40b58fcd0b7a08cc2508bf280d300141e681d10011019e002814f135a00140a78043135600140a7803b131d019600282d10382018c029903f07620eac004833b0c5e01942f587f702860b2c149857c80cb001416881c100c60194404903e80cb0014004833b0c5e17bc033829900c9019e002800906761fdc19e91c905a206dc0b788c480cb0014004833b0fee050a031c0050ace01c42ae94bf1e9217f403180051e924f841e680650466080c4cb4065800a4f841e680011e9207c4021806508423cac03381091bf24c54a4d8f2105e62672033ca6114be148428f818280cb07c4021803b024630f472f40639326273c021803b1399017e412808680a3018468180f3043e37da027d2eb01150126002942b1e2a010e0f180048083019469f403b800a18440918271001210fc08488670d0e1aec0a39151050100e64f8922a806700047828fb308623aaa018c23315021284549402f8b862902016c001004a0854a218329024d00967bc8341015d006e155869a801b00140049441000a124c24584910c7200240e4800d0c6217b400d800b06721a44095812d25c2029c11a401b800a124c076400d80820012005c425220e10a492b800d0016366431c8592801710940bc9257001a006c0f980cd0015007e0028009200624c449c8935126628147c785c3099a2a8a00dc005220e495c2149289003e365489f80ab0035007e725842480370d146708318801b38a418384290092010c725400b81c60016039802500160094002848b001a01442c18082801b068c0188005805e003400280d1004a218401c8155031602c403185c6801b00140d18025003e160c00d81cd039e00140178861001a00cc04f81791126119c01c81550316037c03184490eca162c01d9375045a00b405e90fd00da043407f4033800a0662011c04b179d006e0068179004500160128861010601a400d802f003e127c2c5803902e200cc0408175078e128439f81a10009008e0118ef100cd008e00681ea80172184005401f803e0254011807d01bd008e0d58023009e00140f3808d11a1013e0178038804700bc0118069007206ac00281ad0b85012e05c9054804b012c0cc802500960362012c01f009e017c2c1804b010208c401d80250c1616dc86f924700ee07a4150921c809f066c025c04f00f602640258109014501ee02f8099006a012c051815501be27bc0d6818b11ae457437b858b0b1a1c6c0d5858309aa450c1e0807b00c5026603481a280c705541e380c880bf017c03980630131017e04c806900bd0266039803982c200e40b4408583a616040ef81d70be217fa039c073016d01ee2d981d280f303f40ee401f803e013e029800a803f066403d80b68017002c027801f02a1013e0d1800b801601e404980b6801702142c180a1034e026405f804f0016008a027c583010a032404c80a3017e028405a815523de) (ReplayFast.packedGroup 6 0x166002800900820cac00e833d219e010c0038115004618ac969804f0006361c17d803783e237fc01b8dfa8093001400e800900820cf4003862b009201446c388de80a3001c011890a809300140048041067a011c024800700464e4c4b04049800a00740048041067a010c003862b202a361c96a4047800a010c003801d001218ac0228d8711cd01060218007008e010448a80050082048402c81548083001400e8007008217d445a80090c56010c2aa829d052e524c03c80510372012202cc109000a01640038009087e235c02886ff059e1a340d78147024623e202cc0410bea22d40848051052e0162028c005003a010c0038115001218ac3a280511a0603cc67c4059800e245a020c0050242001c004801d0c520104378805880ab00140908007004625da027c0070046262a023c0050086048400e8007022a008c004862b087e07bc61c80190092028431c92cd25a6174c2c583c10eca042402d40458086001c011895280774b2c003c005024200144048005000e00ec00e80090c560a9201dc0050076007400380090c56439201dc005003a001c01d81f1001218ac021833d0b92151c0a688750a7a0354a498fd9004e077201dc005003a002431580431b0e1f2c067803906b24b848e6803b058e422c1bd403b800a161c004801d0c561f2c6c38159059d00e60028009003a18ac6c380cf110e2202003c0070086008c01c8a630212019a01cc0070046010c1388039020a006415c8bec807300e41388007004600ec08482b900aa2ef201dc0390dea1c04011804313d22ddc9d3807480730014003804300460074004862b007200ec4358b95020a07b45bb8123008e01141e183c9009e018c032819511263984735833700b90196091861103da09c49d3837908c61c14381870906a213fc358866726320a0c8228107020607f40c881e480c700140218007007200ec0828023172a011c022804f16ee048c00e80090c5607c42ed92e1038e04ac7538551173201d424c858301ce2ccc752404f8086008c5bb8123172a0da41b78379032a224c027807503e1013e00281ed003a00243158e6b1b4a433c02e4047800a010c0038039004600ec5ca810516ee048c0f68009003a18ac19e945b276a0cbc191812d008e013c735805d9a16088472e404f800a0074004833d024618ac9758f89000a0074975804300462e544368271001218ac2a8850d1732118c2a18195211e034a023c005003a00243158e611a2e3a9c97582191ce101160028043000e00e4011803b172a04145bb812303da002402785db038e011c022404f800a002400e862b0c52399447e8dc71a3a4ee402087d8808f001402180070072008c01d8b95020a2ddc0918271003a002431581f125c204ac757850d08c601d2022cf2f1d464b84095403b807209c4011810923d60ae45de40398046010c531810923d629ba003c0430046001c5a48109007247ac5ab40398046294c13880431692042402a8b56800f001c01c8195018500e600289930b8a002421f803902123db4823403980862732003c0050142002400e862b1b0e1f2c08c858707820ec42c58195007600e40f481ed216251bc55b808f000d00ee0028043001210fc0828a47169a182c24e927a80730014004843f0212411c37f86b7263229343cf8a568047001401c8023008600ec0828053009e011447388ff1f7a013438280e506f101160218023122900e60118043007200ec5a28105155e213c59f893b139a024c5a694a5168e4d74044806a8073008c0218039008a277c01180430076041455f83c7008e024c5bd404f8046016a023c0430046252401180430076041442d8abf0b0608c40a6940f02ce01ac11940458072008c0218b728073008c021803b020a0f1c01c8a5f0196253c0a6858313c900e60118043007604141e380050ab607b400e803b0086002401185b70c5600e408e81230fda011479d833d0646516c6a18f37223610dc7a04045800a0074021802302461fb408e80090c560d640228e3b00fe04c486691c2808b001400e803b001216dc315833d0646516c6f992eb2236022c9c64039800a156c0f6803b0b6e0074004862b008600e41ac92e102563abc19e945b009e347a01cc005007616dc00e80090c563cec73593b5025900b637d872b0071008e08480050046002421f804522fa011c002809d006a1bdc38d86ff0d6e1bec3958009087e00e4031827b03d2017402a92470059015600286ff0d6e09ec34686f50d72002421f805480bb001400e80090c5210fc5148a7f149e11a424b936d00b9018e002809d006a00740048629087e09bc1388a2914fe293c07c846900bb2a342508a6c808f0014004843f004601148be86fb0e56011c1388039120d011e0028009087e008c022917d0dfe1adc34686f50d7209ec0238005001210fc915890700ab048c9ee8054808b177c1fc8045008f0014004843f24562572022c3fb00e900ee0908004804700140908005001210fc011899b04e248ac5034023800a00ec0118009087e011497386f50dfe1bdc35c868d0d6e1c6c02389a500a612842348992808f0014004843f04e2048c02a93dd263101160028009087e011201dc005001210fc01d8045932e09c491589f280770014004843f07f24b9c37d86f50e56009401c899c804b0014004843f04e208a2011c005003a))) (q (q (ReplayFast.packedGroup 5 0x82c038804d80d60002025c00102d6049c2929264805f10bc04c400f801e006e0318038801f026c038800f1f56012c017801b1b5e2ccc040808b00d208c40ad80a2803701c49dd804b16664744037804d0109003e007823300e201742508024801f01c403b80b1001e006c7cb400f815e3eb403b8d6f000201c4007806b840200aa007c03900b217b424b8437094212a474a9191001e065403540b1892e01c431c85830ad600e400480990bda12a40a44077892e02c47828077240e3e3a03bc071007217bc86480768163125c0578fad00e2136c0588091075a36bc7c78203152d02c618c832d0bb63ea2057c54b00c900be025916c801b003418c82db08061092001c003005d0296001949c8147000c063409f80062712002c22900090276001823e81374d4c0024099800626f204bd3e10009025600189328127000c4794091800642a2047c003153d023600189108117000c55440898006269a043c0031385020e00189308103000c4e3407fa87a001203ec0031aed01ee0018aa480f3000c553407780062ab203ac003128501ce001893880e3400c002406d80064ffa035c003125d01a6001893480cf116c0024065a00a0012031c6150009018622c800480bf159c002405d80062cba02dc0031465016600180e080ab000c06d405180060afa027c0030395012600181c4808f000c0e440458aca0012021c003147d01060018a3c807b000c520403b8c5e001201cc631000900de0018a3a8057000c522402580062ce2011c003144100760bb84ee802b00540118d62802b0054776801d1f4604e409f8e931152388200ec005003a433c00a833708b20d043fb8025014a388401e888f262a045480480ef23c602ac17193bb00be0042012c00500061164867801511524644710817b29390056002800301ba429483490cd201238847498f25002a04d47d1845b0682517c7d3820519fd008e00180251dda0074a2f80231eed0096030813d26e221dc710402380c24d7c10d92eb1e490076002845b1f46007471088771d2604e409d8d63214a3bb200ec13f028204d47768d6320d23a4a00cc00323720b0a004c0031395001e14280038032010c00380030f2e245401588e68007001400c8023003a000c004843f0251008e0f4803900750076003802311f2237c3c1802b1215006602a804500320074027939300a100760218007004630e402a801d0089000e002800900820cf400380230086011c001804900b2028461c801d80320fe446b86f50142001c011802512150066003802312c1000e002801d0012010419e832b219e04840218007022a008c315801900aa000c6c39075006d) (ReplayFast.packedGroup 4 0xfe409192e710ce1bd435d800505060804012400f89420162006c0c100f1002e0018061006200240018047022a029404a80830aa2389c1a080fa8013019c001c00300ca07c4004833f003602242aa8d388013006c00180090136002c00a800d001d00560018098801b125c254801c80170054006809b0016000c007c0810006021c00180090b86027a006c00309b6003418c906b11b60cb469c400d87760ee40388091000600240f880750249002e00181f1001e133483a802f1e45000e001800b017604b2005c00d00064644005809b00d2006c038812b025a00a407b80b906320a642da8017809601e2006c86f0007002c0388003012201b4028804d0d22458c02486c502da006414e40038016026c00d8071000600340498690801b00d401c85ef22d20232001c00b0036000c00f800d063200a400b81170d89007e001800b015602ec00f804f0d21007e1dc83ad09ea13bc247807c800701a400d941d000500662f780388007026c0008009011e01e40198201092e000c03d400ba19e0084032803f20120ce401c85ed001600fc0f981d90bb6026c8f2833f003601c405480a70156035c06e86e100da00649338bd309ee131c00f40698036082443a9374809b067c0d486908013006c038802500e20134034820904ca01c49ba800880d3)) (q (ReplayFast.packedGroup 3 0xa7a005c005025600a4013801310de1e640474009800a4ee4096812b0172009c07b800b0012015c1034009800600149dc807f025a02e405d812b01ee00a4005800d0026009c004809d008a0ca400b400d816616d2005c005025603dc0148027025a02ec05c886f00fe464401d8063040e16d418c82990019002647e80058062002c004800300c20014007805900aa40dc001843f0086183497380230dea1bdc2aa8fdf0e021c6c00084390a4a34c401580a100a600f4234805a800b0024002800f80ba00dc101855502a90016007800300c210fc02c8055000a00ac05092e7021200f40168040800b000c21f82710c22) (q (ReplayFast.packedGroup 2 0x2404b807906b60252000c003000a04ac0138009012e04b405c82070002002c05d80290632004c056886f1a3a017c033811f001a0d6c008849902a9003600480a10006019c002919127723474437812d015a04ac00980290016009c04b80b9040e02ec18c805f0182000408f8073094212a40aa81d50ae6) (ReplayFast.packedGroup 0 0xe0004002812b0052004c09680ad10de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29780 : (runProg 6 (evenMask 217) (s29780,get4 s29780 0) p29780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h64 h76 h84 h88 h90 h91 h100 h107 h114 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29780 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4350 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z926 20),(R Z5289 u22 22),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u121 Z2115 121),(R Z5855 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z7091,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4598 u107 107) u114 114),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1364 u28 28),(R Z5489 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),(R Z6362 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,Z7234,Z3390,Z3390⟩⟩,⟨⟨Z440,(R (R (R Z4957 u14 14) u91 91) u107 107),Z440,Z440⟩,⟨(R u100 Z1740 100),(R (R Z5602 u32 32) u114 114),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2521 57),Z6745,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3716,(R Z7490 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5045 u14 14) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1963,Z5763,Z1963,Z1963⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6881,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨(R (R Z4063 u14 14) u91 91),(R Z7715 u88 88),(R (R Z4063 u14 14) u91 91),(R (R Z4063 u14 14) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4418 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z989 20),(R (R (R Z5418 u29 29) u32 32) u91 91),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7132 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4631,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1553,(R (R Z5513 u29 29) u32 32),Z1553,Z1553⟩,⟨Z2407,Z6434,Z2407,Z2407⟩,⟨Z3512,Z7266,Z3512,Z3512⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4976 u14 14) u29 29),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u100 Z1848 100),(R Z5625 u32 32),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2623,(R Z6769 u28 28),Z2623,Z2623⟩,⟨Z3762,(R Z7523 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5219 u22 22) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1992 7),Z5787,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,Z6899,Z2856,Z2856⟩,⟨(R Z4095 u14 14),(R Z7757 u28 28),(R Z4095 u14 14),(R Z4095 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4459 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5440 u32 32) u91 91),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2243,(R Z6058 u88 88),Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),Z7170,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R Z4675 u114 114),Z334,Z334⟩,⟨(R Z1602 u91 91),(R Z5543 u29 29),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2449 u107 107),(R Z6558 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3579,Z7340,Z3579,Z3579⟩⟩,⟨⟨(R u12 Z561 12),(R Z5007 u14 14),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1864 100),Z5709,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2661,Z6803,Z2661,Z2661⟩,⟨Z3827,Z7564,Z3827,Z3827⟩⟩,⟨⟨Z800,(R (R Z5240 u22 22) u32 32),Z800,Z800⟩,⟨Z2030,(R (R Z5806 u107 107) u114 114),Z2030,Z2030⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6982 u28 28) u88 88),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4211 u22 22),Z7831,(R Z4211 u22 22),(R Z4211 u22 22)⟩⟩⟩,⟨⟨⟨Z141,Z4562,Z141,Z141⟩,⟨(R u71 Z1171 71),(R Z5468 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6214,Z2310,Z2310⟩,⟨Z3333,Z7207,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1695 65),(R (R Z5566 u29 29) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,Z6713,Z2485,Z2485⟩,⟨Z3670,(R Z7436 u88 88),Z3670,Z3670⟩⟩,⟨⟨Z644,(R (R Z5026 u14 14) u107 107),Z644,Z644⟩,⟨(R u117 Z1911 117),(R Z5732 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2697,(R Z6842 u28 28),Z2697,Z2697⟩,⟨Z3864,Z7615,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z851 65),(R Z5269 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z2067 100),Z5830,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7051,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4314 u29 29) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4362 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5293 u22 22),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2128 121),(R Z5862 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),(R Z7097 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z287,(R Z4603 u107 107),Z287,Z287⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5496 u91 91) u114 114),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u126 Z2384 126),Z6382,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,(R Z7243 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z4961 u14 14) u91 91),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R Z1763 u114 114),(R Z5610 u32 32),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6749,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3724,Z7497,Z3724,Z3724⟩⟩,⟨⟨(R u7 Z710 7),(R Z5054 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1971,(R Z5768 u114 114),Z1971,Z1971⟩,⟨(R u126 Z2818 126),Z6886,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4070 u14 14) u32 32),(R Z7728 u88 88),(R (R Z4070 u14 14) u32 32),(R (R Z4070 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4433 u32 32) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5425 u29 29) u91 91) u114 114),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2186,Z5998,Z2186,Z2186⟩,⟨Z3107,Z7141,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z321 71),Z4646,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5518 u29 29) u32 32),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2413,(R Z6498 u88 88),Z2413,Z2413⟩,⟨Z3522,Z7273,Z3522,Z3522⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4981 u14 14) u32 32),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u100 Z1852 100),(R Z5630 u32 32),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2635,(R Z6782 u88 88),Z2635,Z2635⟩,⟨Z3778,(R Z7528 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5224 u22 22) u29 29),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1997 7),(R Z5791 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2863 117),(R Z6906 u88 88),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R Z4114 u14 14),(R Z7762 u28 28),(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4467 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z5455 u91 91) u107 107),Z1129,Z1129⟩,⟨(R u12 Z2249 12),Z6098,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3255,Z7185,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z338 7),(R Z4688 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5549 u29 29),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2453 u107 107),Z6614,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3620,Z7367,Z3620,Z3620⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5012 u14 14) u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u100 Z1868 100),Z5714,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2665,Z6811,Z2665,Z2665⟩,⟨Z3831,(R Z7584 u88 88),Z3831,Z3831⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5245 u22 22) u32 32),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z2045,(R Z5815 u107 107),Z2045,Z2045⟩,⟨Z2907,(R Z6995 u28 28),Z2907,Z2907⟩,⟨(R Z4223 u22 22),Z7849,(R Z4223 u22 22),(R Z4223 u22 22)⟩⟩⟩,⟨⟨⟨Z194,Z4571,Z194,Z194⟩,⟨(R u20 Z1189 20),(R (R Z5473 u91 91) u107 107),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6246,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z7212,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),(R Z5571 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,Z6723,Z2493,Z2493⟩,⟨Z3675,(R Z7442 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z650,(R (R Z5030 u14 14) u114 114),Z650,Z650⟩,⟨Z1925,(R Z5742 u114 114),Z1925,Z1925⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z6846 u28 28),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3880,Z7627,Z3880,Z3880⟩⟩,⟨⟨Z864,(R Z5274 u22 22),Z864,Z864⟩,⟨Z2071,Z5837,Z2071,Z2071⟩,⟨(R u121 Z2953 121),Z7069,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4382 u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),(R (R Z5300 u22 22) u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2151,Z5872,Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z7102,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z291,(R Z4611 u107 107),Z291,Z291⟩,⟨Z1485,(R Z5501 u91 91),Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z6398,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R Z7250 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4966 u14 14) u29 29) u32 32),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1790 u36 36),(R Z5615 u32 32),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2576,(R Z6753 u88 88),Z2576,Z2576⟩,⟨Z3738,Z7503,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5209 u22 22) u32 32) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1975,Z5773,Z1975,Z1975⟩,⟨Z2833,(R Z6890 u88 88),Z2833,Z2833⟩,⟨(R Z4080 u14 14),(R Z7742 u28 28),(R Z4080 u14 14),(R Z4080 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4439 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1058 117),(R (R Z5430 u29 29) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2196,Z6014,Z2196,Z2196⟩,⟨(R Z3120 u128 128),Z7154,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4655,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1582,(R (R Z5533 u29 29) u107 107),Z1582,Z1582⟩,⟨Z2429,(R Z6518 u88 88),Z2429,Z2429⟩,⟨Z3564,Z7287,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4985 u14 14) u32 32) u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u100 Z1856 100),(R Z5636 u32 32),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2645,Z6790,Z2645,Z2645⟩,⟨Z3784,Z7543,Z3784,Z3784⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5228 u22 22) u29 29),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u71 Z2013 71),(R (R Z5796 u107 107) u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2868,Z6912,Z2868,Z2868⟩,⟨(R (R Z4194 u22 22) u91 91),(R Z7766 u28 28),(R (R Z4194 u22 22) u91 91),(R (R Z4194 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4523,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5459 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2258 12),Z6150,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7192 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4703,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R Z5554 u29 29) u107 107),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨Z2463,Z6646,Z2463,Z2463⟩,⟨Z3642,Z7407,Z3642,Z3642⟩⟩,⟨⟨(R Z625 u29 29),(R Z5016 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1876,(R Z5718 u107 107),Z1876,Z1876⟩,⟨(R u20 Z2670 20),Z6816,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3840,(R Z7590 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u1 Z814 1),(R Z5260 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2053 u36 36),Z5820,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2928 u88 88) u128 128),Z7038,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,(R (R Z4231 u22 22) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4583,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5479 u91 91) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2330,(R Z6306 u88 88),Z2330,Z2330⟩,⟨Z3376,Z7219,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4932 u14 14) u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1720,(R (R Z5576 u29 29) u114 114),Z1720,Z1720⟩,⟨(R Z2503 u128 128),Z6731,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3694,(R Z7450 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z682,(R Z5035 u14 14),Z682,Z682⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5754 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u117 Z2757 117),Z6865,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3884,Z7631,Z3884,Z3884⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5278 u22 22) u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z2075 100),(R Z5842 u114 114),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2961 121),Z7079,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4335 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4402 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R Z5305 u22 22),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5966,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3069 u91 91) u107 107),(R (R Z7118 u28 28) u88 88),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z295,Z4623,Z295,Z295⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5508 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2402,Z6414,Z2402,Z2402⟩,⟨Z3472,(R Z7255 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4971 u14 14) u29 29),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1817 u107 107),(R (R (R Z5619 u32 32) u107 107) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6757,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3758,(R Z7518 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5214 u22 22) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1984 7),Z5780,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2852 117),Z6895,(R u117 Z2852 117),(R u117 Z2852 117)⟩,⟨(R (R Z4086 u14 14) u107 107),(R Z7751 u28 28),(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4448 u32 32) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R (R Z5435 u32 32) u91 91),Z1070,Z1070⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨(R u126 Z3207 126),Z7163,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4668,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1594,(R Z5539 u29 29),Z1594,Z1594⟩,⟨Z2437,(R Z6538 u28 28),Z2437,Z2437⟩,⟨Z3572,Z7292,Z3572,Z3572⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4990 u14 14) u32 32),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u100 Z1860 100),(R Z5646 u32 32),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2652,(R Z6796 u28 28),Z2652,Z2652⟩,⟨Z3823,Z7558,Z3823,Z3823⟩⟩,⟨⟨Z788,(R (R Z5236 u22 22) u32 32),Z788,Z788⟩,⟨(R u71 Z2021 71),(R Z5801 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2884,Z6956,Z2884,Z2884⟩,⟨(R (R Z4200 u22 22) u29 29),Z7827,(R (R Z4200 u22 22) u29 29),(R (R Z4200 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4555 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5464 u91 91) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2282 100),Z6182,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3319,Z7200,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z362 71),Z4724,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1675 1),(R (R Z5560 u29 29) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2479 u64 64),Z6694,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3649,(R Z7413 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z632,(R (R Z5021 u14 14) u107 107),Z632,Z632⟩,⟨(R u117 Z1900 117),(R Z5724 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,(R Z6836 u88 88),Z2677,Z2677⟩,⟨Z3860,(R Z7594 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z843 65),(R Z5265 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2058,(R Z5825 u114 114),Z2058,Z2058⟩,⟨(R u57 Z2941 57),(R Z7043 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4244 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4591 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5485 u91 91),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2342 u125 125),Z6342,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,Z7224,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4952 u14 14) u29 29) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1734 u36 36),(R Z5586 u29 29),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,(R Z6737 u88 88),Z2507,Z2507⟩,⟨Z3710,Z7483,Z3710,Z3710⟩⟩,⟨⟨Z696,(R Z5040 u14 14),Z696,Z696⟩,⟨Z1954,(R Z5759 u107 107),Z1954,Z1954⟩,⟨(R (R u117 Z2769 117) u125 125),Z6874,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3955,(R (R Z7693 u28 28) u88 88),Z3955,Z3955⟩⟩,⟨⟨Z917,(R (R Z5283 u22 22) u107 107),Z917,Z917⟩,⟨(R u57 Z2086 57),Z5850,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7085 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4343 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4352 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R Z5290 u22 22),Z943,Z943⟩,⟨(R u121 Z2117 121),(R Z5856 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z7092,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4599 u107 107) u114 114),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1365 u28 28),(R Z5491 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z6366,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R (R Z7238 u28 28) u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z4958 u14 14) u91 91),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u100 Z1749 100),(R Z5606 u32 32),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2522 57),Z6746,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3718,(R Z7491 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5046 u14 14) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1965,Z5765,Z1965,Z1965⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6882,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨(R (R Z4064 u14 14) u91 91),(R Z7716 u88 88),(R (R Z4064 u14 14) u91 91),(R (R Z4064 u14 14) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4427 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5420 u29 29) u91 91),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2180,(R Z5986 u88 88),Z2180,Z2180⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7133 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4640,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1571,(R (R Z5514 u29 29) u32 32),Z1571,Z1571⟩,⟨Z2408,Z6438,Z2408,Z2408⟩,⟨Z3515,Z7267,Z3515,Z3515⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4977 u14 14) u29 29),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u100 Z1849 100),(R (R Z5626 u32 32) u114 114),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2629,Z6775,Z2629,Z2629⟩,⟨Z3763,(R Z7524 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5220 u22 22) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1993 7),Z5788,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2859,Z6900,Z2859,Z2859⟩,⟨(R (R Z4099 u14 14) u114 114),(R Z7759 u28 28),(R (R Z4099 u14 14) u114 114),(R (R Z4099 u14 14) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4462 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5441 u32 32) u91 91),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2245,(R Z6062 u28 28),Z2245,Z2245⟩,⟨(R (R Z3233 u61 61) u64 64),Z7172,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4683 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1604 u91 91),(R Z5544 u29 29),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2450 u107 107),(R Z6562 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3610,(R (R Z7343 u28 28) u88 88),Z3610,Z3610⟩⟩,⟨⟨(R u12 Z564 12),(R Z5009 u14 14),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u100 Z1865 100),Z5710,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2662,Z6804,Z2662,Z2662⟩,⟨Z3828,(R Z7568 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z804,(R (R (R Z5241 u22 22) u32 32) u114 114),Z804,Z804⟩,⟨Z2032,(R Z5808 u107 107),Z2032,Z2032⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6987 u88 88),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4213 u22 22),Z7844,(R Z4213 u22 22),(R Z4213 u22 22)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4564,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1172 71),(R Z5470 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,Z6218,Z2313,Z2313⟩,⟨Z3335,Z7208,Z3335,Z3335⟩⟩,⟨⟨(R Z386 u88 88),(R (R (R Z4924 u14 14) u22 22) u32 32),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u65 Z1698 65),(R Z5567 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z6718,Z2487,Z2487⟩,⟨Z3671,(R Z7437 u88 88),Z3671,Z3671⟩⟩,⟨⟨Z646,(R (R Z5027 u14 14) u107 107),Z646,Z646⟩,⟨(R u117 Z1914 117),Z5733,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u100 Z2698 100),(R Z6843 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3866,Z7616,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z853 65),(R Z5270 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z2068 100),Z5831,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2949 121),Z7054,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4318 u32 32) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4366 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5296 u22 22),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2131 u107 107),Z5866,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3031 57),Z7099,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z288,(R Z4604 u107 107),Z288,Z288⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5497 u91 91) u114 114),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2386 126),Z6386,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R Z7244 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4963 u14 14) u91 91),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1765,(R (R Z5611 u32 32) u114 114),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6750,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3733,Z7498,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z713 7),(R Z5055 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1972,Z5769,Z1972,Z1972⟩,⟨Z2825,Z6887,Z2825,Z2825⟩,⟨(R (R Z4071 u14 14) u32 32),(R Z7729 u88 88),(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4434 u32 32) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R (R Z5426 u29 29) u91 91),Z1051,Z1051⟩,⟨Z2187,Z6002,Z2187,Z2187⟩,⟨Z3117,Z7146,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z322 71),(R Z4650 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1578 u32 32),(R (R Z5519 u29 29) u32 32),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2423,(R Z6502 u88 88),Z2423,Z2423⟩,⟨Z3524,Z7278,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4982 u14 14) u32 32) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1853 100),(R Z5631 u32 32),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2640,(R Z6783 u28 28),Z2640,Z2640⟩,⟨Z3780,(R Z7529 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5225 u22 22) u29 29),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2007 71),(R Z5793 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2864 117),Z6909,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨(R Z4115 u14 14),(R Z7763 u28 28),(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4513,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5456 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2252 12),Z6118,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3256,Z7188,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z339 7),(R Z4691 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5550 u29 29),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2454,Z6622,Z2454,Z2454⟩,⟨Z3632,Z7398,Z3632,Z3632⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5013 u14 14),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u100 Z1869 100),Z5715,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2666,Z6813,Z2666,Z2666⟩,⟨Z3833,(R Z7586 u88 88),Z3833,Z3833⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5246 u22 22) u32 32),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2050,(R Z5816 u107 107),Z2050,Z2050⟩,⟨Z2910,(R Z6996 u28 28),Z2910,Z2910⟩,⟨(R Z4226 u22 22),Z7851,(R Z4226 u22 22),(R Z4226 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4577,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1201 20),(R (R Z5474 u91 91) u107 107),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6258,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z7213,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4929 u14 14) u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R (R Z5572 u29 29) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z6725,Z2495,Z2495⟩,⟨Z3689,(R Z7443 u88 88),Z3689,Z3689⟩⟩,⟨⟨Z651,(R Z5031 u14 14),Z651,Z651⟩,⟨Z1928,Z5744,Z1928,Z1928⟩,⟨(R u117 Z2748 117),(R Z6847 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3881,Z7628,Z3881,Z3881⟩⟩,⟨⟨(R u26 Z873 26),(R Z5275 u22 22),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2072,(R Z5838 u114 114),Z2072,Z2072⟩,⟨(R u121 Z2955 121),(R Z7071 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4331 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4386 u29 29) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),(R (R Z5301 u22 22) u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5954,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z7103,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z292,(R Z4614 u107 107),Z292,Z292⟩,⟨Z1487,(R Z5502 u91 91),Z1487,Z1487⟩,⟨(R u126 Z2393 126),Z6402,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,(R Z7252 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4968 u14 14) u29 29),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u100 Z1792 100),(R Z5616 u32 32),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6754 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3754,(R (R Z7512 u28 28) u88 88),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5211 u22 22) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1976,(R Z5774 u114 114),Z1976,Z1976⟩,⟨Z2842,Z6892,Z2842,Z2842⟩,⟨(R Z4082 u14 14),(R Z7743 u28 28),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4443 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1062 117),(R (R Z5432 u32 32) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2198,Z6018,Z2198,Z2198⟩,⟨(R Z3123 u128 128),Z7155,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4656,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1583,(R Z5534 u29 29),Z1583,Z1583⟩,⟨Z2430,(R Z6522 u88 88),Z2430,Z2430⟩,⟨Z3568,Z7288,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4986 u14 14) u32 32),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u100 Z1857 100),(R (R Z5640 u32 32) u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2646,Z6791,Z2646,Z2646⟩,⟨Z3786,Z7548,Z3786,Z3786⟩⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5229 u22 22) u29 29) u114 114),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u71 Z2016 71),(R Z5797 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2869,Z6920,Z2869,Z2869⟩,⟨(R (R Z4195 u22 22) u91 91),(R Z7767 u28 28),(R (R Z4195 u22 22) u91 91),(R (R Z4195 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4531 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5461 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2261 12),Z6154,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7195,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4704,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1663 1),(R (R Z5556 u29 29) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6674,Z2472,Z2472⟩,⟨Z3644,Z7408,Z3644,Z3644⟩⟩,⟨⟨Z628,(R Z5018 u14 14),Z628,Z628⟩,⟨Z1893,(R (R Z5719 u107 107) u114 114),Z1893,Z1893⟩,⟨Z2671,(R (R Z6829 u28 28) u88 88),Z2671,Z2671⟩,⟨Z3854,(R Z7591 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z817 1),(R Z5261 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2055 u36 36),Z5821,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2930 u88 88) u128 128),Z7039,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,(R (R Z4232 u22 22) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4584,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5480 u91 91) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,(R Z6310 u28 28),Z2332,Z2332⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4934 u14 14) u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,(R Z5579 u29 29),Z1729,Z1729⟩,⟨(R Z2504 u128 128),Z6733,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3696,(R Z7451 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z687,(R (R Z5036 u14 14) u114 114),Z687,Z687⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5755 u107 107) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2761 117),Z6866,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3885,(R (R Z7690 u28 28) u88 88),Z3885,Z3885⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5279 u22 22) u107 107) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2076,Z5844,Z2076,Z2076⟩,⟨(R u121 Z2962 121),Z7080,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4338 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4403 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z982 20),(R Z5306 u22 22),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2164,Z5970,Z2164,Z2164⟩,⟨Z3071,(R Z7124 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z296,(R Z4627 u114 114),Z296,Z296⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5510 u29 29) u32 32),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2403,Z6418,Z2403,Z2403⟩,⟨Z3501,(R Z7256 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4972 u14 14) u29 29),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u100 Z1845 100),(R (R Z5620 u32 32) u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2613,Z6760,Z2613,Z2613⟩,⟨Z3759,(R Z7519 u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5215 u22 22) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1986 7),Z5781,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2853 117),Z6896,(R u117 Z2853 117),(R u117 Z2853 117)⟩,⟨(R (R Z4087 u14 14) u107 107),(R Z7752 u28 28),(R (R Z4087 u14 14) u107 107),(R (R Z4087 u14 14) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4450 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z5436 u32 32) u91 91),Z1108,Z1108⟩,⟨Z2212,Z6038,Z2212,Z2212⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7165,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4670,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1595,(R Z5540 u29 29),Z1595,Z1595⟩,⟨Z2441,(R Z6542 u28 28),Z2441,Z2441⟩,⟨Z3574,Z7295,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z555 12),(R Z5002 u14 14),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1861 100),(R Z5650 u32 32),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2657,Z6799,Z2657,Z2657⟩,⟨Z3824,Z7559,Z3824,Z3824⟩⟩,⟨⟨Z794,(R (R Z5237 u22 22) u32 32),Z794,Z794⟩,⟨(R u71 Z2022 71),(R (R Z5802 u107 107) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2885,(R Z6960 u88 88),Z2885,Z2885⟩,⟨(R (R Z4201 u22 22) u32 32),Z7828,(R (R Z4201 u22 22) u32 32),(R (R Z4201 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4556 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5465 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2285 100),(R Z6190 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3323,Z7202,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z364 71),Z4730,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1689 65),(R Z5561 u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6698,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,Z7418,Z3651,Z3651⟩⟩,⟨⟨Z635,(R (R Z5022 u14 14) u107 107),Z635,Z635⟩,⟨Z1902,Z5725,Z1902,Z1902⟩,⟨(R u20 Z2679 20),(R Z6837 u88 88),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3861,(R Z7595 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z845 65),(R Z5266 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z2061 100),(R Z5826 u114 114),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2945 57),Z7046,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨Z247,(R Z4594 u107 107),Z247,Z247⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5486 u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2344 u125 125),Z6350,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,Z7225,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4953 u14 14) u32 32) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1735 u36 36),(R (R Z5599 u32 32) u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),(R Z6738 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,Z7484,Z3712,Z3712⟩⟩,⟨⟨(R Z699 u94 94),(R Z5041 u14 14),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1956,(R Z5760 u107 107),Z1956,Z1956⟩,⟨(R (R u117 Z2770 117) u125 125),Z6876,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨(R (R Z4055 u14 14) u22 22),(R (R Z7694 u28 28) u88 88),(R (R Z4055 u14 14) u22 22),(R (R Z4055 u14 14) u22 22)⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z5284 u22 22) u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u57 Z2089 57),Z5851,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7088,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4346 u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4358 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5291 u22 22),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 Z2119 121),(R Z5860 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z7093,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z285,(R (R Z4600 u107 107) u114 114),Z285,Z285⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5493 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2380 126),Z6370,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7240 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4959 u14 14) u91 91),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u100 Z1751 100),(R (R Z5608 u32 32) u107 107),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6747,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3719,Z7494,Z3719,Z3719⟩⟩,⟨⟨Z705,(R Z5048 u14 14),Z705,Z705⟩,⟨Z1966,Z5766,Z1966,Z1966⟩,⟨(R u126 Z2812 126),Z6884,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4065 u14 14) u29 29),(R Z7723 u88 88),(R (R Z4065 u14 14) u29 29),(R (R Z4065 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4430 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5423 u29 29) u91 91),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2183,(R Z5990 u28 28),Z2183,Z2183⟩,⟨Z3105,(R Z7134 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z319 71),Z4643,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1572,(R (R (R Z5515 u29 29) u32 32) u114 114),Z1572,Z1572⟩,⟨Z2409,Z6442,Z2409,Z2409⟩,⟨Z3517,Z7269,Z3517,Z3517⟩⟩,⟨⟨Z519,(R (R Z4978 u14 14) u29 29),Z519,Z519⟩,⟨(R u100 Z1850 100),(R Z5627 u32 32),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2632,Z6779,Z2632,Z2632⟩,⟨Z3775,(R Z7526 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5221 u22 22) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1995 7),(R Z5789 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2860,Z6903,Z2860,Z2860⟩,⟨(R (R Z4100 u14 14) u114 114),(R Z7760 u28 28),(R (R Z4100 u14 14) u114 114),(R (R Z4100 u14 14) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4463 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R (R Z5442 u32 32) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u12 Z2246 12),Z6086,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7179,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4684 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1605 u91 91),(R Z5546 u29 29),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2451,(R Z6566 u28 28),Z2451,Z2451⟩,⟨Z3611,(R Z7357 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z5010 u14 14),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R u100 Z1866 100),(R Z5711 u114 114),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2663,(R Z6807 u88 88),Z2663,Z2663⟩,⟨Z3829,(R (R Z7578 u28 28) u88 88),Z3829,Z3829⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5242 u22 22) u32 32),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z2038,(R Z5810 u107 107),Z2038,Z2038⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6990 u88 88),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4215 u22 22),Z7845,(R Z4215 u22 22),(R Z4215 u22 22)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4567 u114 114),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u71 Z1174 71),(R Z5471 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6222,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,Z7210,Z3337,Z3337⟩⟩,⟨⟨Z387,(R (R Z4926 u14 14) u22 22),Z387,Z387⟩,⟨(R u65 Z1700 65),(R Z5569 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R Z6720 u88 88),Z2489,Z2489⟩,⟨Z3672,(R Z7439 u88 88),Z3672,Z3672⟩⟩,⟨⟨Z647,(R (R Z5028 u14 14) u107 107),Z647,Z647⟩,⟨Z1919,Z5735,Z1919,Z1919⟩,⟨(R u100 Z2700 100),(R Z6844 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3868,Z7623,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5271 u22 22) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z2069 100),Z5835,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2951 121),Z7055,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4319 u32 32) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4370 u29 29) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z5297 u22 22),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2136,Z5867,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z7100,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z289,(R Z4609 u107 107),Z289,Z289⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5498 u91 91) u114 114),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u126 Z2388 126),Z6390,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3439,(R Z7245 u88 88),Z3439,Z3439⟩⟩,⟨⟨Z473,(R (R Z4964 u14 14) u91 91),Z473,Z473⟩,⟨(R Z1787 u36 36),(R Z5612 u32 32),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2563,Z6751,Z2563,Z2563⟩,⟨Z3735,Z7499,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z714 7),(R Z5056 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1973,Z5771,Z1973,Z1973⟩,⟨Z2830,Z6888,Z2830,Z2830⟩,⟨(R Z4078 u14 14),(R Z7736 u28 28),(R Z4078 u14 14),(R Z4078 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4435 u32 32) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R (R Z5428 u29 29) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2188,Z6006,Z2188,Z2188⟩,⟨(R Z3118 u128 128),Z7147,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4651 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1579 u29 29),(R (R Z5520 u29 29) u32 32),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2425,(R Z6506 u88 88),Z2425,Z2425⟩,⟨Z3550,Z7283,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4983 u14 14) u32 32),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1854 100),(R (R Z5632 u32 32) u114 114),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2643,Z6786,Z2643,Z2643⟩,⟨Z3782,(R Z7530 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5226 u22 22) u29 29) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2010 71),(R Z5794 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2865 117),Z6910,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨(R Z4118 u14 14),(R Z7764 u28 28),(R Z4118 u14 14),(R Z4118 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4515,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5457 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,(R Z6126 u88 88),Z2254,Z2254⟩,⟨Z3257,Z7189,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z340 7),Z4698,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5552 u29 29) u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2459,Z6626,Z2459,Z2459⟩,⟨Z3633,(R Z7400 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z599,(R Z5014 u14 14),Z599,Z599⟩,⟨(R u100 Z1870 100),Z5716,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2667,Z6814,Z2667,Z2667⟩,⟨Z3835,(R Z7588 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R Z810 u76 76),(R Z5258 u22 22),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2051 u36 36),(R Z5817 u114 114),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z2925 u128 128),(R Z6999 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4227 u22 22),Z7852,(R Z4227 u22 22),(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4580,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z5475 u91 91) u107 107) u114 114),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R Z2321 u61 61),Z6270,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,(R Z7216 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4930 u14 14) u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,(R (R Z5574 u29 29) u114 114),Z1712,Z1712⟩,⟨Z2498,Z6726,Z2498,Z2498⟩,⟨Z3690,(R Z7448 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z679,(R Z5033 u14 14),Z679,Z679⟩,⟨Z1931,Z5752,Z1931,Z1931⟩,⟨(R u117 Z2749 117),Z6857,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3882,Z7629,Z3882,Z3882⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5276 u22 22),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u100 Z2073 100),(R Z5840 u114 114),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2956 121),(R Z7072 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4394 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R (R Z5302 u22 22) u114 114),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5958,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7104,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z293,(R Z4616 u107 107),Z293,Z293⟩,⟨Z1490,(R Z5506 u91 91),Z1490,Z1490⟩,⟨(R u126 Z2394 126),(R Z6406 u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,(R Z7253 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4969 u14 14) u29 29),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u100 Z1794 100),(R (R Z5617 u32 32) u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6755,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3756,(R Z7513 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5212 u22 22) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1977,(R Z5776 u114 114),Z1977,Z1977⟩,⟨(R Z2848 u53 53),Z6893,(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨(R Z4083 u14 14),(R Z7746 u28 28),(R Z4083 u14 14),(R Z4083 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4446 u32 32) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1064 117),(R (R Z5433 u32 32) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2200,Z6022,Z2200,Z2200⟩,⟨(R u126 Z3204 126),Z7156,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4666,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1588,(R Z5535 u29 29),Z1588,Z1588⟩,⟨Z2431,(R Z6526 u88 88),Z2431,Z2431⟩,⟨Z3569,Z7289,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4988 u14 14) u32 32),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u100 Z1858 100),(R (R Z5641 u32 32) u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2648,Z6793,Z2648,Z2648⟩,⟨Z3787,Z7549,Z3787,Z3787⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5233 u22 22) u29 29),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u71 Z2018 71),(R Z5799 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2876,Z6926,Z2876,Z2876⟩,⟨(R (R Z4198 u22 22) u29 29),(R Z7768 u28 28),(R (R Z4198 u22 22) u29 29),(R (R Z4198 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4535,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5462 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2279 100),Z6162,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7198,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4706,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1666 1),(R (R Z5557 u29 29) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6682,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,Z7409,Z3645,Z3645⟩⟩,⟨⟨Z629,(R Z5019 u14 14),Z629,Z629⟩,⟨(R Z1894 u53 53),(R Z5720 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u20 Z2673 20),(R Z6832 u88 88),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3858,(R Z7592 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5262 u22 22) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2056 u36 36),Z5822,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z2939 57),Z7040,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4586,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5481 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z6334,Z2334,Z2334⟩,⟨Z3380,Z7222,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4935 u14 14) u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1731,(R Z5584 u29 29),Z1731,Z1731⟩,⟨(R Z2505 u128 128),Z6734,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3707,Z7481,Z3707,Z3707⟩⟩,⟨⟨Z689,(R Z5037 u14 14),Z689,Z689⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5756 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6867,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨(R Z3915 u91 91),(R (R Z7691 u28 28) u88 88),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5280 u22 22) u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2080,Z5845,Z2080,Z2080⟩,⟨(R u121 Z2963 121),Z7082,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4339 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4415 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z983 20),(R Z5310 u22 22),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2167,Z5974,Z2167,Z2167⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7126 u88 88),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z297,(R Z4628 u114 114),Z297,Z297⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5511 u29 29) u32 32),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2404,Z6422,Z2404,Z2404⟩,⟨Z3503,Z7261,Z3503,Z3503⟩⟩,⟨⟨Z493,(R (R (R Z4973 u14 14) u29 29) u114 114),Z493,Z493⟩,⟨(R u100 Z1846 100),(R (R Z5622 u32 32) u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2619,Z6761,Z2619,Z2619⟩,⟨Z3760,(R Z7520 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5216 u22 22) u91 91) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1987 7),Z5782,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2854 117),Z6897,(R u117 Z2854 117),(R u117 Z2854 117)⟩,⟨(R Z4091 u14 14),(R Z7753 u28 28),(R Z4091 u14 14),(R Z4091 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4451 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R (R (R Z5437 u32 32) u91 91) u114 114),Z1121,Z1121⟩,⟨Z2213,Z6046,Z2213,Z2213⟩,⟨Z3211,Z7167,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z332 71),Z4671,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1600 u91 91),(R Z5541 u29 29),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2443,(R Z6550 u28 28),Z2443,Z2443⟩,⟨Z3575,(R Z7322 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z557 12),(R Z5005 u14 14),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1862 100),(R Z5652 u32 32),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2658,Z6801,Z2658,Z2658⟩,⟨Z3825,Z7561,Z3825,Z3825⟩⟩,⟨⟨Z798,(R (R (R Z5238 u22 22) u32 32) u107 107),Z798,Z798⟩,⟨(R u71 Z2023 71),(R (R Z5804 u107 107) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,(R Z6961 u28 28),Z2888,Z2888⟩,⟨(R (R Z4203 u22 22) u32 32),Z7829,(R (R Z4203 u22 22) u32 32),(R (R Z4203 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4558,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5466 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6194 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3326,(R Z7204 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z365 71),Z4732,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1692 65),(R Z5563 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6702,Z2482,Z2482⟩,⟨Z3663,Z7419,Z3663,Z3663⟩⟩,⟨⟨Z638,(R (R (R Z5023 u14 14) u107 107) u114 114),Z638,Z638⟩,⟨(R u117 Z1903 117),Z5729,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u20 Z2681 20),(R Z6840 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3862,(R Z7596 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z847 65),(R Z5267 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z2062 100),(R Z5827 u114 114),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2946 57),Z7049,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4595 u107 107),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1358,(R Z5487 u91 91),Z1358,Z1358⟩,⟨(R Z2345 u125 125),Z6354,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,(R Z7228 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4955 u14 14) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1736 u36 36),(R Z5600 u32 32),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2515 57),Z6743,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3713,Z7486,Z3713,Z3713⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5042 u14 14) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1957,Z5761,Z1957,Z1957⟩,⟨(R (R u117 Z2771 117) u125 125),Z6878,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨(R (R Z4056 u14 14) u22 22),(R (R Z7695 u28 28) u88 88),(R (R Z4056 u14 14) u22 22),(R (R Z4056 u14 14) u22 22)⟩⟩,⟨⟨(R u20 Z922 20),(R Z5285 u22 22),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u57 Z2095 57),Z5852,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7089,Z3018,Z3018⟩,(R (R Z4347 u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4360 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z5292 u22 22) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),(R Z5861 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R Z7096 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z286,(R Z4602 u107 107),Z286,Z286⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5494 u91 91) u114 114),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),Z6374,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,(R Z7241 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R (R (R Z4960 u14 14) u91 91) u114 114),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u100 Z1753 100),(R Z5609 u32 32),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),Z6748,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7496,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z707 7),(R Z5049 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1968,Z5767,Z1968,Z1968⟩,⟨(R u126 Z2813 126),Z6885,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4067 u14 14) u29 29),(R Z7727 u88 88),(R (R Z4067 u14 14) u29 29),(R (R Z4067 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4431 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5424 u29 29) u91 91),Z1023,Z1023⟩,⟨Z2185,Z5994,Z2185,Z2185⟩,⟨Z3106,(R Z7135 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z320 71),Z4644,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5516 u29 29) u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2411,(R (R Z6494 u28 28) u88 88),Z2411,Z2411⟩,⟨Z3519,Z7270,Z3519,Z3519⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4980 u14 14) u32 32),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1851 100),(R Z5629 u32 32),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2634,Z6780,Z2634,Z2634⟩,⟨Z3776,(R Z7527 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5222 u22 22) u29 29) u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1996 7),(R (R Z5790 u107 107) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2862 117),Z6904,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨(R Z4103 u14 14),(R Z7761 u28 28),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4466 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5454 u91 91),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2248,Z6094,Z2248,Z2248⟩,⟨Z3254,Z7184,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z337 7),(R Z4687 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1638,(R Z5548 u29 29),Z1638,Z1638⟩,⟨(R Z2452 u107 107),Z6586,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3613,(R Z7358 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5011 u14 14),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u100 Z1867 100),Z5712,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2664,(R Z6808 u28 28),Z2664,Z2664⟩,⟨Z3830,(R Z7581 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5244 u22 22) u32 32),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2044,(R Z5814 u107 107),Z2044,Z2044⟩,⟨Z2905,(R Z6993 u28 28),Z2905,Z2905⟩,⟨(R (R Z4218 u22 22) u107 107),Z7846,(R (R Z4218 u22 22) u107 107),(R (R Z4218 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4570,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5472 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6226,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z7211,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4927 u14 14) u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1701 65),(R Z5570 u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2491,(R Z6721 u28 28),Z2491,Z2491⟩,⟨Z3674,(R Z7440 u88 88),Z3674,Z3674⟩⟩,⟨⟨Z649,(R Z5029 u14 14),Z649,Z649⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨(R u100 Z2709 100),(R Z6845 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3875,Z7625,Z3875,Z3875⟩⟩,⟨⟨Z859,(R Z5272 u22 22),Z859,Z859⟩,⟨Z2070,Z5836,Z2070,Z2070⟩,⟨(R u121 Z2952 121),Z7068,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4326 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4371 u29 29) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z971 20),(R (R Z5298 u22 22) u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2145,Z5868,Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z7101,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z290,(R Z4610 u107 107),Z290,Z290⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5500 u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6394,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,(R Z7246 u88 88),Z3441,Z3441⟩⟩,⟨⟨Z484,(R (R Z4965 u14 14) u91 91),Z484,Z484⟩,⟨(R Z1788 u36 36),(R Z5614 u32 32),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2570,Z6752,Z2570,Z2570⟩,⟨Z3737,(R Z7501 u88 88),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5208 u22 22) u29 29) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1974,Z5772,Z1974,Z1974⟩,⟨Z2832,Z6889,Z2832,Z2832⟩,⟨(R Z4079 u14 14),(R Z7737 u28 28),(R Z4079 u14 14),(R Z4079 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4438 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1056 117),(R (R Z5429 u29 29) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2194,Z6010,Z2194,Z2194⟩,⟨(R Z3119 u128 128),Z7148,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4654,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1581,(R Z5532 u29 29),Z1581,Z1581⟩,⟨Z2426,(R Z6514 u88 88),Z2426,Z2426⟩,⟨Z3563,Z7285,Z3563,Z3563⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4984 u14 14) u32 32),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u100 Z1855 100),(R Z5633 u32 32),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2644,Z6789,Z2644,Z2644⟩,⟨Z3783,Z7541,Z3783,Z3783⟩⟩,⟨⟨Z758,(R (R Z5227 u22 22) u29 29),Z758,Z758⟩,⟨(R u71 Z2012 71),(R Z5795 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2866 117),Z6911,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨(R Z4119 u14 14),(R Z7765 u28 28),(R Z4119 u14 14),(R Z4119 u14 14)⟩⟩⟩,⟨⟨⟨Z88,Z4516,Z88,Z88⟩,⟨(R u7 Z1137 7),(R (R Z5458 u91 91) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2255 12),(R Z6130 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7191 u88 88),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4699,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z5553 u29 29) u107 107) u114 114),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2461,Z6638,Z2461,Z2461⟩,⟨Z3635,Z7404,Z3635,Z3635⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5015 u14 14) u114 114),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1871,(R Z5717 u107 107),Z1871,Z1871⟩,⟨Z2668,Z6815,Z2668,Z2668⟩,⟨Z3837,(R Z7589 u28 28),Z3837,Z3837⟩⟩,⟨⟨Z811,(R (R Z5259 u22 22) u107 107),Z811,Z811⟩,⟨(R Z2052 u36 36),Z5818,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2926 u88 88) u128 128),Z7024,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,(R (R Z4230 u22 22) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4582,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R (R Z5478 u91 91) u107 107),Z1235,Z1235⟩,⟨Z2328,Z6298,Z2328,Z2328⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4931 u14 14) u22 22) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1718,(R (R Z5575 u29 29) u114 114),Z1718,Z1718⟩,⟨(R Z2501 u128 128),Z6729,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3691,(R Z7449 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z680,(R Z5034 u14 14),Z680,Z680⟩,⟨Z1937,(R Z5753 u107 107),Z1937,Z1937⟩,⟨(R u117 Z2755 117),Z6858,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3883,Z7630,Z3883,Z3883⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5277 u22 22) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z2074 100),(R Z5841 u114 114),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2957 121),Z7078,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4334 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4399 u29 29) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z977 20),(R Z5304 u22 22),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5962,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z7105,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z294,(R Z4618 u107 107),Z294,Z294⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5507 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2401,(R Z6410 u28 28),Z2401,Z2401⟩,⟨Z3469,(R Z7254 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4970 u14 14) u29 29) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u100 Z1797 100),(R (R Z5618 u32 32) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6756,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3757,(R Z7515 u88 88),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5213 u22 22) u91 91) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1981 7),(R Z5777 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2850,Z6894,Z2850,Z2850⟩,⟨(R Z4084 u14 14),(R Z7750 u28 28),(R Z4084 u14 14),(R Z4084 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4447 u32 32) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5434 u32 32) u91 91) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2207,Z6026,Z2207,Z2207⟩,⟨(R u126 Z3205 126),Z7158,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4667,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1589,(R (R Z5536 u29 29) u114 114),Z1589,Z1589⟩,⟨Z2435,(R Z6530 u88 88),Z2435,Z2435⟩,⟨Z3570,Z7290,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4989 u14 14) u32 32),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u100 Z1859 100),(R Z5645 u32 32),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2649,(R Z6795 u88 88),Z2649,Z2649⟩,⟨Z3789,Z7550,Z3789,Z3789⟩⟩,⟨⟨Z787,(R (R Z5234 u22 22) u29 29),Z787,Z787⟩,⟨(R u71 Z2019 71),(R Z5800 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,(R Z6935 u88 88),Z2878,Z2878⟩,⟨(R (R Z4199 u22 22) u29 29),Z7823,(R (R Z4199 u22 22) u29 29),(R (R Z4199 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5463 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,Z6166,Z2280,Z2280⟩,⟨Z3317,Z7199,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),Z4707,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1672 1),(R (R Z5558 u29 29) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6690,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,(R Z7412 u88 88),Z3647,Z3647⟩⟩,⟨⟨Z631,(R Z5020 u14 14),Z631,Z631⟩,⟨(R Z1897 u53 53),(R Z5722 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u20 Z2675 20),(R Z6835 u88 88),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3859,(R Z7593 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z840 65),(R Z5263 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z2057 100),(R Z5823 u114 114),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2940 57),(R Z7042 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4243 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5482 u91 91) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2336,Z6338,Z2336,Z2336⟩,⟨Z3382,Z7223,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4936 u14 14) u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1732,(R Z5585 u29 29),Z1732,Z1732⟩,⟨(R Z2506 u128 128),Z6735,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3708,Z7482,Z3708,Z3708⟩⟩,⟨⟨Z693,(R Z5039 u14 14),Z693,Z693⟩,⟨Z1953,(R Z5758 u107 107),Z1953,Z1953⟩,⟨(R (R u117 Z2767 117) u125 125),Z6869,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨(R Z3939 u107 107),(R (R Z7692 u28 28) u88 88),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5282 u22 22) u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7084 u88 88),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4416 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z986 20),(R Z5311 u22 22),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7130 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4630,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1499 u125 125),(R (R (R Z5512 u29 29) u32 32) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2406,Z6430,Z2406,Z2406⟩,⟨Z3509,Z7262,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4974 u14 14) u29 29),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u100 Z1847 100),(R (R Z5624 u32 32) u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2620,Z6762,Z2620,Z2620⟩,⟨Z3761,(R Z7522 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5217 u22 22) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1990 7),Z5786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2855 117),Z6898,(R u117 Z2855 117),(R u117 Z2855 117)⟩,⟨(R Z4092 u14 14),(R Z7754 u28 28),(R Z4092 u14 14),(R Z4092 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4458 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5438 u32 32) u91 91),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨Z3231,Z7168,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z333 71),(R Z4674 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1601 u91 91),(R (R Z5542 u29 29) u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2448 u107 107),(R Z6554 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3578,Z7338,Z3578,Z3578⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5006 u14 14) u114 114),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u100 Z1863 100),(R Z5708 u107 107),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2660,Z6802,Z2660,Z2660⟩,⟨Z3826,Z7562,Z3826,Z3826⟩⟩,⟨⟨Z799,(R (R Z5239 u22 22) u32 32),Z799,Z799⟩,⟨Z2024,(R (R Z5805 u107 107) u114 114),Z2024,Z2024⟩,⟨Z2897,Z6969,Z2897,Z2897⟩,⟨(R Z4209 u22 22),Z7830,(R Z4209 u22 22),(R Z4209 u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4559,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5467 u91 91) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z6198,Z2295,Z2295⟩,⟨Z3328,(R Z7205 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4922 u14 14) u22 22) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1694 65),(R Z5564 u29 29),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,Z6710,Z2484,Z2484⟩,⟨Z3668,Z7421,Z3668,Z3668⟩⟩,⟨⟨Z641,(R (R Z5024 u14 14) u107 107),Z641,Z641⟩,⟨(R u117 Z1905 117),Z5730,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u20 Z2684 20),(R Z6841 u28 28),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3863,Z7614,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5268 u22 22) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2064,Z5829,Z2064,Z2064⟩,⟨(R u57 Z2947 57),Z7050,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4596 u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1363 u28 28),(R (R Z5488 u91 91) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6358 u88 88),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,Z7231,Z3388,Z3388⟩⟩,⟨⟨Z436,(R (R Z4956 u14 14) u91 91),Z436,Z436⟩,⟨(R u100 Z1739 100),(R Z5601 u32 32),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2516 57),Z6744,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3715,Z7488,Z3715,Z3715⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5044 u14 14) u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1959,(R Z5762 u114 114),Z1959,Z1959⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6879,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨(R (R Z4062 u14 14) u91 91),(R (R Z7696 u28 28) u88 88),(R (R Z4062 u14 14) u91 91),(R (R Z4062 u14 14) u91 91)⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5286 u22 22) u114 114),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u57 Z2102 57),(R Z5854 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),Z7090,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4348 u91 91) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29780 ok29780)
