import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s29329 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235426332) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 1117018059967332392) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 9150612004428334268512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 909834881834975254) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 918839886428602432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1116992771199549494) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 1130507969470382092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 8191264189316566958122) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 774704901707366428) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161190) (lf 15704342586) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321755) (lf 1130500274633703462) (lf 6510321755) (lf 6510321755)) (lf 3227925)) (node (node (lf 720662262378037388) (lf 1080958476085461032) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1614019) (lf 8634103159368411021388) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 7453250292487068925960) (lf 15504007331) (lf 15504007331)) (lf 3260741))) (node (node (node (lf 1335443) (lf 10470121500) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 981879282807029804) (lf 2751782921) (lf 2751782921)) (node (lf 12249124504285601153092) (lf 131956697071716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856929839) (lf 7453340374375221149722) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647185) (lf 1080973871060746312) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 8412679167994082541622) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856315822162) (lf 137999446966294) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 892989) (lf 999910180299456586) (lf 892989) (lf 892989))) (node (node (lf 14563844233) (lf 1116978477548388380) (lf 14563844233) (lf 14563844233)) (node (lf 94905178115550791936065562) (lf 9150593972437638709312) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101304989) (lf 909820591069544490) (lf 15101304989) (lf 15101304989)) (lf 3178785)) (node (node (lf 10805829787) (lf 119852807700520) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 117661971955796) (lf 117111478853827) (lf 117111478853827)) (node (lf 65428391780391) (lf 7453205258689818394636) (lf 65428391780391) (lf 65428391780391)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 864785695783780396) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 8855355984270085161004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1504262754990153802) (lf 138001460928574) (lf 1504262754990153802) (lf 1504262754990153802)) (node (lf 16175194289) (lf 792724797103849508) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473613) (lf 1008923973604081750) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 128655075131446) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384981) (lf 138001058578458) (lf 14564384981) (lf 14564384981)) (lf 1157561459784024256)) (node (node (lf 50031738707987) (lf 112160655638556) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 116561655005256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926708973726) (lf 111063023444042) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326251)) (node (node (lf 10625756967207516225552) (lf 954875276826345512) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172895966150788) (lf 8855491114249139077204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584129097) (lf 1071957875780075532) (lf 7584129097) (lf 7584129097)) (lf 3457381))) (node (node (node (lf 1138699) (lf 963870385144250422) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 9150611975841031946284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107603027) (lf 909801899774525448) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 882806693175001126) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 1458324) (lf 1117009263874179130) (lf 1458324) (lf 1458324)) (node (lf 52232909905947) (lf 909815093511405600) (lf 52232909905947) (lf 52232909905947)) (lf 3227913)) (node (node (lf 15944730714125) (lf 8855446047466539712540) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 128656283091016) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304993) (lf 1130534361910591562) (lf 15101304993) (lf 15101304993)) (lf 3506491)) (node (node (lf 2885984291) (lf 1080981565829988392) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 8855473100950141190230) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133265261609034) (lf 7453340371076686266388) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 864776894657298439) (lf 286727) (lf 286727)) (node (lf 88859811120685952419553286) (lf 1117019159478976552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 8855491120846208843872) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726117) (lf 972862187813240858) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293082253) (lf 1026926277485690944) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 105565330604086) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 137998641578004) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693419988264583256) (lf 7453340386469849055280) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295474325) (lf 9150359765465805717532) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 9150485886046581620800) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 1130507971215212582) (lf 6510321749) (lf 6510321749)) (lf 3211543)) (node (node (lf 990879889489035404) (lf 864791188308672552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663171) (lf 8634112166567665778764) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 909828288926007304) (lf 6778560549) (lf 6778560549)) (lf 3244363))) (node (node (node (lf 1089541) (lf 105562444922920) (lf 1089541) (lf 1089541)) (node (lf 3288670217) (lf 1116987273641410604) (lf 3288670217) (lf 3288670217)) (node (lf 13758980293) (lf 128658296356966) (lf 13758980293) (lf 13758980293)) (node (lf 13503521126143398363182) (lf 8781559990880253329434) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 1026932874555457612) (lf 647215) (lf 647215)) (node (lf 62125695672361) (lf 9150566945342316298294) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348821) (lf 138000520839190) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056429) (lf 7453367415764194721854) (lf 2056429) (lf 2056429))) (node (node (lf 14564139169) (lf 8412580074508629049372) (lf 14564139169) (lf 14564139169)) (node (lf 4362575917) (lf 8855473088855513284672) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 14966579355) (lf 981890277923356712) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 8412724220483030745172) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 828753600296828940) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 1008900883859898412) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 15101173905) (lf 1130480481410842632) (lf 15101173905) (lf 15101173905)) (node (lf 974931) (lf 909820588183601188) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 1008926172627337306) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 918839882200645690) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885015) (lf 909811795379175450) (lf 16711885015) (lf 16711885015)) (lf 3219847)) (node (node (lf 85232590957989897410068490) (lf 8855392004271011168284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935485086) (lf 9150593976835685220424) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 138004682702958) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 15100813471) (lf 1117004865827602472) (lf 15100813471) (lf 15100813471)) (node (lf 15503909059) (lf 131955623329876) (lf 15503909059) (lf 15503909059)) (node (lf 6778593321) (lf 8191264172823892541452) (lf 6778593321) (lf 6778593321)) (lf 3391851))) (node (node (node (lf 614411) (lf 1035927979182309430) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1130534357481406472) (lf 14430150867) (lf 14430150867)) (node (lf 958565) (lf 1071957877524906022) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 1080992562758418538) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680279) (lf 14362001466) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961242) (lf 1130525562998865952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195149)) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 8265096220299510841420) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 7453151213295266594824) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277119)) (node (node (lf 6644129827) (lf 1053962166686400552) (lf 6644129827) (lf 6644129827)) (node (lf 14564270277) (lf 8634085152666482901082) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234498218) (lf 909815090625380374) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 548899) (lf 548899)) (node (lf 126456052375714) (lf 15704342568) (lf 126456052375714) (lf 126456052375714)) (node (lf 1053954476615417994) (lf 136354475212896) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175177933) (lf 828755800259641370) (lf 16175177933) (lf 16175177933))) (node (node (lf 6346382602072256233604) (lf 12885426187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217428) (lf 1130494775867523092) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905708208312) (lf 8781560002974881234992) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10256777044239291965458) (lf 8633895967397272535068) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16711688377) (lf 9150539929242110165056) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 1130514568285077542) (lf 6241820701) (lf 6241820701)) (lf 3162395)) (node (node (lf 4228128799) (lf 1008906378532012072) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128323) (lf 8855491109851092566092) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369781444) (lf 7453367386077380771848) (lf 15369781444) (lf 15369781444)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 126453166161960) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 8412580083304722071596) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758931085) (lf 9150666053121420951658) (lf 13758931085) (lf 13758931085)) (node (lf 131957436268774) (lf 828755800662294560) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1433745) (lf 13691347020) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 123157516910646) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 138003608223766) (lf 66526963769431) (lf 66526963769431)) (lf 1941725)) (node (node (lf 118759605141652) (lf 7527172387765978988572) (lf 118759605141652) (lf 118759605141652)) (node (lf 35738356244535) (lf 9150639008433912496192) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 1130507971886301232) (lf 52232909938767) (lf 52232909938767)) (lf 3227943)) (node (node (lf 53328528793629) (lf 1116998268757737512) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907571875973) (lf 9150593983432754987092) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040425) (lf 828755799320117260) (lf 6913040425) (lf 6913040425)) (lf 3318163))) (node (node (node (lf 1122313) (lf 1080958477897957420) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 117659287601196) (lf 59926672416811) (lf 59926672416811)) (node (lf 16175079569) (lf 1130491476527284232) (lf 16175079569) (lf 16175079569)) (node (lf 2056439) (lf 882809985133166628) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 1080983766665396314) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 1080969471201902650) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 1130534358689366042) (lf 16711885013) (lf 16711885013)) (lf 3285391)) (node (node (lf 8043492070650799079562) (lf 117658213859356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356260913) (lf 8855464086054305038408) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348640) (lf 999903578733396030) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3309873)) (node (node (lf 106113677893777) (lf 1008922871206674472) (lf 106113677893777) (lf 106113677893777)) (node (lf 15436792008) (lf 119861129461846) (lf 15436792008) (lf 15436792008)) (node (lf 8120770601) (lf 7453205263087864905748) (lf 8120770601) (lf 8120770601)) (lf 3285391))) (node (node (node (lf 1663115) (lf 105557411708935) (lf 1663115) (lf 1663115)) (node (lf 129753983303820) (lf 9150666019036560490540) (lf 129753983303820) (lf 129753983303820)) (node (lf 14698602707) (lf 720652914447876108) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 8191264187117543702566) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220755) (lf 16107266160) (lf 1220755) (lf 1220755)) (node (lf 65425170161687) (lf 1053965465221333050) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245066907) (lf 96765278027812) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 85837127663780156267462668) (lf 9150638988642703196188) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 9150548943038434689100) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181492323) (lf 747672307484622856) (lf 7181492323) (lf 7181492323)) (lf 3440961)) (node (node (lf 12013887651) (lf 1035951066443415592) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 9150621008329054142554) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 792726996127137814) (lf 1941613) (lf 1941613)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 1026906486276390940) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 8412535047308448284716) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 8855491123045232099428) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 882806692369694746) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 1008916277022687304) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 8855392018564662329398) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 1130514567077117972) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 999903583229689918) (lf 1007707) (lf 1007707))) (node (node (lf 10805747849) (lf 918820090991296540) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 117660629778496) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1130500274902138922) (lf 14832853197) (lf 14832853197)) (lf 3293467)) (node (node (lf 6375596059) (lf 1080963973643681832) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 136353133035596) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024039) (lf 6272586616372495335436) (lf 6913024039) (lf 6913024039)) (lf 3375445))) (node (node (node (lf 2483200005) (lf 327687) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 7822338316140471222316) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854107422429315212) (lf 16845283350) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 909828290536620064) (lf 1974385) (lf 1974385))) (node (node (lf 95668115996810) (lf 1026937272601968724) (lf 95668115996810) (lf 95668115996810)) (node (lf 106114751783085) (lf 8855473083357955145782) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 1130494776270176282) (lf 66526426865737) (lf 66526426865737)) (lf 17249018049)) (node (node (lf 32437539397651) (lf 8265060165114212745244) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576148511) (lf 136352327729216) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195735) (lf 1130525564072607792) (lf 123710025195735) (lf 123710025195735)) (lf 3195179)) (node (node (lf 53330676293649) (lf 1053952271081603112) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167502018) (lf 125358553464916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121016393) (lf 855785093665898508) (lf 8121016393) (lf 8121016393)) (lf 3473761))) (node (node (node (lf 9740205152082650513412) (lf 864791193341919286) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429389968) (lf 1130500272620437512) (lf 131956429389968) (lf 131956429389968)) (node (lf 2056419) (lf 7453250308979743342630) (lf 2056419) (lf 2056419))) (node (node (lf 1450129) (lf 1053965467436007520) (lf 1450129) (lf 1450129)) (node (lf 12282388643) (lf 13422362682) (lf 12282388643) (lf 12282388643)) (node (lf 9150593986187843240136) (lf 1130500274231050272) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3547567)) (node (node (lf 1286173) (lf 9150566931048665137180) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779502624) (lf 9150620998433449492552) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025179297) (lf 1130525565414785092) (lf 123710025179297) (lf 123710025179297)) (lf 3522871)) (node (node (lf 15101075617) (lf 1117009263874179112) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 123159664394326) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 7453250299084138692628) (lf 61030076801099) (lf 61030076801099)) (lf 3359091))) (node (node (node (lf 42333143965709) (lf 128652189450298) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719399) (lf 963870381587251254) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1130496974353940492) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 7453277332776530870314) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 1053928081825529884) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 1117019159478976570) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029609626) (lf 138002265882660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293455)) (node (node (lf 86322065875085) (lf 94561892663336) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 119860458373196) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 909801896485879816) (lf 15369789635) (lf 15369789635)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 15033172008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 128657491050586) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 104465953177622) (lf 7315742765) (lf 7315742765)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 15301640232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 125359358771296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 7453205266386399789082) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 954868683447631936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 12214288438) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 1130514566540247052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 855785096081817648) (lf 16577650871) (lf 16577650871))) (node (node (lf 1745045) (lf 7084324429206577840156) (lf 1745045) (lf 1745045)) (node (lf 12953526455) (lf 16107044922) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 101166210785318) (lf 6241869909) (lf 6241869909)) (lf 3277077)) (node (node (lf 990879889489084564) (lf 1116987273641295912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 8855464088253328293964) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 828759097586614280) (lf 15772442819) (lf 15772442819)) (lf 3342661))) (node (node (node (lf 1597587) (lf 94567328481320) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 1026915279751823404) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285601153036) (lf 136354743648356) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856897103) (lf 8191210137324945391642) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 385035) (lf 954875280517398604) (lf 385035) (lf 385035)) (node (lf 35737416622121) (lf 8855401025763917086774) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967054551) (lf 16844619798) (lf 14967054551) (lf 14967054551)) (node (lf 761917) (lf 1071967774337515594) (lf 761917) (lf 761917))) (node (node (lf 14564139157) (lf 10469457948) (lf 14564139157) (lf 14564139157)) (node (lf 4362575931) (lf 123158187999296) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 909820591472197674) (lf 14832804045) (lf 14832804045)) (lf 3211553)) (node (node (lf 12819112095) (lf 131948912001064) (lf 12819112095) (lf 12819112095)) (node (lf 125907571876035) (lf 8634058127770183745620) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911075) (lf 855760899175383052) (lf 16040911075) (lf 16040911075)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 954857688331354156) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438154) (lf 9150503889449974857772) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15101173961) (lf 138002266234954) (lf 15101173961) (lf 15101173961)) (node (lf 16175177905) (lf 101166210138148) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214731785) (lf 1026938372113596502) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 131953610063926) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272279) (lf 1130507970409906202) (lf 15101272279) (lf 15101272279)) (lf 3162371)) (node (node (lf 85231410240267290920763402) (lf 8265096193911231774748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 117661166649416) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269373598) (lf 138002266783818) (lf 123160269373598) (lf 123160269373598)) (lf 3391789)) (node (node (lf 10805829789) (lf 1008918473160097832) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167501956) (lf 9150639019429028773972) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584129065) (lf 7453340366678639755276) (lf 7584129065) (lf 7584129065)) (lf 3506533))) (node (node (node (lf 106507) (lf 981884783653765174) (lf 106507) (lf 106507)) (node (lf 90673421238057828838834188) (lf 125355869110316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5704933443) (lf 1130514566271811592) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 15301959780) (lf 5570256915) (lf 5570256915)) (node (lf 1507476) (lf 14227767354) (lf 1507476) (lf 1507476)) (node (lf 52232909840411) (lf 909815093914058784) (lf 52232909840411) (lf 52232909840411)) (lf 3260681)) (node (node (lf 51129237069845) (lf 9150593952646429409308) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691389089) (lf 9150666034429723279432) (lf 106115691389089) (lf 106115691389089)) (node (lf 17248821465) (lf 1130525566756962392) (lf 17248821465) (lf 17248821465)) (lf 3522875)) (node (node (lf 2886000675) (lf 1117010363385823272) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 9150621006130030886998) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176133265261412394) (lf 7453367392674450538516) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 864776899690758172) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 15435874344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 9150639026026098540640) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726093) (lf 828753601236353050) (lf 15906726093) (lf 15906726093))) (node (node (lf 95118293049477) (lf 1035933476740448320) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 7896107283534492270646) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 1130488178797658132) (lf 119311307415701) (lf 119311307415701)) (node (lf 140754200477912) (lf 8781505959779352690736) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14295408773) (lf 94568469331996) (lf 14295408773) (lf 14295408773)) (node (lf 1581241) (lf 109964048269376) (lf 1581241) (lf 1581241)) (node (lf 6510321741) (lf 1130511269750145062) (lf 6510321741) (lf 6510321741)) (lf 3227927)) (node (node (lf 1302559) (lf 918834384642424872) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8855473095452583051340) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 972878683709308936) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260747))) (node (node (node (lf 872488965) (lf 112159514787880) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 11543199788) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 9150666050922397696102) (lf 13758980237) (lf 13758980237)) (node (lf 132507192090855) (lf 909815090625413152) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81605370723245044590002182) (lf 1035940073810214988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 119858981978166) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 16845832214) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056413) (lf 8781623067663315697738) (lf 2056413) (lf 2056413))) (node (node (lf 14564139145) (lf 8633941003393546321948) (lf 14564139145) (lf 14564139145)) (node (lf 4362575901) (lf 9150620994035402981440) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 1130534359763107882) (lf 53332690034775) (lf 53332690034775)) (lf 3227941)) (node (node (lf 14966841503) (lf 1035933474257109032) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 8486511196778003169364) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584145509) (lf 7010510422517748121612) (lf 7584145509) (lf 7584145509)) (lf 3211615))) (node (node (node (lf 73735) (lf 1026915282369413164) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915729) (lf 1130484879457419272) (lf 16174915729) (lf 16174915729)) (node (lf 974899) (lf 909823886718533668) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1026940571136852058) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 981890277923356730) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622493385) (lf 1130514567479771162) (lf 123709622493385) (lf 123709622493385)) (lf 3227907)) (node (node (lf 120407194837147) (lf 9150539909450900865052) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144030826654) (lf 123158724870216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 1130511271360757822) (lf 53332690018337) (lf 53332690018337)) (lf 3211569)) (node (node (lf 10805813393) (lf 13690830888) (lf 10805813393) (lf 10805813393)) (node (lf 14362935490) (lf 136353669906516) (lf 14362935490) (lf 14362935490)) (node (lf 8121098313) (lf 8781559983183671934988) (lf 8121098313) (lf 8121098313)) (lf 3441003))) (node (node (node (lf 1155211) (lf 1053942377691824182) (lf 1155211) (lf 1155211)) (node (lf 96768634470540) (lf 8855491092258906521644) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698586323) (lf 1130484879725854732) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 7453340380972290916390) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 1117021359777448042) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1053962166686400570) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 1130534359092019232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244301)) (node (node (lf 33537319477261) (lf 8855473069064303984668) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197630113) (lf 8412670172889455689804) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859683) (lf 909801896485765128) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 11476983971) (lf 1117012562409111592) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 9150593986731289870426) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 111055640756246) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856091493089308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052433063) (lf 1117024657037197352) (lf 126456052433063) (lf 126456052433063)) (node (lf 1053962173263995018) (lf 8855473108646722584676) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175177901) (lf 7453250302382673575962) (lf 16175177901) (lf 16175177901))) (node (node (lf 7526974222789667537028) (lf 12886040640) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 8855355989767643299894) (lf 11745452199) (lf 11745452199)) (node (lf 972894631594852500) (lf 1130496974890811412) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140754200232120) (lf 882809992917844030) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10256777044238822162438) (lf 9150404801462079504412) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638710399003) (lf 116561118134336) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241755165) (lf 1130522264866586662) (lf 6241755165) (lf 6241755165)) (lf 3195163)) (node (node (lf 6375612447) (lf 1026920777309929512) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 9150639015030982262860) (lf 55531042021443) (lf 55531042021443)) (node (lf 129757741859012) (lf 8781559980984648679432) (lf 129757741859012) (lf 129757741859012)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 128652189450280) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 8855301941074556616748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 131957099724906) (lf 14832738445) (lf 14832738445)) (node (lf 131957436268718) (lf 7453250305681208459296) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1302667) (lf 963886877818667092) (lf 1302667) (lf 1302667)) (node (lf 91882494582086001678942224) (lf 8634103147273783115830) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882121) (lf 138004682096662) (lf 66526426882121) (lf 66526426882121)) (lf 140754267504860)) (node (node (lf 118759605043336) (lf 9150485866255372320796) (lf 118759605043336) (lf 118759605043336)) (node (lf 35738356244527) (lf 128655746220096) (lf 35738356244527) (lf 35738356244527)) (node (lf 105784551419033653416149022) (lf 1130511270421233712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711)) (node (node (lf 35736342732817) (lf 12885426216) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377247941) (lf 123159530176596) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121098343) (lf 7010528436916257636364) (lf 8121098343) (lf 8121098343)) (lf 3375457))) (node (node (node (lf 9740061023700435124228) (lf 11543863340) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 8265123224305089069100) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429390024) (lf 137997836386312) (lf 131956429390024) (lf 131956429390024)) (node (lf 2023651) (lf 909831583300042788) (lf 2023651) (lf 2023651))) (node (node (lf 1187977) (lf 14630871130) (lf 1187977) (lf 1187977)) (node (lf 1499315) (lf 1116998268757737530) (lf 1499315) (lf 1499315)) (node (lf 15101272265) (lf 137999446999072) (lf 15101272265) (lf 15101272265)) (lf 3293443)) (node (node (lf 981871590655615114) (lf 8265123215508996046876) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356260897) (lf 9150611991234194735176) (lf 35738356260897) (lf 35738356260897)) (node (lf 1585320401323098144) (lf 1130525565012131902) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3359031)) (node (node (lf 123705863938193) (lf 1026937269984591912) (lf 123705863938193) (lf 123705863938193)) (node (lf 15436792002) (lf 8412724221582542372950) (lf 15436792002) (lf 15436792002)) (node (lf 61030211084363) (lf 909808493555646484) (lf 61030211084363) (lf 61030211084363)) (lf 3309935))) (node (node (node (lf 1155085) (lf 105562444922938) (lf 1155085) (lf 1155085)) (node (lf 129754184654988) (lf 131952938975276) (lf 129754184654988) (lf 129754184654988)) (node (lf 14430134467) (lf 1130491476795719692) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 8781559997477323096102) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 16644137080) (lf 14295408787) (lf 14295408787)) (node (lf 65424633159703) (lf 1117015860944044090) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 138000520839204) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 85837127663781805736230924) (lf 128653330300956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231053472) (lf 8634058123372137234508) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6913024067) (lf 792708304429416456) (lf 6913024067) (lf 6913024067)) (lf 3473729)) (node (node (lf 15235113123) (lf 1053965465221333032) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 126458467762266) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194667) (lf 101166478606358) (lf 7584194667) (lf 7584194667)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 1035913685531148316) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 9150404810258172526636) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 9150639028225121796196) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 909828290133966874) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 1026930675532202056) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 9150539923744552026166) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 1130525562193559572) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 1071961177267748926) (lf 1007675) (lf 1007675))) (node (node (lf 12416458901) (lf 981870486714007580) (lf 12416458901) (lf 12416458901)) (node (lf 32439015923739) (lf 8634058116775067467840) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 138001058709546) (lf 14832853149) (lf 14832853149)) (lf 3391773)) (node (node (lf 4228112407) (lf 1116992771199516712) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 8412679184486756958292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 828747003226963980) (lf 7449927719) (lf 7449927719)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 1138728) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 8265060173910305767468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 137999850315814) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946225) (lf 1071957877122252832) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187857) (lf 1053958870366240852) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 9150620988537844842550) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 765696606900404250) (lf 66526963769417) (lf 66526963769417)) (lf 17248952545)) (node (node (lf 50029725442067) (lf 8412634117704157593628) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 8265060189303468556360) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 1130534360165761072) (lf 123710025195679) (lf 123710025195679)) (lf 3244331)) (node (node (lf 10625612834976808796176) (lf 1080973869248479272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7822338331541218279556) (lf 8855473099850629562452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121016361) (lf 882806691430170636) (lf 8121016361) (lf 8121016361)) (lf 3490145))) (node (node (node (lf 9740205152083120300038) (lf 900819990360948790) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 59926672416805) (lf 123156845821996) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429357200) (lf 138001058430984) (lf 131956429357200) (lf 131956429357200)) (node (lf 2056403) (lf 828759099599880230) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 15033524320) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1053954470104891450) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 138001058627616) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 18143888236565) (lf 119857237147676) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047702576) (lf 126457259802696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821471) (lf 1130534361507938372) (lf 17248821471) (lf 17248821471)) (lf 3359035)) (node (node (lf 8265006124671624773776) (lf 14227767336) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899512329) (lf 8855464093750886432854) (lf 4899512329) (lf 4899512329)) (node (lf 61030076801067) (lf 7453277320681902964756) (lf 61030076801067) (lf 61030076801067)) (lf 3391859))) (node (node (node (lf 42334217707533) (lf 131950724382778) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228259887) (lf 981884780365168694) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 1130500272888872972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 909828291207708714) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286293) (lf 1080949679992406044) (lf 1286293) (lf 1286293)) (node (lf 9076653869361651925158) (lf 15435874362) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 138003608223780) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326223)) (node (node (lf 88521223348365) (lf 864785690750451752) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570650179) (lf 8412724216084984234060) (lf 5570650179) (lf 5570650179)) (node (lf 15369789603) (lf 6494001586253917896712) (lf 15369789603) (lf 15369789603)) (lf 3457347)) (node (node (lf 1368103) (lf 1035953265466703912) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 131956025983066) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 111063023042582) (lf 7584194661) (lf 7584194661)) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 819740903416971292) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1053968763756265512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 8855473106447699329120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 101165404815386) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098442) (lf 981890281211904064) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 7379562420672666271798) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 1130525561656688652) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117028512710705334) (lf 909828291610361904) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537312389) (lf 8043555121041219354652) (lf 10537312389) (lf 10537312389)) (node (lf 1515703) (lf 16643981370) (lf 1515703) (lf 1515703)) (node (lf 6241869901) (lf 101166210834470) (lf 6241869901) (lf 6241869901)) (lf 3326229)) (node (node (lf 990879889489084556) (lf 11543085096) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 7453277314084833198088) (lf 15772442787) (lf 15772442787)) (lf 3162443))) (node (node (node (lf 1597603) (lf 100064886702120) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 1053936877918699564) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939107644646129676) (lf 8855491124144743727206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076833871) (lf 7453367395972985421850) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385055) (lf 981896878281670732) (lf 385055) (lf 385055)) (node (lf 62126769446959) (lf 9150548930943806783542) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568621101266) (lf 137999849668630) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020074998952721350716) (lf 1071975470918910040) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12416458889) (lf 7527136358968959959068) (lf 12416458889) (lf 12416458889)) (node (lf 4094124077) (lf 8855464081656258527296) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1130514568553513002) (lf 14832803997) (lf 14832803997)) (lf 3244321)) (node (node (lf 14966595743) (lf 136347495383080) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 9150566961834990714964) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 882782497342259212) (lf 16577847527) (lf 16577847527)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 981879282806915079) (lf 10000375941) (lf 10000375941)) (node (lf 1053936882281627786) (lf 112161729380396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16174915785) (lf 138003608412254) (lf 16174915785) (lf 16174915785)) (node (lf 17248952497) (lf 909818389160312868) (lf 17248952497) (lf 17248952497))) (node (node (lf 3288473609) (lf 1053959969877868630) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 136351656640566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136903762043081) (lf 1130511268944838682) (lf 136903762043081) (lf 136903762043081)) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 8412670146501176623132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 8634058121173113978952) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269340830) (lf 138003206307928) (lf 123160269340830) (lf 123160269340830)) (lf 3457325)) (node (node (lf 123705863954589) (lf 1053954470104891432) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503794371) (lf 128657088397396) (lf 15503794371) (lf 15503794371)) (node (lf 8121000009) (lf 7453367388276404027404) (lf 8121000009) (lf 8121000009)) (lf 3539301))) (node (node (node (lf 221195) (lf 1008906381418037302) (lf 221195) (lf 221195)) (node (lf 90673421238059478307602444) (lf 8855473077860397006892) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107619411) (lf 1130522262853320712) (lf 6107619411) (lf 6107619411)) (node (lf 1126035161941164210) (lf 972878685722574886) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403094675) (lf 1080990363735162982) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1053959967663112250) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1130514567882424352) (lf 50033349713947) (lf 50033349713947)) (lf 3293449)) (node (node (lf 33537051025421) (lf 123155772080156) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115691323553) (lf 131954818023496) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101272225) (lf 1130534363252768862) (lf 15101272225) (lf 15101272225)) (lf 3211583)) (node (node (lf 3422871587) (lf 14362001448) (lf 3422871587) (lf 3422871587)) (node (lf 1777865) (lf 128657222615126) (lf 1777865) (lf 1777865)) (node (lf 109412288167125515646877738) (lf 101165404733462) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 900805696709787676) (lf 286739) (lf 286739)) (node (lf 100067236438178) (lf 1080992560946429992) (lf 100067236438178) (lf 100067236438178)) (node (lf 129207314768067) (lf 128657893703776) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726061) (lf 7453232287984164061210) (lf 15906726061) (lf 15906726061))) (node (node (lf 112710479093893) (lf 1053947875249963072) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 8265042165009354391606) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1130491477332590612) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477880) (lf 7453367408067613327408) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256632915856606773254) (lf 819740897981153308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 8043699256020504772672) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 909818392046288934) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 2214846491) (lf 954863182198259752) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 9150621000632472748108) (lf 15235375299) (lf 15235375299)) (node (lf 129757741859012) (lf 1071957875511640072) (lf 129757741859012) (lf 129757741859012)) (lf 3375437))) (node (node (node (lf 1409359877) (lf 119856096297000) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 7379562415175108132908) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 131956831289446) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 828753601639006240) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187979) (lf 1053954472319729740) (lf 1187979) (lf 1187979)) (node (lf 35737416572945) (lf 8855446061760190873654) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882133) (lf 138001460477974) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105581) (lf 8781650089261079969866) (lf 2105581) (lf 2105581))) (node (node (lf 101165808386184) (lf 9150449837458353291292) (lf 101165808386184) (lf 101165808386184)) (node (lf 4094009373) (lf 126456722931776) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034767) (lf 138001058758704) (lf 53332690034767) (lf 53332690034767)) (lf 3162407)) (node (node (lf 999903581619609754) (lf 1053947873035026472) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125908377215173) (lf 8634085149367948017748) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016421) (lf 7453232280287582666764) (lf 8121016421) (lf 8121016421)) (lf 3244383))) (node (node (node (lf 188423) (lf 1035922481624170540) (lf 188423) (lf 188423)) (node (lf 33538393350187) (lf 116559775957036) (lf 33538393350187) (lf 33538393350187)) (node (lf 16175079625) (lf 137997836271624) (lf 16175079625) (lf 16175079625)) (node (lf 1007699) (lf 104465953177636) (lf 1007699) (lf 1007699))) (node (node (lf 11879456909) (lf 1035947770391609434) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 1026926274868150330) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272277) (lf 1130522264061280282) (lf 15101272277) (lf 15101272277)) (lf 3252619)) (node (node (lf 120407060603027) (lf 116558702215196) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015575691422) (lf 8486529204579442917448) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457348696) (lf 1130514569895690302) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244337)) (node (node (lf 12953329821) (lf 963886874261880872) (lf 12953329821) (lf 12953329821)) (node (lf 15436677314) (lf 8634058128869695373398) (lf 15436677314) (lf 15436677314)) (node (lf 8121098281) (lf 909808493555531796) (lf 8121098281) (lf 8121098281)) (lf 3457387))) (node (node (node (lf 1269899) (lf 1080963975456096310) (lf 1269899) (lf 1269899)) (node (lf 129754184655018) (lf 9150638997438796218412) (lf 129754184655018) (lf 129754184655018)) (node (lf 14295916739) (lf 137998104707084) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 7453367402570055188518) (lf 2023543) (lf 2023543))) (node (node (lf 1243008891726479364) (lf 15704612970) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 34638307581975) (lf 1117012562409111610) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 137999849668644) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260685)) (node (node (lf 85837127663781805736280084) (lf 9150620974244193681436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194036617376) (lf 9150539935839179931724) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913040483) (lf 7453178234893030866952) (lf 6913040483) (lf 6913040483)) (lf 3375425)) (node (node (lf 12013854883) (lf 14630469672) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 123159932829786) (lf 14564270217) (lf 14564270217)) (node (lf 9224435015574619766954) (lf 101166210138134) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 981870490002604060) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 16107044904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058123378647646346) (lf 9150621013826612281444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676941) (lf 7969759136447480545306) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 918844284475113544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 9150503894947532996662) (lf 12819226795) (lf 12819226795)) (node (lf 990909030104334484) (lf 1130500273425743892) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056315) (lf 909831590682116158) (lf 2056315) (lf 2056315))) (node (node (lf 10256777044239291965446) (lf 100066027552796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 33539064422427) (lf 8265105220901695832128) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305051) (lf 1130525563401519142) (lf 15101305051) (lf 15101305051)) (lf 3244315)) (node (node (lf 2080595991) (lf 1035927976698888232) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 128656551526476) (lf 46734412161093) (lf 46734412161093)) (node (lf 15839568068) (lf 7453151215494289850380) (lf 15839568068) (lf 15839568068)) (lf 3539277))) (node (node (node (lf 2483134469) (lf 131950724382760) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 136355146301546) (lf 15906480269) (lf 15906480269)) (node (lf 131957436235950) (lf 7453277327278972731424) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433739) (lf 981901276328181844) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 8855464076158700388406) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287332425) (lf 1130491477735243802) (lf 53332287332425) (lf 53332287332425)) (lf 17249018097)) (node (node (lf 118759605141640) (lf 7822338307344378200092) (lf 118759605141640) (lf 118759605141640)) (node (lf 35738356211759) (lf 9150666030031676768320) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 1130514568956166192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309863)) (node (node (lf 53328528777233) (lf 1026930672914726952) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 8855464092651374805076) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584145481) (lf 7453250294686092181516) (lf 7584145481) (lf 7584145481)) (lf 3408225))) (node (node (node (lf 9740205138888510980100) (lf 100059450884103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 8634058105779951190060) (lf 33538124898317) (lf 33538124898317)) (node (lf 123158994157712) (lf 1130494775062216712) (lf 123158994157712) (lf 123158994157712)) (node (lf 2023635) (lf 909834881834975268) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1026943869671735392) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 12885426234) (lf 1466531) (lf 1466531)) (node (lf 16711950553) (lf 1130494776672829472) (lf 16711950553) (lf 16711950553)) (lf 3318163)) (node (node (lf 981870491076804746) (lf 8634058096983858167836) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356162593) (lf 125357748158536) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 1130534361105285182) (lf 15101321437) (lf 15101321437)) (lf 3408183)) (node (node (lf 123708011454621) (lf 1035944469373550632) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 8634085150467459645526) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 828753600833699860) (lf 61030211084331) (lf 61030211084331)) (lf 3342703))) (node (node (node (lf 24740152582149) (lf 119856096297018) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 137998104821772) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 828759099868315690) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312403) (lf 774704900767809564) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 15033172026) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675210) (lf 16845832228) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244303)) (node (node (lf 88521223397525) (lf 136349911810076) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027619828400288) (lf 8855419052257054507084) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 101164196855816) (lf 15504023779) (lf 15504023779)) (lf 3506497)) (node (node (lf 55528357437477) (lf 1080987063388209192) (lf 55528357437477) (lf 55528357437477)) (node (lf 50032947060803) (lf 8855491117547673960538) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742821) (lf 909820588183601174) (lf 7315742821) (lf 7315742821)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 1053928084040663068) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 100067101294636) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688525) (lf 128658162139236) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856929895) (lf 972878684917268506) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253969) (lf 1035937874786959432) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470487) (lf 1130534358286712852) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056427) (lf 909834889216999492) (lf 2056427) (lf 2056427))) (node (node (lf 14563942549) (lf 1026906483658801180) (lf 14563942549) (lf 14563942549)) (node (lf 94905178124558541550665770) (lf 9150566950839874437184) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (lf 3490077)) (node (node (lf 6375596055) (lf 12214255656) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 8855401042256591503444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 7453178237092054122508) (lf 7986798631) (lf 7986798631)) (lf 3424597))) (node (node (node (lf 4630814725) (lf 819749699509993516) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 8412634126500250615852) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 138000118751274) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 7453340377673756033056) (lf 7584210993) (lf 7584210993))) (node (node (lf 1140957193) (lf 1080980468130512980) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 126456051843126) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709622509781) (lf 1130496975293464602) (lf 123709622509781) (lf 123709622509781)) (lf 17248952513)) (node (node (lf 50031738724379) (lf 8855355975473992138780) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 112163608428616) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025162911) (lf 138001461477438) (lf 123710025162911) (lf 123710025162911)) (lf 3260715)) (node (node (lf 10625756950164884652048) (lf 1117002666804314152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412634141899923931268) (lf 9150621005030519259220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912811049) (lf 909828289194442764) (lf 6912811049) (lf 6912811049)) (lf 3514795))) (node (node (node (lf 13490004101) (lf 918834388870463542) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416781) (lf 8634103141776224976940) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 1130507969201946632) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7453277330577507614758) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1035953267949748324) (lf 1543675923) (lf 1543675923)) (node (lf 1507506) (lf 1117004865827602490) (lf 1507506) (lf 1507506)) (node (lf 52233044189211) (lf 1130507970812559392) (lf 52233044189211) (lf 52233044189211)) (lf 3178761)) (node (node (lf 18143888236557) (lf 8412724189696705167388) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047702560) (lf 8855491107652069310536) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101321377) (lf 1130522267282505802) (lf 15101321377) (lf 15101321377)) (lf 3391803)) (node (node (lf 1335331) (lf 1008923970718318632) (lf 1335331) (lf 1335331)) (node (lf 5973286921) (lf 9150611998930776129622) (lf 5973286921) (lf 5973286921)) (node (lf 61030076604459) (lf 909828289731313684) (lf 61030076604459) (lf 61030076604459)) (lf 3424627))) (node (node (node (lf 42334217805837) (lf 1138746) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 1026920777309962294) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 101164466003980) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 972878685991010346) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 1116978477548240924) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974287311026) (lf 1080992560946430010) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956382669815962) (lf 138004682096676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773)) (node (node (lf 121506840682637) (lf 1035922479140667432) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644392003) (lf 9150593979034708475980) (lf 6644392003) (lf 6644392003)) (node (lf 15772475619) (lf 828753600028393480) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 30239321546787) (lf 1053967664244621352) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979607107) (lf 136354072559706) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194637) (lf 130854232637462) (lf 7584194637) (lf 7584194637)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 85771235573788) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 1080990361923141672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221763) (lf 126458870415456) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177963) (lf 909811792090529818) (lf 16175177963) (lf 16175177963))) (node (node (lf 81000834017453136196747268) (lf 1008911878976176192) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449468967) (lf 9150449851752004452406) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 1130534357749841932) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 972878686393663536) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 8633850931400998748188) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 7527172407557188288576) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 138001058676774) (lf 6241869853) (lf 6241869853)) (lf 3162391)) (node (node (lf 990878240020267148) (lf 100059450884136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 125358016593996) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 855785093397463048) (lf 1876069) (lf 1876069)) (lf 3195211))) (node (node (node (lf 873787397950750852) (lf 9328607272) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2751766537) (lf 1080958476085575724) (lf 2751766537) (lf 2751766537)) (node (lf 12249124504285601103884) (lf 9150639029324633423974) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110620845065368920025317422) (lf 8191264180520473935898) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647199) (lf 1008918476045942860) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 117659958689846) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 138000118136854) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 1071978769453793374) (lf 2105595) (lf 2105595))) (node (node (lf 14563942537) (lf 8043645193033766928412) (lf 14563942537) (lf 14563942537)) (node (lf 4094124061) (lf 125357211287616) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 1130522265135022122) (lf 14832738461) (lf 14832738461)) (lf 3277089)) (node (node (lf 12819095707) (lf 475176) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 119860995244116) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911015) (lf 909804095509135372) (lf 16040911015) (lf 16040911015)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981793255562) (lf 8043735273822407524396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079629) (lf 138004682154094) (lf 16175079629) (lf 16175079629)) (node (lf 1153054011731837104) (lf 101166478606372) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288604689) (lf 14362435670) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564880044) (lf 900825483422728250) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564384969) (lf 909811794976522266) (lf 14564384969) (lf 14564384969)) (lf 3195139)) (node (node (lf 85232590957989897477251082) (lf 8486457122796149047324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935550622) (lf 119860189937736) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610177982622) (lf 138003608961118) (lf 122610177982622) (lf 122610177982622)) (lf 3522861)) (node (node (lf 12953329823) (lf 1080976068271767592) (lf 12953329823) (lf 12953329823)) (node (lf 15503909065) (lf 9150666041026793046100) (lf 15503909065) (lf 15503909065)) (node (lf 8120999977) (lf 7969903243938975268876) (lf 8120999977) (lf 8120999977)) (lf 3359083))) (node (node (node (lf 352267) (lf 1026920779927552054) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 9150620983040286703660) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 1130525561388253192) (lf 6107586627) (lf 6107586627)) (node (lf 991349) (lf 999900283486847014) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 1117019160754192486) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 1117010363385823290) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961290) (lf 1130522264463933472) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178765)) (node (node (lf 51129237069837) (lf 8855464061865049227292) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197744817) (lf 136352864600136) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821409) (lf 7453115184498247565320) (lf 17248821409) (lf 17248821409)) (lf 3244351)) (node (node (lf 6644097059) (lf 1008926169741606952) (lf 6644097059) (lf 6644097059)) (node (lf 1646729) (lf 136353804124246) (lf 1646729) (lf 1646729)) (node (lf 9224444023324234498250) (lf 909811792090447894) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 918820095219302428) (lf 548883) (lf 548883)) (node (lf 126455515504802) (lf 1117021358502264872) (lf 126455515504802) (lf 126455515504802)) (node (lf 981896882577490058) (lf 131956428636256) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175177957) (lf 6494019610548032061466) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552966797) (lf 1080969473014235200) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 9150485880549023481910) (lf 12819243183) (lf 12819243183)) (node (lf 990910679573217476) (lf 137998641692692) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153058410315055288) (lf 7969903263730184568880) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256777031044682629126) (lf 8043600157037493141532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2039993) (lf 9150503900445091135552) (lf 2039993) (lf 2039993)) (node (lf 6241820749) (lf 909818392448942118) (lf 6241820749) (lf 6241820749)) (lf 3293463)) (node (node (lf 2214846487) (lf 963870381587218472) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 126457528238156) (lf 1613893) (lf 1613893)) (node (lf 15839568098) (lf 7453340364479616499720) (lf 15839568098) (lf 15839568098)) (lf 3440973))) (node (node (node (lf 2483101701) (lf 125353654517800) (lf 2483101701) (lf 2483101701)) (node (lf 32438613270563) (lf 8043645201829859950636) (lf 32438613270563) (lf 32438613270563)) (node (lf 15906480325) (lf 136354877866086) (lf 15906480325) (lf 15906480325)) (node (lf 132507192058031) (lf 7453232291282698944544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302673) (lf 1080976070084001868) (lf 1302673) (lf 1302673)) (node (lf 62126769446953) (lf 9150593966940080570422) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348809) (lf 138002265882646) (lf 53332287348809) (lf 53332287348809)) (lf 2105565)) (node (node (lf 118757994430600) (lf 105563585773596) (lf 118757994430600) (lf 118757994430600)) (node (lf 1564735) (lf 8855491103254022799424) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 855780694075883568) (lf 53332690034719) (lf 53332690034719)) (lf 3211559)) (node (node (lf 1318945) (lf 1080969471201902632) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 8855446078252865290324) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040457) (lf 6494019602851450667020) (lf 6913040457) (lf 6913040457)) (lf 3277151))) (node (node (node (lf 319495) (lf 1053936880133685292) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 9150548925446248644652) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174882961) (lf 1130488177992351752) (lf 16174882961) (lf 16174882961)) (node (lf 111830139851395718072385586) (lf 111063023042596) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187981) (lf 1053962168901124186) (lf 1187981) (lf 1187981)) (node (lf 1080969475564863632) (lf 1053947873035026490) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564368585) (lf 1130525562596212762) (lf 14564368585) (lf 14564368585)) (lf 3260675)) (node (node (lf 711654513434574986) (lf 9150548916650155622428) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 8634103157169387765832) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517664) (lf 1130522266477199422) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260721)) (node (node (lf 15100813469) (lf 981901273039798312) (lf 15100813469) (lf 15100813469)) (node (lf 126458200129730) (lf 9150566962934502342742) (lf 126458200129730) (lf 126458200129730)) (node (lf 7583899689) (lf 7453178241490100633620) (lf 7583899689) (lf 7583899689)) (lf 3211631))) (node (node (node (lf 1400971) (lf 12214951990) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 128654404042796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 1130488178260787212) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7969903258232626429990) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 1117024658312331376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65425170161703) (lf 14630469690) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610379350171) (lf 138000118136868) (lf 122610379350171) (lf 122610379350171)) (lf 3293453)) (node (node (lf 85837127663781805736280076) (lf 126454307012636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119024) (lf 116561923440716) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181475939) (lf 7453205256490795139080) (lf 7181475939) (lf 7181475939)) (lf 3408193)) (node (node (lf 15235080355) (lf 1026943867054456872) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 125358956118106) (lf 1663051) (lf 1663051)) (node (lf 9224444022773874507946) (lf 909818389160312854) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 1008892087766876188) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 16643981352) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 126459138850916) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906676909) (lf 7453277323980437848090) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 981894679258415176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 112162400469046) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573102740) (lf 1130507970007253012) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007723) (lf 972881985465417790) (lf 1007723) (lf 1007723))) (node (node (lf 84023517546408279781031942) (lf 864776894657544220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576115739) (lf 9150548936441364922432) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 1130534359494672422) (lf 14832853205) (lf 14832853205)) (lf 3277083)) (node (node (lf 4228112411) (lf 1053942375476805672) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 9150666036628746534988) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 909804095509020684) (lf 1892455) (lf 1892455)) (lf 3457359))) (node (node (node (lf 4630618117) (lf 136348770959400) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 105564659515436) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 136355548954736) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877742) (lf 855785095008075808) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1433759) (lf 1008922874092453972) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491159056) (lf 125356540198966) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769429) (lf 137999044345882) (lf 66526963769429) (lf 66526963769429)) (lf 17249018081)) (node (node (lf 1269787) (lf 8043699236229295472668) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 131954281152576) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 1130522265537675312) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162411)) (node (node (lf 53330676293661) (lf 1035937872303685672) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584145449) (lf 7453277316283856453644) (lf 7584145449) (lf 7584145449)) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 100064886734902) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 9150566939844758159404) (lf 59926403964941) (lf 59926403964941)) (node (lf 131955087179920) (lf 1130496974085505032) (lf 131955087179920) (lf 131955087179920)) (node (lf 2023603) (lf 828755801064947750) (lf 2023603) (lf 2023603))) (node (node (lf 1319057) (lf 1035951068926492768) (lf 1319057) (lf 1319057)) (node (lf 1466515) (lf 1053952271081603130) (lf 1466515) (lf 1466515)) (node (lf 16711885001) (lf 1130496975696117792) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 981871590588432522) (lf 8855419025868775440412) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738221944865) (lf 8855473093253559795784) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101321433) (lf 1130514570298343492) (lf 15101321433) (lf 15101321433)) (lf 3424567)) (node (node (lf 12953329809) (lf 1080980466318344232) (lf 12953329809) (lf 12953329809)) (node (lf 5973286981) (lf 8855446079352376918102) (lf 5973286981) (lf 5973286981)) (node (lf 59930564976683) (lf 7453232284685629177876) (lf 59930564976683) (lf 59930564976683)) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 123154631229498) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719403) (lf 864791188308705334) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1130494775330652172) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7010555475006696325162) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 1035913683047612444) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 15301640250) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675162) (lf 138001460477988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260687)) (node (node (lf 88521223397517) (lf 819749693805658152) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 9150566957436944203852) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 855758700152127496) (lf 15772459235) (lf 15772459235)) (lf 3522881)) (node (node (lf 10773096719422698307588) (lf 1117015860944044072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829040083011) (lf 9150639022727563657306) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315742797) (lf 909823886718533654) (lf 7315742797) (lf 7315742797)) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 1080949681804935196) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 864785690750566444) (lf 3288670247) (lf 3288670247)) (node (lf 59928551710733) (lf 9150666049822886068324) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856929871) (lf 999900282681540634) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385041) (lf 1053952273296474184) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 8265105215404137693238) (lf 1450033) (lf 1450033)) (node (lf 65427317907479) (lf 137999044263958) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056411) (lf 972888582535184458) (lf 2056411) (lf 2056411))) (node (node (lf 12416360585) (lf 1053928081825677340) (lf 12416360585) (lf 12416360585)) (node (lf 94905178124558541550665754) (lf 119859653066816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 1130511270018580522) (lf 15101305037) (lf 15101305037)) (lf 3522845)) (node (node (lf 6375858207) (lf 105557411708968) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 9150548947436481200212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808365607) (lf 7969687071156861091852) (lf 61029808365607) (lf 61029808365607)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 94567328596012) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 8633995055385167888428) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 138000521404464) (lf 7449862223) (lf 7449862223)) (node (lf 17248952559) (lf 7453367399271520305184) (lf 17248952559) (lf 17248952559))) (node (node (lf 2214731789) (lf 14228217940) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 9150639002936354357302) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441764553) (lf 1130500273828397082) (lf 119311441764553) (lf 119311441764553)) (lf 17248821441)) (node (node (lf 50031738740763) (lf 9150503880653881835548) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893667069982) (lf 8265096218100487585864) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269373654) (lf 111063023394890) (lf 123160269373654) (lf 123160269373654)) (lf 3309867)) (node (node (lf 87046201075363972919820304) (lf 13422362664) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670170696942895236) (lf 126458065109076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121098341) (lf 972878683977744396) (lf 8121098341) (lf 8121098341)) (lf 3424613))) (node (node (node (lf 109960827576452) (lf 954863185889493046) (lf 109960827576452) (lf 109960827576452)) (node (lf 90673421238059478307651620) (lf 8855464070661142249516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 909801899371872264) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 855785095410728998) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1080989264223535204) (lf 1812111379) (lf 1812111379)) (node (lf 12349489300) (lf 13690830906) (lf 12349489300) (lf 12349489300)) (node (lf 51133398212635) (lf 1130511269347491872) (lf 51133398212635) (lf 51133398212635)) (lf 3211529)) (node (node (lf 33537319477275) (lf 8486511165991677591580) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441187618913386528) (lf 9150639012831959007304) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305049) (lf 1130525565817438282) (lf 15101305049) (lf 15101305049)) (lf 3440955)) (node (node (lf 2617548835) (lf 1035945568885194792) (lf 2617548835) (lf 2617548835)) (node (lf 1646789) (lf 125358687682646) (lf 1646789) (lf 1646789)) (node (lf 58830516477995) (lf 972878684514615316) (lf 58830516477995) (lf 58830516477995)) (lf 3539315))) (node (node (node (lf 80999653353768227677749252) (lf 900825487919087680) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1053942375476838454) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 138001058463756) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 7453340383171314171946) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220741) (lf 10469310492) (lf 1220741) (lf 1220741)) (node (lf 1107986675685277862) (lf 1117021358502264890) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810525) (lf 1130496976098770982) (lf 1810525) (lf 1810525)) (lf 3195157)) (node (node (lf 121506572181645) (lf 1053936877918584872) (lf 121506572181645) (lf 121506572181645)) (node (lf 11880144581317376901187) (lf 123158993305676) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 30239724216359) (lf 1080989262411497512) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 8855464099248444571744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194605) (lf 909831583300042774) (lf 7584194605) (lf 7584194605)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p29329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10f477a8d348017002c7ad8f2f1e761b244228d1a9f031c2c0864f758d3e10fc7698d28908b3cec00586c905321a9c0338f751f020dd41a2834905ca062c0d581a710893e2677a8cca9f033dd479d800b0d923d6c14c81a31f0231fa7c3ca0d0462268a7c2c0530006043215ac2b501553e061278f811f07035c05c4f818d3a01c442785dd1a853dfe3f7874a9eeb3cec00586c91a59241603880b88d933d6c79782990d561a7c34e82f91e960d3410680b3031606ac0d3802503ba061420b8f750d92336465f8c7b19e6346469c8d3502ba138c12989048d9301347a48f7f1f021b24125824f18e93e0613e8ce51906332c6af80c702ba10fc6ad4f7f8d56061434f8c7919de32f466b8d251a5209640ae84e312093dd60598f2f1eea329a7becf7701551b4636880aa9ef71f84385484584fa32ac66d8cc1009a0384063810d108a3dde38587518fc21bd2368c6d10ded1b561148c5a856b1be415a86d50ea13dce7b78ccf033a327a7b7c195033232c2362c27d0d3e1a741588f270e92002402686c5194e1cdc77a82351eaf17746574f4980ca019c65e4f2180d605ec78e4f138fda1c1a005c00b053219747b9820c991f01ac0ac815b012201146474d5b809a3d2252ac04d005e030c02980ab1e421b72422ccab1a8e013421f80aa80171aa414c806b1ab609b479d86ab0d3e1a7400c8021004a3d1c4228f13015e062c0d581a3012a024420b8183083205647b780211e8e077435482991ab609b403382831eee01340058a55197e34e469a80e1087e138c2ee84031eae05127bcc7d10e2d2956111824b0d92350c08f8c628d930a0c033869f0d3a10f42ee8a55046a1ce436486f30156031c65a84e319d1002e6798cb719a633ec67c80e1018e002a789c6a9053201ac6ad826d0d4e0d241a682f91e260dd40e680909eef1aa414c8d5b04da3dd41a682f919553dd60108f47004a1a7c34e81ab082e32a46518c9f195e32c412585dd09c629527b7cf6f194d211679d865d108a3dce17c82dc9e271a9c05780cb1e253c5e11889a6908b00847a3802500321aa414c806b1ab609b434f869d068a3c5c1a6834f012a02440c581ab034610640ac84171ee632a46538ca11962328c64f8caf04fa019c063843f09c6092c4228f269ee701347b78f730506019c69a8cf919ca357c12580c7087e3c9a7b9c69d1ee317745084f6f99ae346465e8d291a4a031c13e806501c2002e21f84e30015356e34e81eb048d0ef61ef83bc807b078403384310856356c6b0803d06f2004a7b6c34f03753dae1b082f906893d8e172834f1ec51b46368870d02191b3613c804f01563c9c37a834f0d9a0d1439882e504053da61a78f6785ca0d127b2c195021905de0bb8f529ec70ac477882029ec31fb43964f5f8fde1c4a7aec0e109c605127adc6a904e51e2e3f786f28017051438987170d921b44379878b0156002c1ff4f5983460a3c1b283489eaf1c5c3e8878a9eab1c840de4f538d3e3d4603681529e3f3c7c0ae806b190d3d3e05782c49e9b1b1436e80529e97068c1b183489e93038405586f10de61bd436286c90d9a1c84389870b037a0514295810e9e8f069c7864f2b843a031c795804f03761c8439286c50d9a1cb4370820500a6165c0188ed91ab53d1638687d10e653d0e08680531e831c1c3f686dc9e7f0c2c1a24f3d8fde1bfa79dcf3b0616352279dc345060a352279cc41907fd3cbe34e806f1e5d3cde21584129e6b01c420b4f338daa1cd23e4c7f50f913cc639a80ab0daa1be2797c29504853cb6366870101d93cae0c78cb29e53078c1014f2785623c960558f238e923c863f686f09e3f05640ad815d193a321c78ec04501213c6e34f869d08763c6677a8d609e2f02bc78ac0b106993c4e1ba83489e23010c76a4f0f8192017a786c69f068f01b40ab4345868e02dc1a247598752148c24746d98db21d620f7c1ed03de199236bc6d70fd53c2e3b6835c9e1304f40b647e38fc61d6a783c2d305bd3c160d585449e071ad434546db8db61db2780c4691df91d4e3b687ff0ea53bfe23484c11dfb149407e84908d13199c3444efb8a321aca186c67d09921ae4186868e8fbb1f74327479d8fd21e723b0c7a90f7a1d8277cc7990f471ffc3d147e38ffe1f8a3d0c7ff0f410af616182bd01711ede3f387e90f6d3bde1c4840e9deb01c41c484169de70acc778c72d1ddf1fb43a44eed879a19fc1e54eeb8fa21c323dfc6a50f7e1fa43fb4ee98ca6197c2524ee7834a1502772c6b90d253b8e33d86909dc318643594edf8aba116a76ec0b703b52b9634e8b00881f01c420745618ca21294572455b8ace158435945558ab615543594edb98c6138c6334ae58d3a2b92767c07107063b3a76cc3df1daf0e041e64ed581a60fac02f4ed3834a15742a14ed187ce0f32767c429081d3b361f383ca9d970f9c22d4ec98d4a0d6c3f987f50edd3b1e29386b29d8b141434c83f90bee139c761c6a50f463b063ff87f09d7f07ac12045e38d3217dc1fc85e284bf097c75ec6a50e8a1f5c3fc4ebb8c323ae628f86b29d6f1a6428283f909d93ad626a868e97af03a40a84b9d973a2ebc2568bd6973b12c425b8b9c9d67199c33986889d6311b423780268c43187c31080aa9d5f1a6c168833106460c7254fc5010d3214ac23284e695172a3454584bb153d2a3625884b31519) (q (ReplayFast.packedGroup 6 0x32b41aa81a9196241dc0c58f270492401c653823115a941f63db8cb287ef4204636802b035232c483b81a7195a0a140d08ca10186062c02580b720fa02ac37987ef0d8e1bc43f687210dba1b9c09b903d015e02cc34f805303fa0fdc0aa8159037601fc1a7824905890fde0d08ca101661a7c34e802301b6039420b8013191232bc1fb8169010142060d48cb120ee069c656828503423284061818b009602dc83e80ab0de21fb436e8fff191200b4029907f8432328a83ec06700c6329c83dc26718d941de34f869d08763bd465740a38342069c05b80b300961a7c34e82ed2002337406180530dba1b7c3f687ef0de21ba483b80a304f209fc6988d1d200e099c12382491902008403f907982b2055283bc1a70342337406181a91aa6062c025869f0d3a3bd46a68069087602aa83ac43b201941ce69882ed19513db60c580af016e1aa41388cd31eda0b12838c28f201141be070819500ce0c641768143209e41b67bd8714a0d7405c56750698f621cfa832d06519a1419e20b8cf8a0cb0c646955063882e34d2133c06b0d3a099c1214f9b9f3602aa830c6f30155417e7fe80eca007030c05e8cd5200631da82ec0dd19493f8e34f8fe3021a01b406d8154a0b7346418c8d30a0b301bc81550579f9a06ea829c04b017a414a82ac0c319a5414e03f805520a33f2c375504f81c20432826c50108ca14ac274504b8a56300a823c0d5208d41260d3828f0691411e0d0806d0cba19447ac8301208b0a3405c504380ce08ca5f2cbe50155054e03686ab0d3e0a3416280af019a054c78680e50311410619482a706bd40f6818806d0eae1a7c32e903d0342054c0ba830505bd40fe1458246a0571a74815503d8eae40c402883050cba19440968f1d05f91d763fa875ca077012c061818f0376043481ccf7b0e4940de3e8873ca06b1a7c2a34bd58d561944353869d0cb62f52819c73f0f621bba818c757060a3302817cf59197d40b63f38770a05707ac1498246a04f1cfc00987b10da54096146820ca0471a943f287f50fe530367bd810e8eaf1d5c32e82e0978b005c01f818902a91d5e3ab869f204601b407281551e1a05d40d48bc497cb1f4437b4bc5a02e4054353832f06e21aac34f86510d3a196c07e8311024612942b48bf9178a30d45f28c0d095a14ac6b150238eae405c80a830b198140763538119023e0dc23dbc6410c651b5e36b879e8a9f1edc2a74ffb844632da7d6c36106891d5e3ab8ae49ee319747fd4bd58a96126c29484a50ad22f523d2cf711a011db618582dc8eb71fd43d247578eae1a74599830b0cba407469e4757a0461a541a78323068a34f47d682d1063e1d6c3af87ff0fd21db43ab9025061e409a814c2af06b5409e34e8c34a04b19cc17a821f06b5408e34e8a109e171d6c3ff8f0a8fcf1fa43f350218df202aa3cdc7f50f35407e07d82dea03b0b7c78e8cc0a037105c6a65019848e347280bc34f201e2b92777c7371dde0ac280ac69d201e2b3a809c04f0d3a3ca41018f93197940461b08cc0a01f1a747d6833116651b6e1ad86db0eb540367dc8d4ca017353421e8d54a00f01b434e9006a013069c1a65007848a090c01080b71e1940161ed803100ad400e0d081769fff01b434f8ffea00301b434f802b005a320464b8fff81ca05e40aa4f2181963c827fec6ff0fde1b7a7f8cff113093fee78e82de9ff332f42ee8cca9fe30a7c7f8800b1e7e341c10b8cf49fe33cfc32e8651053a3fc41a68ff905fd3b6e76d8c4e9ff30a747fbc69d1feb169c31b4ff38d3e3b4a7f8c29d1e7e0a7c34e81a30c6e169c7c74fef84ee09e467f4fed88763f0a7f5c22319d93d1e0648f989e3b03947a34c8b815e02cc78e4c6b9fd6322c635815b18dd322e0b4815d19153fae6468cb502c231ca7f4c0c718e53f9e672818f195d3f867f0834c9f633ec464f818d19413f9666b818f194d3f8e08680e101ba322a3c5c0ab0f161ce27e7c7ed0e6d3cfe1828f3e9f5f3f3c7d78c789fc30c0c1a44fdf887a3ee46418fdd87ce3c3e01f8f0e9fb70d3c1a24f178d3e1a7477a8d248d9b1a740f186cd1e2e28427ecc06f052a1a741218247049207743664fd7805602027eac7e10e613f4e06280c118913f4610b821d18a53f3e12c824f19dd3f363928fcb8fc21b827e4c69f0d3a3bd46314fab809e08747d54f719ee2002c1128cec9ee3002c652804d1e763f1413e869d1ee233fc03782950486091c7d48249004233547a380c7031e32e4032863d1e493f1e1258cec9f8b1a7c34e843d1f873bd46884f7180163dc479d4fc1839e150a7dfc04d01563ddc08b4f718d3e1a7477a8f711a213eee06d80e11f753ef63ff875a9f773d1c65c4fb98d3e3ede34e8ef49f6b031c0628c509f671a745994fb1831e065465a4f7f8e723dfc1594bcd89362f327d7c24b18e93eb634e8ac09f5700b40294fa98cba19440d18f4b05fe0d327d3c7ef0dd13c9679282b29f4b0b947944ec18c9e1a9476087d89f47019c02781e31f2208d43978fa18fde1ce23a8c7510e613e7e0278f909de734446318f91018a3bca7cec18d02ba02ac0408f9b8de21fb43734f9980d600fc0484f978d5600fc02081869f2b1bd40554f9383ba091a7c8c1e304093cde035869f0d3a3cda7c7c6a70cba194417f837506893e3601082469f170a54123484582ee3362364c69f0d3a) (ReplayFast.packedGroup 6 0xac0188c8120f2352a80cc0a319860194061818b0096015436e86e10fda1f843618725002606f41bc90891a95400e05b80b30d3a07740f190189faf06bc05181ad0d3e0f547eb8d4b07b2353c25185570a7d3f5e0518cc301c20194061818b015e012c801810f0e0e1fb43738721211206f42a48455083210c47eb8c80a11302bc059815b02ba325c640804520f310c4049500389324172107c0a305ca0d141768cc301c206bc0d680c30316012c34f8159200606f439287e10dc21c2c107810f07aa126429f85571a9e0f646a5905d87020f2a801c6ab035e028c0c282e5068a0bb466180e1035a062c025869f0a9214fc24c810f0e0e1fb436e820f2006128c6a7500387aa152405783d908aa10c46a5420f8d5606bc051818502b20b941a282ed198606b429480c30096015402d802f043a083c83950018d3e1c5438987e10fde1c2c391810f1f0306f47bec4990a9214fa646c34f0b4e0b941a280c3035e028c0c5804b0d5632e4684806501c20cc46838c8d02b2060c0a180fd02461c543898ae31a261f843f7870b0e46043c7b6c4a9037932360518cb9015e02cc491815b02ba06dc6488c7715ea011409180931a2610c42218d0b07b22b622d3c0c30146062c02582071972413c38387ed0dba33b4017909e87ef00ac1fb42078146169c65b80c30146062c05b804b0d3a08640ef8f431f0a0a1c3d88cd10e6a081a52ac0c3043a09e47a145a78096062c827870d0fa21ccc38387ed0dba030c05b869d04423d0c0298287000a00bc67e8207840e165c31b43f782ba01fa19ac13d12e5083e05b826719f633bc0d5906f19ed028e0c580b701661a7c32e86510d3a069c0d481a10146423419a820f0602400c6848d1519aa42948538cff200e091c1248021004a055420b81591a2201a41fb83552106340483c82670fa231dc376807e87ef429480181bb20761c9c82e87d119221bb47ff807f18ed083e05b869d20b229541fb90a1041d0fde033806300d231e4116cf371a49083e82c8335211a06840d3818b0096083c68e8cd701860fdc05586f5045a1f840018f8087ef416405b869d051209ec69587b71a3108b684681a120b2335c06181a71a3a295419a818b015e02dc059804b0d3e1bc437a87ed0fc21b9c390870b021a0fdc06d834f06aa055468c8159058a3234124807e841f3db419a908d034e062c025820f0006400408682811ef9083e7b68335211a069c0c580b70166012c34f822d02aa008406d810d0e1a1f4437b80ab05020a0c10785a71aa93db60d0805101863ed405e8f6d19b108b60d08051045a42240d3822d2162056452a8335026e40f40c5804b01561bdc64687d1211e1da41278231068234c2858c28104ee34c2116ca55034e062c05b804b0d3a08b47b68c8d01560a04141909b8f6e3552646c335211a06840d3818b00961a7c32e86510dea1bdc3f087d10e16043406e8c8d20f22aac18282fc991b31cc7ff8c8c9edb04dc81e81a1016e1a740618c731e6e426c672422d82b2416409b903d0342062c0258073017a423c116825301561bc43f687211ed9423e05e8335211a069c0c5804b00fe414c37586e907aa1f843f7870b0de60454055849905020a0c6aa85a707a1295682c8335211a06840d481a7031602bc05b80b300961a7c6a98ce91a52030c033828114aa02ac37886f50fda1f8437387210e160fdc086834f06aa036c00180dd1a72055464d82c502b23ffc124807f190929560d4869f0d3a42ba19ad08d014606840d481a703161a7c34e83351a2a354c67490591a52019c1408cfb211e2954857d0ab215b3bd46af50ab816e1a7421e8ff51ac9423e19a81a9044e33ea19ac0a30342069c0c580b70166012c34f869d211e400c6848cd51fda42948538cff200e091c1248021004a055420b8ced02b2344403483350fde1ba403f8c7704ce34041aa827b2153088c79343358de61c8c05583350375429e05190a51fda069c6849003026e40f40c580b700961a74033828101561bc43f686dd1f7234442ee8d170c66014c11486411a014296015802d18ee3ffc64850a3809600c41ed80549fdb1a7c34e8feca11f02dc34e908f214310fc7fa8f1aa13f089c029509d851234aa84dc5dd21331edc675509186aa0ada847d08f2122425e34f869d1dea33e284ad05919dd4246847905905ca42340d081a7031602dc059869f0d3a0834012841719ca3534692806705024242847d059211a04dc81e81a1034e062c034908f0bba347466b8289212733bc848c22714a9423e172908f2122424c2d38cfca12702dc34e863719f942460349059211a06840d3818b016e1a747fa8d5519d634ac1408a54a11f02dc10985a7044e33f2846c0a3026e40f46529059194e3ee465785dd1966422e05b8ff69f2702dc059869d1e52080c7c98ca6a113030c7da8cd8a10f02dc059869d1e52080c842cf9319ad3d0e0258f850f621cd4101800d000a3d0a7c2c04b0dca1c3c7c241fb887e3c6a051c2210146069c32e865103f60c044ce47518ea20822841c69f1555420677a8ce4a0f31c9c386818b0166012c34f810d022a036c295815502b206f2448c7d10ed10fde0c580b300961a7c08681bb01b641e2051c1a707ee0bb4051821919ed0fde09b903d0342069c02586a7194232b4061828507ee0dcc839821d06aa22440d08ca1034e))) (q (q (ReplayFast.packedGroup 6 0x92420b82b1195e32a421e907c80031974328800103fa0bac1bd832f05da0c046208ced05da0a1405b80b300961a7454183191922080c0ee81df048e33ba648c18b192133ce34f869d087a42021bec0b70d3a18dc31985970c720df41044ced850a028c0c580b70166404c648c7310fc21d9c19f4c41843231046694c8d86322a0a620c219043a0bb46798cf506d22a221bdc1fd0442028c1bd8cc3000233740fe80b706b232341758c911a7a31046764d0b8bba3472676c69f0d3a3bd46a684e313513256143804b018a02ac37886f50fda1f843a48731056e081430e8fb29883028c66180652006062c05b80b300961a741b49073018a09e42d38d55087e3c9c12482430e9f34741258cf68b4f09e405b869d0c6e18cc2cb8639040a0df677882b686f702dc0008359191a0bac0fe80a30d3a3ea465a85a7192a0dec13c827f050e336466b8ceb1e5e0b04319437b814632d4032818b016e02cc025869d19b60d8466c80c506f633ac31b86330b2e18e415b874d0fc21cc41028f9121090dee66c843f1fb21b3466b42eb8002028c05b874f06b20bac6618fa919690d660d281ab19b90bae0fe8221016e00043a78c8d069e07f434e8c9519220bac13c8287213641ca179c3cd07aa015a175cc9105e60bac80180e100960dec10287350f623ee46a6843b09c60d621bdc0b70d3a165c31b859b1aa90d6662080650316012c34a86f90da61c640558145018a0564195908906b2004c3b7837b06fa1f6e3fa87db0c9d3246801818b009633b4648820299db02dc34e8279050e426c6984c9583fa000405b869d1f520d141728c9504f20a1c84c8cd8992b012c0c5908719231cd43d8870f209d32366a98fa919d11d3e0fe865d0ca20cbc1768301044226722d3c21919a50ad61248232841f333c0d28cb483fb000405180b70d3e1974328869d197233547d481a50602342468a81fd03fe138c7e141ff8d3e420c1988aee83fb000466a81a51a2a3fb405b8fa91a12028c65c8065031602cc025869f0d3a07f468b86330c7207fc67f82470486009412484171a22138c10382c11a02031413d82b4840f1a7c58f41ff8002335405b8fa91a12028c65c831915aa02dc0008cd51f523424140869d03fa345c3198639034a34547f681ff1a020da468341ff814632e4032818b009603147e382b483fb000466a80b71f5234240518cb903fa33fc18c81c715a907f60008cd5034a345405b8fa91a120a247f680a3197201940c580b300961a7c34e824704860094124841719da34442718b1f1a0e0da468080c5215100061078c8d000207f42d382e51f5a341a0fecc8d0356083c0008d151f76030c0c5804b1a0208a40fe805b00a6428c1ea83dd005200ac0168d0b1a2631dc64884310702122c1dd41fd8dba1b843f687e10e0e1c9408790a7038100060d580c30146062c059804b0d3e1a74103908d2166325439287270fc21f4436586e10e621bdc3a7800100a608740ff81fd197e34e403280e10156004c21d837720c50006061818b00960004795821d03fe34e4055843b216b3ee469a4f2b99e600ac00280010052030c0c580b700961a7413c90b7056e02ac10281590c72188c3198f2a992b4234061818b009606ec0ac8c950e0e1c343f687d10dba1d2437b87330442014c0148001000a00ac01890b5216f062c05780b701661a7413c82b1056e02ac10282490c72188c0488633190d42d605780b318f641e46994c958316030c0dd81c10d4e081c1728345035e42341ba81ab014642d410e8cbf1a72056c2a58c95024634da85ac18b0186070485981ab0146012c65b80e1021e429c67d50b3a11a030c051818b016e02cc025869d0432406436e86e10fda1f8438387250e9a07040dd90b3197e09e415882490496090c65e50b382b206ac0c580e102b6057408790a71a72321464d82790562092464550a78d3e14ac4f6508d840e0b940d580c30146062c0258fad1982351c03280e119ea00bc0ef90190dba1fb436187070026043c1bb8499093635141f283caa033012c10c802f00a5323610780c30146062c0258c8d211a330c070904f20761c1c0ac87ed1fae1b7480c8054a11b062c646908d01860a1484fc2211e85423664681af014606b410780c3031602dc0258cb91a120384827908d20761c2c63b815902b61f8464887671916427c67f8281211f0c6419d4c8d835e028c0d6820f0186062c05b804b191a32e4684806501c2341c8468c77211e05640ad8c911916092484f8cff05020c646768123005e078468982330e761ce43f087ef0dc21c2c3918055021e12bc0e0509f8492012c1338d0119da09ec111802f0562014c7e5874ca11f423463b80a31972083c061818b016e02cc025869d03764004393833706321f4467f874f0486099c1248d0119da088c158508d814632e4032820f0186062c05b80b300961a740ae81bb20021c9c18c87d119fe1bb41218249005601fa800c0e100ca40040a14c8d8146030c0c5804b05da330c801806501c232340ac81bb0e4a1f8436586e10e16043c24c901900aa004c1ea8377079540660178cf6991b0bb480c420f869e169c1728345191a0bb41079019a0063f5c0518cc301c201940d781ad0186062c059804b0d3e1a7484480550dba1fb436187070026043c1bb8499082e14fc6a685492031422605780b30052) (ReplayFast.packedGroup 6 0x1a746a98ef509c63532841cf1709c634a2840c0e1194d41fe68e82831aa93e066568f8120f13da60dd8f69209d41f6051800120b23d24119823703c233f42ee9096a0f7335c0ad8c92856b329c6368ca31916078415a50798096043a83bc0af01661a7c34e84130126320c2718c84a0cf000482c80a320cb40f4829cff919a110162ee8404a01b02bc05990789ff7028c0009059197a062c0258ca7209e400419881ba9feb1a7c271895a9f130a0484e4f2b9e560cfa78dc69d0f6d33be24c8c8f81c2043a362c3591aa6068c67446219ed6351a19fc001016e0cfc3108d311fee002a310c00120b20cfc68c80a3197e0c6405b869f0d3a3bd469a8ff71a76127e2ee8b0087ef0a0418c800f002205241fe823a867f000405b869d1fea0cfc051800120b21a7c34e800b0c420fdc000905900163eec19f849f082e1b1263ac31915a9105e21e84168d8b028c00090591e92002c7dd818b009602ac37b87d10ed20fdc19e86f10fda1b7419f849f0d8a4254017822300a51b16051800120b23d240c58319207a08c47fd86c4893f028c00090591e92062c0258ceb1a5606946b28f1b01561bc43f6874919fa088c12582b087ef000482c800b1f760cfc0518f490316012c34f869d18ea0fdc6688ceb20ca06946598d6501c23c6c05586f30fde1c4c0a484e31e310fde02580a300020cfc00590591f7631d41a8869f0d3a33bc24f85d50bba176c20b83f71f11105e34f869d19e610fc64743f786321a7c577833f0146000482c8f490316012c34a869d01561bcc37b87ef0fa21c4c3b48341082e40340d283f701c2050c2838fc309c242b2806d0590d52334c136824b14553f0e17882e91d81105e059869f0cb21aa434e866918862bdc20984171eeb0e942c9449f9e92062c34a8cd7197a30f47ba81a50156329c69486f30dee1fbc3e887130f5e3c5c24ec0e109c617642e98149028a14d429b83170a1a127c24e8ec099df1a7c34e903119de335c0d28d2917f23e1e2718f1699df0c645724c8f834a42b263ad0590d3e1a74310c3591986355468e8d530c42403259bc2511d812cce2ee901a867f000405b869d18ea18cc0058b37067e0d5431e8d54867f31d4000869d016e18cc00586a7035e0dcc59b8cef20b23eec05186a9191e0cfc6688d2b04da3f1a19fc0a3000241647a4818b016e02cc025869f0d3a2ccc7938223067e083484a9015004a1774833433f8146000482c8f490316012c59980ab0dee1f443b482e5067d323e051800120b23d240c5804b1aaa2ccc6478f2696671a7430f8b3299df0aa415589b2966f1a9c0d780010d3a02dc63a863300160dcc6778b3720b21a741aa82a71f0e3472677c00120b21a7405b8c750c66002c7dd86a7035e0dcc59b83551aaa33bc21e900c99df0d54051800120b23d240c5804b1e4a323e1118cf698eb06bc00090590d4e1aa47e18fb300160dcc7dd826d0c7206bc051800120b23d243558c8f18ea01cc015818519de093c83b8cc3195a3f5c0ae9052a0ef0d5451b4cef8d5606bc0518073030a000482c8cbd1a3a05741aa892e991f012c017822300a61b843f0874d056642441258d1c98eb000482c80a3031602bc0258cfb194633dc65b8c75191e33bc18c9000a0c71bc405550139e6e35327e3c3550632287a7e1c001016e1a7485086390146000482c8f490316012c7d9800b1f7602ac37b87d10ed23f0c1118cf706aa32dc19d8cee9f8741643a74fbba16209ec68e474f81563c9437887ed0e9242443a74fb3a1160002791cf2301553e4e7a48cbd03c633d2798c0c50c823362791cf23056d3cae34e80b70f6d344e1108cf499db33b414382891a1133b668b82851aa932561aa8b1e9883138c69a42f38dba0bca1bdc5a907a107f62ee8aea800307f400080a3031602dc0258c9f194a32c4032837b20ee31046538ca30432325465982870b3633d406280bd20f632a264ac0010146327c0fe8cb10d3a02dc6528ca3043241dc1bd80650316012c31b86330b2e33b467a8279192933d67988204988300040fe8cb120ee32941bd80a3193e01940c580b700961a7413f8c41196618dc31985970442081439a87b10df202ac676c0c5192b19046544c41800207f465880a3193e1a7c34e8fb9195e188627182eb8bba2fe20fec001194a41fc0008ca5035632b40d28ca10cba194418081fd202e07fc1bd80a3193e019414280c30316012c17587350f621be405583fb07ef3ee465742eb850a080c19889a683fb0004652837b0146327c03281ab195a0a140d28ca1018619743288301031602dc025869f0d3a07f4102859707ee18dc6548cb31dea32bc21e80ab0de21bcc3f687ef0dce1ce41758ca70632177411d43f786f6028c64f80651942030c656818b00961a9c14f8373202a169c659862519290dee05b80b30d3a07740f18247194d07f60258001035632b40518c9f194a069465080c303fa0194142865d0ca20c040c580b70d4e1a7439a872d0f621fb437c874906f641cc1b982b7202a18e4310863319650dee00080a3193e32940d58cad050a062c39a87b10e621f843b386ef05d6329c19dc31906790bae0518c9f00ca069465080c3016e02cc34e824304ce09241fb8c6c83fb0194142818b016e02cc34f869d1f261cd439687310f621fb43f086f90e921d9c055833b0632329c1238243004a)) (q (ReplayFast.packedGroup 6 0x2bba2b0c499021d0cfe18480b700023fdc15a8fb9007a06940d1869f0ca21a7432d8319195a35546a685dd067e12945e68d4e867f00f40d180b70002001c7fb83090632355405e8fb91a9a177464082b5015e1a7c34e83e50aca2d1422a843107b6352a184c001056a00f40d290590d3e329c694830917a2126c69383e5168e0f2c1c083db1a3d0c26000800720b200f40d28d29194e038415a80a10316012c24c8537181a1eb215ac007017a3ee401e81a50346000482c86510cb64214841833f06320ad46af8309094a357424d8ae8861300f40d28001000e02f40d190851f720ad4641905921060c6405783e50aca2b6422a843107b6355a15ac03d034a02dc0008007018a02f415a841720b2420c0d1908506321974328869d0cb6138c2ee8ad71ac615840e381c9159e2bc480b84b105fa0c2457f4ad7800e069405e8c85015e1a741f2856515ae115421883db1ab10ad634e82b50c6512766a98c8109c6404a19fc5df1e6e31b2116cd2918f2138c11642b58c8231ec69c8f37188100f600380c50186000466c803d1ed6336a01ec007018602f46398f3719ca000482c8cd7007a33ac2ee869f0d3a337415a831906f22bac66f83f508622b6a15ac007018602f46398f3719ca000482c8cd7007a33ac2ee809f01463d2466e83191942038482a804b005e0784813823a807b001c06180b70d3a3cc43194007800202dc34f869d000e3bd47fb9066800f0cfc051800120b23d240c580b7009600f400381a3034a311c78d80ab0de61bdc3f787d10e261ce43c387af1fee0ad40a28d5b21010ad634e869f1dea127415a8f1f01c2052418c82eb1a990ad665982b51aa9127634f86950d3a30f468e8f17194e34a469580e102922fe4193849c856b038418c8148800f00f4051800120b23d240c580b700961a7c34e8f190356311c79580071dea0ad46ad87130fde1bcc64480aa9ab705140a380e1063232b215ac0b7000206ac62380a320b23d240c5804b08020ad405540079e563c640d5803d0d3e1a746ad80071dea3226645900a800f05646ad8f2b016e000478c81ab188e00f405190591e92062c057804b0d3e1a7405586f10de61fb43f786dd0e261ce43c38c891dea3c7c0708149063233746a68fd7080a001c02a4f1f995a32bc1fbc3f70809356e79580b700023c640d58c4720b210046ad4f198002416478c8f2b016e311c79d8283067e3dac68d4f199e56000419f8f1b014606b47b58f3b0146000482c8f490316012c05586f30fde1e1c01e869f0d3a3c6477a8f1f001e03842028cae9e3f3c6434e869f1dea028c00090591e92062c02580ab0dea1f8438586f30fde1e1c37887ed0dba00f4655907909323c7c2028d429e3f012c1bb800707960f5402a4f198002416468d4c9b8d3e322e18c8aee991333ac6aa8f1f063209240a4800d04651bee37d80aa807b0cfc051800120b23d240c580b700961a7c34e803d034606948428c4721063c6c18c80ab0de61bdc3f787d10e261da47958ef5082e177c64480e10285322618c86950a0e127c6af8c4309c22b9419e83410baa176c1958fc2893f0c6434e849e8bbf32c42718cae882f35942718f18807b00040c580b70d3e1a7464d81ab007a311c2ef8c891dea3fdc80583191eae322c20b4f57996610f46574c8b80964002644d0591fee1002623cc4705020a0c7fb8d54988f416468e8ff71f11177e01e8c9b0146000482c8f49031602dc025869f0d3a02ac37987ef0e261ce477a8ff7056a177c0a1800d01c208ec7ab8cb28bbf326c01e82b50dea1f8438586f10fda1c840d5818b0d3e050418c8f8119b90ad637a87e10e161bc43f687210356000482c8d1d1ff6335a01ec2b51e5600f420bc41719d500f60009059080202a409d813d02b2028c7a4818b015e012c0ad815d007a10f47dc8caf1932320c6458cf9049200bc0f082330e761f8436586e10e16004c02a907906ee175e1ea8499079500f60ae80a9027604f434e8f191e3e321c1fd83f104922b6c11b8cfd007a1cec3f086ca88033c5c21e8d2a856b326c0d5800120b23ecc15a8f8920fd0ad664d8fb3027a0564051800120b23d240c580af0166012c34f869d01561bc437986f50fda1fbc3f086dd0e421c4c39c87870e16356c77a82b519d60d6467283f70bba100411b841900fa092404b8c72856b04ec283813d02b206ac051800120b23d240c5804b0d3e1a540af815b02ba0ad483c904f09321194172853f0a9207042eb85df0baa176c2ee8d4d18863f0a2efc0a3000241647a4804b0476405c0028fd700a9175e1728695188e355478c90170bbe175c7e142b5856a32226adc0a3000241647a4818b19ae424c6534c9b867e028c00090591e92062c02590831e3606b47d98f3b050602ac37886f50fda1f84390870b1936356c6588f6919d1356e64d800120b2420c05181ad1f663cec141833f1e363d240c5869f0d3a138c77a8ce51ab632ba64dc0a3000241647a4833f1e36062c0259083035a3ecc79d828301561bcc3f787390d3e1a740ac813d193604f40ac80a3000241647a4833f1e36062c0259083035a3ecc79d828301561bcc3f787390d3e1a742718ef519ca056c0ae8c991906322c124907c9e3702dc34f869d1e3607ec8574c9b99d23bd40ad815d1abe326c64285dd1916092411b4f198d3e1a7478c50858d3e) (ReplayFast.packedGroup 6 0xa240cb803d00ca0004025869f01561bd43f0870b03ca41640f38ca683cb18841448065032e012c05586f50fc21c2c01e80010d3e1eb43e9835103ca1d3465741e5807a065c1448065009602ac37a87e10e160d4427284df03c90d46000804b0d3e32940f3ccef0a8d07960378289009602ac37a87e10e621c2c37887ed0e920cbc000869f0cba194434a869d0a8e12641808aeb043a176c122824905620acc1a890170c3a33d410481e505da30e40f345db8dea1f8439886f10fda1b74025802503ba0814101859705da0f3465183d50bb52bae0259073022a32a256bc00500a51f4e03780010f6f0a2c2ce47ad851201940cb80010d3e33fc3a68ca68c4300f42cf832f0d3e1974328869d1a563584037902b1a2e18841fd830119663b4c80b80e105da33ac53f813d20751886695806f20560cbc676819700ca012c31080aa8e9b151c07082ed09323efa310c6f10fda1b74695806f2056345c80c8cfc8b3f167c2d0c29b1fed167e0008197056a0c5c1738cff1a32329c225c21d07eb0bb47a1431784f60a1468042ef8d3e151c24c819700ca0b9c67f813b194d0b9e14b8006856b1a7414887b6827703841768fbe807b1a7c34e8ef5007a0ad46b28d5f0276030c06280bd19d234e46428f591aa60b9c133c28b04cd04ee01e82b51aca357c21e813b1aa60bbc69485dd062e3454310800a862f0ad434e83171a720874508431780020a3c225834885df0194000804b0d3a01bc81582951e5e3454123834d0692092414381dd05ca0d3c67d821904061cd439687b10fda1be43a480ab0562063469c8f5919d104ee01e82b51aca04ec82c82e7893e34a212dc23b001a050a09dc03d056a359421e8065032e012c14480ab0de61fbc39c8d15027634a42ee831903c608ea09dc2b51a2a00f46b2843d00ca065c025828901561bdc3e8876909be13946228695027634e410e825b0c760c5c1a0833d15ca0bbc17383510bb23b0218bc63b00ca065c14483170626079c2d0859f1d81096e037828901561bd43f087310de21fb43a48c450d2a1a7415b8f2506a2092412281dd19ea080c67d85a10b3e0b9c12d8ec0827701bc37987ef0d8e1bc43f686e7056a0194025869d0516099c1218247190a09240ee802b05e601fc1fa813b002518be14685d48bb700bc02b45d580e2167606c80b8856b1a7434f8ef50569137679d8d5485e700ac04142b589c600f40fd819900ca0ad41798d2509ba353414c828f0612167226ec4e305e6349415a8275007a358462184dd09c207ec0cc806500961a5434e8319160217542ed862f051a34d406280ab0dee1f443b48341067a0d447e185de8c5f138c1798d2506323444317832f0cba19441808a8285e70ad413a80b5007a138c0fd819900ca012c14a902b051635346888d35018a02ac37b87d10ed20bcc1a0862f85da177a179c03d03f601940cc82b504ea012c271828b1a6a031405a902b1a2208746b082951a9a310c26e84e10d2a0c5c189859b03cf02ac37c87b10fa61bd43f0873119ea082431481e705de18ec76042b5807a138c6b081fb03320194000804b05e6349414181411a9a0d34172830901561bd43f0870b05690c2606180c5061233920a0cd25063221f405c80d902810bce01e84e31ac207ec0cc806505e6031405e8d3504ce320a2cecd111a6a166610e86cc85e7012c34e806f2056091c688802503ba0a1c67c80ab043200bc3788cf50fda165c179403d8d3e1a7477a803c849b3f2c39d40a38d3a028c319403d849a00f40328d5f0b3209d4148829b053a0a5c69c8d151aa634a406281e3043a065c2ce83fb15c9167602580ab19ea1bc42cb87ed1db21b748028d588b3309346af803d00ca000434e86330c8234e40038d291ede09dc11480c50d3a18dc2cb804b1fee34540f18f9119ea1cc41fd87e10e7608ea24ec21d056e3bc4794444b86c2351a15ad04f0bbd093615a829d210a0ad426e84e109c6066401e80650d3e1a7477a824c867f031405e8c7a849b0a5c14d829104ea012c34a8c431a4a34d468880c503c6087419f862f1db2355c01883db00ae1b743f6872d0e6e3e4410182330b3a16641738251049a3b0219fc1e30d3a18c42cb82050e621f84581873b0ece08cc155833c856b138c000804b0d3a0ad431986370c7219042cb8007014635346928d350692031413b8229069e0adc3a687e10e623e447fb8d1086133d6469a42b589c600f4000869d0c6619040038f870146000434e86330c82001c0a080b91a6a1aa40358c8304de093c41f41419a6a349419786a70d52035c0678ce506e6320c137813f849e3f1a051c69f0d3a0c22003c6a90d3a01bc1218007017100f609e8141014604fc14e803d1aa504fe6588001007a354c1a6834905ca0d3c81d8ce91e96351a051c13d027e019402580a3056a09d4148829d052e127468e90751a6202f4015824f1f3601fa15ac0010d3e1a7431982b5061301c40fe8412856b028c2718141027a00042ef8d4d069a0d24172834f207633947fb8fa8807b0004354869d063200f469441fd889602e2051c0010d521a7418c9083007b01bc14b82430c6602e43208007819e09ca000c69d016e028c00380c5017a000465f8c6f1e6e1edc8334001800202dc34f869d007a068c0d28fb9056a3fdc184833f1aa6357c6b2831903f90cfe15a869f067e)))) (q (q (q (ReplayFast.packedGroup 6 0x18e4319405780220a747fb82890002079c008829d07ee08a434e86370b2e0d34172861b065e019409b804b19fe2bf47f78f730a69004614481e7007a0194025869f0d3a1b3402b90591f7602ac37987ef0e261ce43c38c471912326c26e8ef51a9a0dec2ee84050806003c0088419028a08d40ac8249049e320406780969913311c14481e700ae416401e869f0d4e1aa469586470c7a2fea623c5a100ad311676c8d4a80af015c0f3803d0d4e1aa46238c451a2d311e144803d181b1a7c10e89ec80af1b3414481e700ca012c02b90b101561bc43f686dd0d16342410e81e308023b648028d4a80af079c000805705ce347202bc6cd0512079c01e806500961974328827b01561bc43f68749181a3c5c67f8057043a0f546238639056e0c040ff4c4780ca012c05586f30fde1e1c01e869d0c6618c4058840108ae004479c46cd832e063413e86cc8513079c1448f3f1a590fde14a80068513079c01e8065009634c40cb82eb1a760a2405586f30fde1c4c39c8787216a311c82c83f71a31311e69d803d0d4e1aa4622c6470d3e1a745fc86590ca22fec30e85a917e50bae0f3803d00021a7c1754c4386320bb453d47a5843a1e92620c2431a39303600082e685d70b9c606405780ca012c05586f50fc21cc437987ef0e261bc43f687490dba00f434e8cff1a3a087417580570b2e000c00286310292080c31c8331056d303682d8aee95e31a7c5fd4aeb993634c256dcfef04fe34020f3c1e7051a00f400087508f5f137406c85d50f5e02e23a8c69f01b21d423d7c37b1a991d4646980b88e9b1a7c57746cd832e06646a9468b807a326a0f3c1e70c4300f415a8f3b051e00041a483610d3e1a7477a80d91a8602e403788cf0bba346a29ac75101550d4613f8f2883cf0d4406c803d00021a7c34e82b509ba3bd46a6837b01720a2c0f3437b8d3e1a740378d0b119d0d4601e80010d3e1974328869d032e0d441bd8543056a152477a83011eae07fc29a8fc50a6f0bb455545358d3e1884769870719d61fb461e437b8d3e1a7415a81fb1aca10f48564351832e0194025837b056a33b405586f50fc21c2c1a8837b032e01940258001007a0ad467680ab0de21fb4390869f0a8615242a384990cba194409d8ed3060232840ff81c086f7065c032804b056a33b405586f70fa21ebc01e869f191600041bd8d2908930364224437b832e0ad401e80010d3e1964328853711a614d424c80d901720a2c34583d506f51a2e01e869f0ca21a9c5a383e51a4e1a2c2588bfc8c5f05747fa444980de0a2c05c441380e2104a175c04b01561bc43f686dd00ae001467a41e785d634720f2ccff04ce31da01ec001007a07940f380bb0186031405e827d08921d34147829180d602e20f3c03d00021a9c0f3862f05220a641a4834d05f23fcc1ba42918c5e079c82c81e50d3e1a746988ef50b423eec80582908c5f079c34f803d0002150c0288ff30c5e3dac2ab81348c5f079c1468ff7000218bc0f2900b15d5079e34f803d0002150c2a48547093204dc34e8af10c362b6c60681e71da63bd47d88f8f0f4a1b3467986c91eae038452a907905ca1c1c1a287ed069e30f639081c08d9b019402580ab0de21bd43f687e10dba1c2c61e8295188208743668053194e000c0874c419952038483c4c3d80023f82606cadb179b000432e8651051e0d241a68b4586c20bfa56dcaf10c36079434f869d15b62c0e77a900a95e300f40f284dd056a2bc457ec4dd053a00041a4869f0d4e3b4c7f0837495e300f40f2869f0002151c2a182b50a921264032869d1a1234c413e8ef505ce3fbc0c68d4d195a347414883fb01c2078c83c87070e1a1fb43e887210e7a06f409e823a95d7311c1484adb99da0a4601e869f0002151c24c81e500ca012c65680e1032a0a1e0558f77021d09f634f8ed319b9079e13e82871a01079601e80010d3e1974328869d065e079405d80c3018a02f422481e706321d3403590451f723b4c6728cd505220c046508ceb0fa70bb43dbc5dd14fd1d3634f8ed318e5112634f8ed319b1079e34f8ed319ae099c63941e58d3e3edc0f28319032e00f4032800100961a7c2a38543093215240f38caf01c2043c383870b0fda1f843908715028611247698ce5038205741aa8c831a6a01ac146859c889332bc197865d0ca2344418083f185da2a0a0f3c03d03ca079c34f80010a86152418c8281032e019434e843d07e20fec56d88790f6e1d3431087070e1a3b4c22384490fda1f446758afd01721c8439e828d038208dc1558d3a8e9b0a6c3a647b78d3a21e434f80010a860cbc32e86510f6e0a446598d1705da0c0453f47b7865e197432886a70d3a0c0480b8acf03b20dca3d6c355159d1d3634e84470c650a46148859c8bb73f340e041e783ca0a040cb803d00ca0004025869f01561bd43f0870b0bb6127c0f38cae8bb707941408065032e012c05586f50fc21c2c01e80010d3e151c24c86210b420d442ed813b195d188634f80010a8e12640258c8f1965176e34f803d0002150c2a3849903ca0a040328197009602ac37a87e10e161bcc3f7873906321a741a881e304760fe409d8cb3080218c42238ade8803012c2cb8d128277065c032813a83cb1a7c34e8ef5032e00f4000869f0b3e18840f2843d080201bc8158f571da63f141768ce514aa1edc69a41e58c42) (ReplayFast.packedGroup 6 0x1bd43f687e10dba1c2c201428985d6067c82c849d0d3e01b4000815701ca036c011803d067e002c81e84011f12012c0288069051202ac21d843d1aca112e2a38ed3094604ba144c00b207a41640f2804b0de21bd43f687e10dba1c2c14485dd192600b4201c0550bae043a144c6f10fda1b740258c9d005a08a4029419f85d600f4000869f19da1b247a9819f033606440088fc11941067e01e82eb19da1b2419f819f089642d20cfc2eb19da00f4364800b207a1884115819f056e10ec21e83fb0805067e80380690d3e01b4000815701b60cfc02580ab0de21bd43f687e10dba1c2c144819f0ea242947f580528ea301a402580ab0dea1f8439886f10fda1d24124800b207a0874159861d19ea08240ef868b85da328a0cfc04b1952067c68046218d3e01b4000815701b6188434546c98016334465f8ccb197201a421e86c90dab066c64f46c9818a012c05586f10fda1b74062800b203232da2b0c5610a8d07960f28cb2880334d468c85dd1a750bae2d0869f05d6066c0c880111da63282175c03d0d9201b40008f53067e1a7c0ab80e50f0e0a5c06d831700960bac2a38499080233fc6528d1100ce043c38687d10dee1e9405544018d3e00041758543007a1b24036815700461a742008631089a0f32200c69f00020bac2a38499007a1b240368f53067e055c0728787052e036c18b804b0b2e1b5410e87511f22019c0f1873508021ec438787a5195e1ebe17681168f4b19743288301007a002c81e869f0d4e0fec1038ed306e51b5601e9073213e32a2175c03d0d9201b40008f53067e1a7c0ab80e50f0e0a5c18b804b05d6340467f90a51a2a019c7f680ab0de208a47a642eb807a1b2403680011ea60cfc34f815701ca1e1c14b80db00460c5c175821d0ea21e9436a83f5195d1e96328865b079a0f4c1f284a48dab078c033804b0b2e10047c8843b0e6a32c43d882ed1f090bae01e8d3520e632a417580691f7e1b5424c83d28f0f00042eac0b90d5617523a8c3f5194d1b5668c82eb03c61002364c317001632fc65c80c5043a327c0cd83f48bab035c0678188889734442258cae867f000406180c5108a0cfa184c69f00da00040ab80e51a32324c7d58cfe815342c47dd8d18807b002c81e80010d3e1a7415a80a919861374036815700462ccc054803d05163472054c2b5000202a482c828d00ae0c22054c69f0d3a3bd415a8ced001640f4000804b0d3e197432885d500da055c02b830101b60a2c054854709321a2c36485dd1a2232bc0f182ed02261c343e887330b36082a364cd25194e066c310468b809632cc6958d1703360bb4144870d0fa21ccc1108f2881530a2c34f806d0002055c06d800b207a012c00880a90c423c5c6888caf03c60bb4541810d04621c3450e87d105761ccc561861d0415188634f806d0002055c06d800b207a012c034843d0bba33fc65382ed021a1c343e886f70156030c05e8cd702ee31e2054c0110d3e01b4000815701b6012c6958d650512019c0fd870d0fa21bdc05480aa8bab0004224849c8153030c05e80a880af1aac34f8056893b002c83243f7994e40ec66b4309801640f40008cd10baa3fe2144c04b1966067c68b41e7833632cc65781e58bba329a0cfc2ed021902a66758177190d028e1428cfe80af01b47a9815701ca02e406680d5031100f600580010d3e1a746618d1d00da3e340ab40118336067c658400b80021a7c34e803d002202ec062805701460cfc0358f370612029c79d800b1a020fdc0548d18814f0a7405c40a38c42015e00880c5007a028c575803d00ae029c00081e5051a1eba0f2c0a3007a004405e80570d3e1a740538c8109ba342479b8d4d0153177411089e8814f1a2c051c03d0022031434f80a7067e3464035902b01463402053c001007a029c1468750814f004405e81e5007a1a7c051c22113d9015e00880c5017600f4000869f056a015c19f8d3100d60c6405c829b1a0208844d04011807a079c00880a701463cec00582b7181a3f12051c0a70022079c01e800100a21a7c353869d0c360a741a4834d0c660d3c17286390512028c05482f906ea035c76980b905d61b5441640a9865e02a457e82eb080a3fb468a440580961272175cd35087634e2144c29d0c360cbc00082e70146349421d8afd1a51029e01e869f0512322c00880a70d3e1a7458140a78b420bac1448011014e02a4000804b0d3e101483a8d091aa608742a38499195a038483c87070e1a1fb43e886dd0e66014c7c880310b2e3112202c1e7007a1a7c32e86510d4e101476983730b3f0c041034405880a1a7c01e828906320bac68a821d1341101600882eb1fda08741448319007a1a7c4d0420783fe081a144c01103ce00f434f86a70d3a0a240fd82b7080610f42028ed306e633cc77a8d4d0a6b0d5410344058d3e1a7485644038d3e1a9c26e8d2b1aca01bc8158ed31a2e0dcc675821d06aa26a215bc6c91a750a260f3800105ce167c68e405785ce3462008c1e7007a0a24008805700161e9434f89ec80af004414481e7007a0004028869f0d4e0a741a4834d00ae0be41ba86d5105a3e0a02bc69d00220a740f380010512015c13b82b70c6618e41a4834f0c360cbc032804b15fa345411481991e450ade144805704ee0004008829d069a0b941a4834f00961a7410e8f290e5a1fb43a482b706f7)) (q (ReplayFast.packedGroup 6 0x65c032869d05f608b418c84490b3e138c6748355018e2b3c1fd80ab0dee1f443b48117211d167e35383730b331974328859e889319743288d3907ef138c2cf422d80e61a9c1b98d1919ae08b429a42fb8d561aa4137818505f60c641fb841709c633a409f8c84882f1a7c5658a2106aa093c63943f78d3e336463d8d3902ba138c48d42fb8d3e346463c8cd71a5205741aa84e3124d083e092819f8cba194435382fb06de081a02bc0010cba194434e865b00ae02cc05b818b033e330c6658c4f197201a40278285056a028c66882670486091c21e8cb718de092400c803506b2079c05f820f196a14a40938301193e333425282ed09362a9a1acc001189e106c76a8cc4833f015c05b80b300021964328869d033e317415a83591a3a091c012841686b3067c15a900b09ba33b402b8d09200635340008c5d031602bc2ee83f706b20f9c0e8804f00ca320405f80ab0de61fbc39c823504a633da1fbc1ad04fb000462e81251a79067e32e8651033e34441808caf05da0fda0cfc2b519da015c05b80b30d56197432c86510d3a0c040cf81a504fa099c1238185004a105c03280010d3e1a7462a8c4d18d231446298c49009e0bb421e803502ba02fc4888f9d07f2243a13ec057033e069432e865106020ad4057827d07ce074422445378bba41aa24ec04f20dd112632e8651060209f4355869d030a112418c849d0bba405c48f8acf203a31aa24ecd1719d6321c65982ed08970574486444999fe31e46538cd705da057448a419f8cba194418082b500ae02dc05986590d3a067c12380250612105e2d48ed08613000434f8c55189a3b6c29b419f833e0c641848448833f33fc65382ed033d1016202831919361a74271841719d232142ee815d123d112634f869d14fe29ec2ee8416880b31e466b862f1a51100e00086ab1db6319c6288c9b18ae099c0c283fd8c5e31221fbccf9043626721f8c2ed19190dee08f8182867f0c643db427d8002315c18c827c85f3166c61640578892015a0f3cf9b0105015e02b86cd0daa330a02bcf4900021aa434e82b50146079c02b8c5d1a9a137406885dd1a7a04941f3805f008200fc7cb8c6b04e233dc6408253120d01d60008c5d0d3e1a7484283e700be010401f8f9718d6255202bc65d0ca20c0418c80571a220fc465740578cba19441808057063209f4068807505f20bb424f8cb28613326c08bc4e30bbe0bb468a407586321a7c34e885510ae29ec53f83fb09c607942ee83fd01c2345c6b281e30a8e126409d81170e1a1c2c3e887e10d9e1cf438a80130466050c0148075049205640488c8685f3127c68b427d80021a7462a8c4d0fa631a20f3c2b501461974328830100ae000434f8c571a3a349467f8ca71a560344176843d033e151c24c813b1da60f9c66b80bf18f2074601f805e833f1a7c8418aaa814b1974328830100021a7c62a8c4d18ba3b6c62140a3a0a640c202bc057050209fc68440578146347201ecd430017138c6a34001807a002c0008299069a0be47b8803d04fa002e34e869f1dea00f4000869f0d3a0294036815700423e2c0528001033e00f4005903d03a23cec20081e702ee3d6c7f880570bba093c64140578d3e01b4000815701b63d4c0ac803d1e3a067c02b809d19260c24016905e85d71f4438141e780ae002c81e8fe50bba3f9a0e8c03d0002067c197861b053a0d241a68fa9069e0b9457e869f00da00040ab80db1ea6056402b81d12076067467441d19942064c65840a5833e015c04e80a5007a002c000804b0d3a32e465f821d03a201bc7978295048e09241a4834d03ba3d8a0e8c00b00ae0274052803d00021a7424e8cbd053a0d241a6834f05ca0dec20240579f7200f40f3800105320d3417c83490d4e0bac0368f5300ae0dd40e880b880af000401e829900ad0bae01e81e704fb000414c834d05f2002c66041e7807a197432881e704fa0cfc144d049168a41c213ec0c5018600f4005902f1969079e01e80010d3e1974328869d03ce09d41a4834d069e0b9413e806d1ea6055c7d482ff02b2008406d8361048e2b6c1fb427d807a000413a8349001632e413c9011197d079e01e80010d3e1a740f3806d02ae00847c5827d033e00f4005903d009601441448f3b080210f47e286250c3e3c5c10e89a704623bca144c1e700da00047a9803d1e3a0a742ea427d83ce00f413e82950512019c0348d248513002c81e819f007a079c13e8295053a100479d804b01561bc43f686dd061217742cc8d1084fb1a7c036800102ae036c0108f5302b200f4025869d06920d347d48247069e0b941fb806701561bc437a87ed0fc21c8438581bb021a32820f3c19f007a0cbc0058cbf199632e40f3843b087a2bf466741e7843a002c6658069007a000402580ab1fb21bd424e8cbd0fc20a743988fa50699067e5e6803d8016000434f869d033e330c03681570046406c005819f207a00f468490591a3a17742d084dc807b067c656803d033a063c13e8d52807b00f40cf8d31001632b4661869f00da00040ab80e5192e0cfc7d586dd0fda1c1c378827900d2036c02580ab021e10ec24c85471aa5067e34f869d1dea002c81e82eb033e41640f382eb033e416424e869f00da00040ab80e501b6008c01e833f1f12012c0288289195e3264692802d00ce100c05581fb0896357a201c04b0de2) (ReplayFast.packedGroup 6 0x152424c8cad01c2043c38387ed0e421d240de82b302b205741248f99190106ce0c6804f0d3e1a743198631016e165c2a38205093232b439a80e10f621c3c0874111842e33da003ccdd031a1a9c1b980651aa610ec2718111052e06b400341119a62031c027827901561bd43f087311a3a04440d9821f0e9d06ce13c804f0d3a18e415786310b2e3e42088cd1d0d3e1aa434e8acb163608c41368a2e814b1a7c0528ed30221067e34e83190a6d0446052819f000204420cfc19f014a00040d9859f18cd06fe0008c571db6326a0cfc6a700ae0dbc052812506060c2209dc61d17e5029602b865d0ca21a9c1b980a51a2234d467283550602082465740a5827602dc05986a700ae0dcc052865d0ca21a740cf8529060206fc12181ff03f6335466c8ca119a60bb410b899c83f7092432e86510602081c26f84e5062e065c032869503f60d54063901507f608b42ec85d3046630ec6528a891f860c4c56a4233809e3c9c10b868b151108b668b8cfd009e085c79341fb8cba1944180820709ca340461f907315120d4c80b8ec51506081c09e8915011e2a5a0dfc65d0ca20c043538373062e1a740df81fb19aa335c6758ca105da0cfa0fdc207032e01941aa80c7202a0fec0f2804d01561bdc3e8876903f6177467f820985da2a220fdc1971a2e34ac176908e837f1a74200905b20d5067e353805706e6067c224413b8d4e015c1b980a5062e065c03280010d3e04ec6318d111a6a3584672804f06aa031c0df8d5f03f601cc2a1822d0e4e1f4437b8fdf015507ee67286ab1906061409f41bf99ca065c032869f03f602ac58f8ad50de204f43f68721037504ee353805706e602940008209033e04ec0df8fdd18a106fe18b819700ca1a7c1aa80c7037e345c7e28543045a1c9c3e886f70156013465241bf818e0d540cb80650d3e013c119843d037e02aa119c04f018e0d540cb869f0a86151c24c822d0e4a1f843858cb301c21eba116c549038104ee18b86ab0d3e06142a185470a9212641168cd519d633cc63980c1027508b60cb806506aa031c1198c7702ba20241164233832e0194027822d02ba321c21e85d6845b1a7c34e82fa833f1a9c02b8373033e3f74000869f18a23b6c64a419f8d4e0dcc355818504661aac0c2822d19d2138c7fa819f023e31aa119c355036604fc642422d800231441fe8c6684131a9c1b98317000231646808cd9056e06cc69c8fdd0411083e064837c84131a7c63d80bf0a8e126417741ff80de1aa434e8273048506ce32e865107ed04fe0ae892e822f000434e8c6918ae31442ee83190f590296052813e822308b463140a580ae1a74052806f052e091c08b81dd004a0c5c32e86510cb6069431b83010b2e04440d981270393129476641b3834a000462a8edb1fa2313402781ff040a0bb4648413f8d52015c34e80a500de0a5c1218273022e032c05c411780ae1a74052806f052e091c0ee801905ce02bc31b811106fa000462a8c511f6a3f4402783550b4d04462cb81dd004a0c5c0cb800118b234046549073009e038410587351d9a1ec424c870f0221029632e8651014a3444692830107e232ba052c69d036602dc319863700ae1974328865b027e069418082090632029409383e71e0612940e381c9040e138c08b8d6315022a3453c4209834a165c18b8d1919fe34a4653804f09c60bb40ff8c91043e082209fc1b3015e015c32e86510d4e0dcc180813f041e0c641198417807e0df61f3805e8467000462a8c5918a231341aa82ed14ed04fe353805706e6197432881b30d3a02dc31b8301040e165c18b819700ca1aac354826f030a083c18c837d0466335409f8c768467013c119821f1f2108ce0f1804f0e6a1cc43d887e10df21cec11d823307f6093c7f480aa86fb197432883011a023364839844b18f5083e18b8d1919fe335c653804f06aa031c176821f06f906ce02b80010366318c107822d824a350a107cd25063234d4353837319ca0d5456a41b380ae06cc1168417041e1a7c76984e30b3f04946a345998d4e04941b744178d3e3b4c052422d8d3e3b4c69484e3033e00040928c568367015c18b819700ca1a7c353869d06e606cc67f8d0119aa0c641aa80c710e22b3c56583fb09c602ac68a81bf8de2150c3f68549187906ce353805706e60c5c34f804f045a150c2a385490aae126420b80cf037e0c640d9861b007e166430f8ce70b3e04ec2ea82ad134d175634e8acf07f22b2421884430baa337a09dc13b1941187e34e8355159e0fe4564844300bd186e000869f0d3a31447da8355159e2b2c1fd813b189906ce02b804f045a0c5c35383730d3e151c2a18549082e06fc18c84990aae336469b85990b3e0bbc30d81b320de32a230dc69d159e0fe45648431088634cc2eac3d7158d167e32e86510d3a0fec5678301202d0bbe09d8ca8837f1a7c2a185490d4e0dcc18b869d1a32335c1aa80c70b3206fc56783fb05dd06fe0cb80650cba194409e81bf0e4e1f4437b80ab07f60c0480744178932013c0cb80650d561aa434e826f030a167c18c81e30baa105c30d8c73049e0304512823307f61e2a30dc319082e1a741aa80c71f8e2b3c12783fb0baf04ec63645d58632336463d815d1245167e0cb80650d3e1a7468c8c7919ae0574060835505f706fc49589270e4e0fec5f2422d809e1a9c02b8373062e))) (q (q (ReplayFast.packedGroup 6 0x34f2003c007027e02a40d081370cba194417e87570022416434f806d02ae0084106829b0281004600381370cba194409f82fd0eae1a9c01e836f040e0fec054819f0d3e01b40d0815701b63d4c0bb80690d561aa432d807501460c5c05284391da6049c1f580110d1e12940e78cab021a1c343e886f7015604440608c7e822334e469b849b15162a92054c007007a04fc0df81370cba194417e87570d4e0dbc0d98d3d0222045c82c80a8822f001c01e813f037e06cc08b81370cba194417e87570d4e0dbc08881ad1e1a02bc104805e835b045c01080e5041a04c405881ac8367001c08b813f036602bc02f81e71ffe07220f3c6ab0d523b5421c41b3800e045c09f806d0d561a7c7a9815701ca062409880c9035904fe01e8007000204fc0928c6318ba067e03481a11ea605d40ac817700021a7c62c8c4d1fa63124625827b009a066c019819f00fe1ba43f786f3015610ec7698c66833f0004124824f200e315a09fc03d000e000409f9059015206cc6568c5d1a9a3374698804d031e047c03480c7192e03740958d4f033e06a46a981ff03cd067e0038001033e31720d9c6a7007a0dcc00380010d56194432d81b318c634d46728caf023e031c1aa812b1aba07ec0d48d5f0ad2129424d854b162907ee6ae8caf193203740268ce51fce3d4c0ac81bb0e4a1f84385810f0932126c81a8d5e836700f409f905901521a9c1b980070366045c08f81fb015e0df2104d05907ce06ca0ffc43b215507ee003803d0d4e0dcc82c80a90366001c0cfc1170d56067c7a941b380d2000462c8fb5189a3144026819b06aa06cc62580dd03f606a4633843b01561bc437a87ed0fc21c8438581c1021a043c172852b040d07ee0008c4d009a01a434f8f5302b206ec39287270fc21f4438586f7021e02ac24c843b0a8e319a0d9c00118ae31643548fff189209bc1278a36827f00f4003800100ea04fc6568c5d1a9a342466e8d31031e045c08f8069018e09e464b80dd0256353c0d98f530352354c83a81e789360a1a0d9c6ab000231740cfc20f031104fe01e865d0ca20c043538373027e000462a8c59189a314417683551fa226220a9c0dd021900f601e800700da1a7c0a981a102ae0084823902482a700f482c8007026e197432886a70d5206cc1b882fd02a61d5c8128271033e00647ff80cd03bb017c0e4c3ed026106ce01e8007026e194432d83050eae409401080251e1a06a40cf812b0391067e01e9059033d00f6003806d0d3e00f40d08157004206cc0e8c69d207d06ce003803d0cba194418081a11ea605d409b87570cba06cc16f40a5814a081a051c0a3195506fe0008c5a836704940cfc00118c6064662b85dd056a31a201ec007007a35340008c5d00da1aac34f869d0322099c1458247004205540c4811f1a79064609b865d0ca20c043ab8d1d0bba0ad426e41118222081a0a0cd1b0bba352201ec0070cba1944180803d01a20df408bc041022d04fe08f82e0822f01b4355869f178904461fc8cab01462a5a052c3f9152d028e1768d0680eb01340278ca4807b04dc3ab80010d3e31546318c51189a013c142806903220bb415a8c69087a177462b900704ce09246298c49017e00d40f383f91555001e003803d00ea02946618cb5197e0d543538373197e416465e86a9196e09b4125822512f501d601e800720b20ad4051403d807a34f401e811100e900f603a813f022e049432e865105fa081c7f9803c822f01d409f81170b3104fe03a800720b21a7c76981be822f01d432e8651056a045c0a0812505fa352409f819f1a8504fe003813f00e905060008c63093e31a209fc36901aa197432882fd038e409400e9044822f001c03a800120b2315c0928d1a80eb001c82c80010d521a7403a811718ba35346988d1d0b4213742ee80d3027e017c020803f1f2e09b47d78c6b120d04fe00083e718b9045e353807506e6001c82c81171a6a3394692835518e9045e353807506e6001c08b80d3027e0c640a0837c827f034c353837320b2346466b835507ce074409f8cd6835b0fb402f413f8d56061409f8c7882831aac34f86a90d3a010401f8f97008631ac21c891b123e0fe448c4117a0b2000462c85a1022d01d60038001051a01d40a081ad18b9050603a8007051a00040a081ad18c5050615a8075000e0a340a081ad81a21aac35483e700be005400d803f0086167476684390a7a11520a0d059000231a424f8c5680eb001c82c8001028231746a68d1d01a20ad426e85dd00e90506003828d20b206cc0d681408367001c15a840320b21aac02b81850809015e0688416800f015c00380a5998200040928c4e80af001c65c804f199601a402b8cc3062e32fc81886a70d3a0dcc65a819106aa031c0d980a319a201bc21e80ab0de21fb43a480a51e4e4244124861d048a077467a41b3998632e481881b307f614d20d9c0c7032201a40fd8639014a06ca0fdc0c70322013c05586f10fda1d2410f90908367013c34e86330c620a5c2cb8f92814b085c65b4007814a09f400341118002049462e4007814a015c6a6800709ba34c468486590ca21a9c35486470b5218f417c40079a6233740638d0904f2013c0008c5d0d3a001c069811119ee077c0d9863903f602cc05b86370b2e081439687ed0e920acc124824b188107ee063818d0002317434f85430a8e) (ReplayFast.packedGroup 6 0x31c0c681e300ca09e402780df02b608b40168fab06ae1b7436f86e10fda1fbc3f086c30e221cb439b86ff0e4a004c11b81451f223ca411a80ef037a15cc233831b0cee09442848ec084b7415c029420f818a00b406f820e84871cec3f086e103fd08de03280df02b6050a119c583004d08b6062815b20ae3eaa107d05f1f5508263f786ff01d9081e3eb874483ff03147d541fb886a156a0f4c6bf1d71079e0f3815d02b636520f3cda102c237420e8c067063208ec39f87b10dde01d4001807e80eb019c0cb831900ea050a06dc0670e4e1c8c3e887ef0e7a1c4c12d40a98152036c7358e891c4239fc6ff827900ca078c0ab8e3d018e07446e1824f02ba08d439f87b10dde01fc01981e59bc2047c74a41d19d2a38840ab80e1032a01940f2821f03a1079601f80c900d609247cc80950a4e0dea0e8c1e304f2013c11a8fa30e76165c3f0870b021e064624c83e707a1055e0928e9481b7036c70b8e5d1cf237dc0328319050a078c0e840db81b6055c0c88e131bea36d406081ad1c660d540ae8197029240e40dd419184f6019c0f181911bce365c0cb83190182093c11d873f0f621bbc38c8dfb024a37a40ae807f0006050a0c8c1e300ce09ec0cd82ed03ca079c6ce824f046a064439d41e785da066c0f18067009e09ec18c823b0e761ce43f087ef0e621d94794908f042e0d5471541e582be078c033827b0632074611d81c98e7606ce3f0870b0291055e13d8e591c1a37bc6d68067032e0c64070824f046e1cfc3d88719028605740b08e2f0232375a06dc0db02ae384c6fa8197019209ec0a487070fda1c843a481ad1c66031c1aa81bb02b23e64124821f056106b60928e7a82af055c6f3815f035a031c70141ad85da066c0f1827b02be380c1aa81ad03231f840c88e1a835b019c06487250e7606ec11a815904923e620c8c04f0e16054c0bbc11f1b9d057e0928e1a82af078c033804f04f6065c18c823b0e761ce43f087ef0e161cc4391876502ae031c0af82ed1e520ab4847415f9bf604946f44157832e05246fd81251bd20d540dd815b023e37320a4c197009e0bb482740db9c1a37bc02681971cb20c6413d819f0e761ce43f087ef0e161d948278011024a055c71740a9815239ac7448e211cfe036c6c7413b81c2065406280650dba1b843f687e10e0e1c4439b872520f2050c11a81bd062a094454f85011d85036e06281e300ca087413c804f02763e8c11a85970e761f8437080530062036a09dc24b1ca502a60548e5d1cb235fc7068def04f6019c18c804b018a065c070813b05e20ba40c881490286136c28381ad1c5e0d540af81b31ce205dc39d87390fc21fbc385872320f23df40e0417780ce09ec0bb41b381c2019c6868d0f09c202ac11d823703d22cda0d6c4db0096019c13d819f0e761f8438581ad1ce206942b041ad818a012c13d80aa833f019c0bb40ab8e761ce43f087ef0e161bcc055810e83230c64033827b0e2e1f4439e817784760784722413b832e0314025831900ce09ec82787070e1a1c2c3f687d10fc21b7409d873d0ece08dc153908e8277012c0338f850f621cfc56b823a81530a14054801105da379c6fb8d6b1bea01940cb831903c608ec39d87390fc21fbc3708765027637a40abc355067904ee062811b1f563732054c285015235b470b8de7018a08740cd8f4281530a1403281970276065c14280a91cf105061bb813f8932165c1e9413b8632078c11d87390fde1d941a04117834a151a054cdf51b020874054411184b207da055c5310155036e76c8ea880eb01d411d40a9818a3d0a052c5430a8a11c427d4075a06e1c5a01ec6af06dd004673182ed1bf5002e003865d0ca20a240038f590d56002c1338185002201d48184011800e0044147869d068a002c79782c10c6602a479d869f007a001c1478011069a06ac7d680a48153196432885a8801702a48188007051e00447d6869f0d3a2fe4003834d0356002a054c00700223eb46608011000e02a47d6828f068a1a7468d85dd1e7618cc160869f0e9a08c452c40a9800e0a3c1a681ab1f5a002a052c00b19810046328865d00220bfa03ac69f0d3a2fe4572869d066900f609d8af080230b940038f59051e01a4355869d06c20d247d881ab002200f403a82671e5e061412480a5023e31ac4b94075800e0a3c1b08349015e02cc7ac86ab00ea0b34054803f00be047c0c18445012502a6003828f06c20d2405782c50d5209c203ac2e5007a001c1478361069206ac0008c551db6000434f869d13d2086c629403d8022001c1478361069206ac0598f591f6201d4034832f0d5600f41338f2f03a206141248019014a079c08f8fe318d61c1c38587ed0fc21b9c38a80a9196a3d7436240a9849201a406d8c6f06b202a206dc06901c2051483b83f9015302fc04240a58002313c6288edb18a63124070803502ba02fc03f81450dce028e3f68710807b001c147836106923d6401e81ab0146177415a8f3a81471aac34f86a7197a335c69484e30256047c2b48d27030641ec2a58952807b00040c84011800e0a3c1b0834903561a7c34e8c9f0bbe00f40088bf8807b00040038c4d051e0d841a481ab193e177c61c8f59194202cc14f832f0d561a7c34a826703a20614636801902ba079c493891b126e0c8c20f841d1d91004615a81e4800f04fc6a18007027e)) (q (ReplayFast.packedGroup 6 0x18ee05780b1069a0fee17285eb1ad508de1fd809083f708bc0b182171c5607ec10b8e4e83f7087410b81251af1058e11781e304ee019c054832f02c6031431d81fb19c2338c6d0824f005608d411b86cf20d21bbc179807f0bfa144c0b283868de3046c6de46e980a600ac6de424d83c63d8410181ff85ca0d0a0fdc63b02c6031411781e304ee07ec08d8dbd049e00ac12641fb8c76058c11781e3009e09dc03381fb049e36546cb80df005a07fc0ca86e18dba1b367898f6106f6043c0a0c1411f3d18ee31d81630c6e38aa31dc1630c7608ba327c0cb0002076a31dc6371c9e18dc06582770236083c0fd8dd31bd6056412480df03fe065404886dd0036090e7898f61021e04fc7cf420f83f6092c1078dd283f703140f182770d8e08d41218dd282c7058c04e822f03f635bc71581e304ee019c12582350e7638e47bd804f023e37446f480df0072168608783f109320ddc76641fb845e168431d41db812607ec0ed463b83c618ec3668d688c7709dc6bc824b0c7608d22d0c1190c9e168411746d5886a02522d0c1e304ee08d439d8f7b0bbe165c04e804f00ce04946ee8dfb1c9e037c01c810f07e20ace24c816786ee0f4a0b1c22f03c609dc03380a9065e0acc0b18ce119c6368412782370d9e059c715416383c6013c13b806702c6359c12785df046a165c39d90691ef635ac0ca80e1021e12641e983770702004c01b8d9082cf08d439d85a10d8a00d40b2816703f217ec1c3416382320cbc09281e3024e36f412786cf03c6013c13b8067046a058c11b46d38066058403f41638e763e848348f7b0dde37746de8163006601fa159c2b30da635bc08f8e388da70464366c11b1b110ace11782b30d991b3e13b8f7f04691b366e88e2b0d57078c13b824b0d5608d232dc03f0192019c1a7823704923d1c1fdc0950a4e060a159c22f01520fec6c482b306c7092c6bc42b386c6068c0f1804f04ee019c2ef82350e763e848348fd50e96080c15982e51ad6065481086230cb6364a355c1e30c771cec2d0863a87f70fec327c1250c9d1a2e3df858a8c9f092c72743fb815208bc0f18277046a3e843a582b3024a032c0d1806b07f518ee01c81f687f718f40538ea282c70cac13b806706ba34fc6a08ddd1bf63a7c3b7877301be058c0ca810f082a418424d863b07f508be3278e2f045e1aac3458d7e8d9701fc00282348d9303840c686eb0dda3dec233810d03760b941a783428d5f1e8c29684e6845f193c71786af1afe1b241258e44827703840c682770dba028c0a28143045e04ea364c277018e3914363c1e1005e093611a824d00a51abe32786ae8d8b00d40f086c380fe40cc11a46af9c5e1aae731818d023e04ac6f78dd71cde03840ad8e45018e09dc12581e1007208d439d873d0b3e3dec23380ef1eda043a352c2e506e637ba1c3c4410ac20d721c2c387070a199234ac0531e820dca327c6331afe193c345c2231c89196e14e834a8c9f18cc6bf8e450c6f09dc017824b03c208d439d85a103ed18ce0928e628c5f1ad434946258b421cea310c1610bd9187e06b84548c37417c02945ef89320f422f6c0df00e917ae1a887331dd60dca2f4c11b1cc502ae0ce80aa846f09dc11b41d1850207422f3c4a717a901d6140807482a7063c0a945e5831e41e22f0c18f14a90bce03182f28bbf09fc7d140538096014a02cc04b00b10156025805480b7012c02d45d98d2e17922ebc6970bc113ae34c84ea89cf1a64273458b8cd2162a0a1c0650285080e02782028107018c041408780c6021a11cc067047108d60338234828b01940a2407f80c601fa0a3c065028d082e027820a840b013c102410f809a043a089c04d022504560268114821b013408643ff80d20ffa040c063010102160318084890b19ac24244838cd6120a11dc06704750c7634d831c89db1a6427644e98d3213a2190c69b06410c7e34d831e890319ac24045d58fd21f7220ac7f50829174e3fa87428b4f1fd438d43f18fc20fc22d0c7e10e55167e3f087008b331fb4831437b8fda0dea2b4c7ed0f0915863bc87768a8f1de43b1453d8ef21d1a29bc7790e3d14d63de87ba8a631ef43d444fd8f7a1e7a27dc7bd0f2513e63de871c87f71f5c1fd437f8fae0dfa27bc7d70f9913d63eb879089c31f5c3e043fd8ffe0ff226fc7ff0f8d13763b587d4893f1dac3c144678fa21c9a1f6c7ef07d9112e3f7877e88931fbc39444418ffa1a9221ec7fb0d4910563f986a488231fc435244058ff21a92201c7f70d4910063ef864e87fb1f6432743fb8f2e11021bfc77b06fd004e369801287ef1b3c00943f18d96004a1f6c6c700250dee361801284b7030c025825a86a3013c1a8437381c201347b24359808e40321a9c69920990d060698eca867f035c76f409980d6026204ac06b01290cf60388410866b01c420a431b8d3a17a2123c06f048d09060378240862f01bc75f424580de0912189c69f09ed0c2634e85ec86031a7c27c42ff8d3e13ea17dc69f09e9024e0358092812301ac048409780d6025a17cc69d0bd50bc634e85ee85df1a742f342e980da2f5a0a8c06d02a1053e036814e82ab01b40aa42e78d3e13f2005c3ef00150ade0008fc8856b19ec78142b187120f2a156c00118cd0a6e0008c6485130004631427d8002315a133c00118a109460008c4c846f3bbc11a422d843a) (ReplayFast.packedGroup 6 0x63409c828f017a00ac0258065045a39cc162824900fe1b9c2cc843f1ce206ac3648dee84730d8473140d5810a07ec0028dad01aa067a11bc6450c861aca117c2831ce608b632082cc81ab38346bf8139017a068c1b280d5051e00ac162824900fe1bac7bd86a50685067e0fd8d7f000a36b405e802b1cb238340428e6b05020c640cb819f03c2036c37386dd0102015420c83d5045a036471781bd0a921152116c1fb1afe396473580051b5a02f40cf802b1c1a078436e80550dce02041ea84191a22021406a845508ae190c2ad419f9c1a00146d6813982ba058471785e91bad00160fd8d7f000a089c7224005810a07ec6bf8e0d1cb2067c71780c302720014735828f045a00bc722422d8186063412d8053069e1b743718f130146119c0de8def01c217941b981450a560b9473881f983560d0a002c1e10dba014c001800500e9078618c828101463f3c116800d047504e606180cd009601940ac815b1bae391402281e1005e0244049805304921b7436f86c71e263f3c2248281047207e4735813d02720dec1178def1ece0dca117c2691a220d9c35985230a3210dc4e783931cd908b618c81970285067e0428e0d1cb207ec0cf8e6b03460a3c035859c833f35fc722802f05020c640cf873b1f96016473183dd025239ba0fdce0d010a07ec3198e2f1cc636b405f815d031a034472c822d1cd60d8414782c50492047c0958dd71cde37bc06f80330dfe01fc73881ab0d9108b6116811f1bad08b60b0803301be0c640cb81431e5a1c520fdc057010904ee147813a82ef184476340a78356029a0a0c1e1046a18940fc413f8afa0c2209dc1ab0b39021609f80851d0900a613f85df1f3e092479980910dca00a402c4085827e021473d40a98056057412d40a58aee0c22042c13f1c3605040f18279014a093c11a90690dde1cf423380c1027e07ec0c6815d086606f41258085006e152420c8e9d1b12034c1f58454814b04fc70d813f1b7a07ec0a0813f014a36246fd80cf043a350469f80a9008a031c3838249012202540ac813b00a600c42188e9c815334fc6a0822d1bb902960a0821f02ee08bc00181fb035e050409f80a902423e3c6fd803f019206340638e9f046e09247a3809502b205fc37f80a51d4108de0f1806704f2013c11a86cf0bbe3e8431c859720c2188c31d8ea282ef04fc6fd822f03f605040bb824901f63d1a052c1ab086a0292117c0c90282087c11b4177809e019c0c6827903c608d439d8f7b01c2168209fc13f02ee397470b8e791b6e09fc1178e3502ba02fc1358e4a86c702fc36f86e31f4e119c04081bb0a0a3b22135c2530d8908be70b8db7024a3614117811b1bb508be110822e84bb1be4076424b805602f4361422f82c2037c01580bd0c3505de09f80a9028209e411780c70496384c6ce81e3049e08d439d8fcb06c609e47098d9d03c605dc063816900660fb2125c24b04d636d4015815d1a42348c10e818d018e096c02983570dba1b7c37180a31f4e119c03f8081037a097428584410a8e37d407085e11d5e050a135c27903c609ac015843284d7087431b8da68497092c13582171c9109ae1258db502ba36040d7811f0302392412c826b11e9092e10f80c7035e196c355824b1ad51aae32d81e304f210cc6cb465b83c6031c0d782790cb61aac125c11f04f2079c12586f50066374a37acd9500763c446e246ab818e359c127815d032208d2125c24b0d8a00e46ca465b83c609e42198d67023e36543558da68867031c0ae83ed849e1b0a117c14104f204fc1178e131b3a380c0f1824f018208d439d8fcb024a0d8e6b6821d04ef00ac029422f828204fc0fd8db51c6604946c0821d018237d401580530dbe3cf4070822f02363762117c16101d90506706822f1cb104fe0548fdd027e397470b8e791b0a050471a8277018606341f68df700ca03841b143ed819e00a40188e8d0862025412485df0b2e3b621b1c27f03c6013c3708052828339e408d8ddb005a050413bc2191c95050606581a304fe01ac0a080590dba3d841b18f9e8283032c1ea83db07ba3a3474784310aca115209fcfdd028239647098d8104f2019410e80c51bea06540708e49009e077c80c802f0dba1b7c1f68f131ec20ddc087813f040905067ee865b0282085c10e8d78841f033c0bf84330125064639d86f51ef60b941b941419fba050438041639f7a10420a0c1630cb606441078045019e18dc3838249012a10c46f58637018e078c027827700ce038472a803100a61b747898f6106f605042f24707818e033c0f18277046a177c367873b0b2e18e47e58f7b00a6016c001803107aa115c2188e010bde1792381c3810775058e7ee81630e0335b431b8e06841f18dc107815b1ba51bfe2a5849b037a40e408746f99e261bf232dc22f1c190d8e2cd80a71d2108de01f81fb018e06bc11781e30152196c11b81e304ee08d439d8fd51ece080a052c55501490646054822f03f6064408f80c7031a078c027827700ce0d8c6bc81e30496177c36785970c72188c6c9863b853a18d21b1d02120d20d8c11a41918322032431d4191832235a43558d788def043c83681448deb063439e84670de73f6c0dd4191835e078c13b803f032208d411bc249046d06460c682770e763dec7ea8f9f0b2e1bcc06f86ab0b2e06446f546f39b9a03840c8c191021d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140f18003013e016c09280739b1e17b46b4405b83c6056c02d831904761cec7bd814900e5056e0ac825b028602ae0f180ab01d9050e09280ed83c60722055cdbd1e8e092411a873b1d2a06cc6fd40a99ad2056c6b740739bd2056c6e6405b9bc2056c71e405785da17aa001c005010a000c02b80731cf608841b0828f065e384c6908d23053e02a46ec8df5032a038402d8db50056014c34a86dd0dbe0b940518fa7015601fc0408143028a0c9430283630686068c71940ab82ba046c719405b9bb237d4070819506c20a3c06680451c92077c01790190d2a1b7436f86e305ca3c4c051844908ce043c02d8145068606ac0d18e811c6614ac0de405b82b2016a054c02d00a61b7c79e8e1301be03b40168361051e056c6fa8e330d2a068c0ff40738006001402b807304323922039ce131cfe065c14283f51be9016e048824903ed015e0018e13010a360402d8e7b051e03441b0811f00ae0b146fa8dd91b6a0494124819501c200cc0b08e3300fe1bac37386ed0d923dec05184670356043c0a281bd0a563a02032c2d305b9016e04280031b02001473f8e7b1c26047c02b8dd91b6a037c019816104121c240a48df480070014042806500e6000c02d8d9d044200ac02986dd1c36078c13f8fcf046a092414783611e9e093202dc00304d6000c70d80cd051e09fc1b08e072032016c36e818b0499016e147827f00ce013c363901904921b741658599049a06440d58e268007000c7ac81e08007088400180ab03c609fc0fc823500b608ec197869b062a1ba437184670dbe3e9c14f8dbd1c7200ac054825702ba06f4040850b1a7e3b22055c00300b60a3c13f83650346093436e86e880b7078c13f81f9046a09241478361058a02bc12683430dba0b9402985eb0056365a001cf59044209fc00186dd03c63f3c11a82490dc6119c7b0835105ca016c71c82550156377212ac0cd008a02440ac86f280b7000c36e827f03c63f3c11a8249019a0a3c1b082c48007088480c805300b6000c72783d5019a0a3c13f81e306c20b1412482350bbe37ac39d85971ef617bc087407380ca01cc0028e2104aa09ac14886dd05010a4613f81e31ec23f3c1a8833904750a0680c8e0684ab0954135c2191c0d0956710827f07ea379a117d051010101ce0028065044201ca0fdcd970c423732039c06500e600120fcc27f0e763f2c7ea805300b63e7c018802b07aa165c76b8dc482a7182c18440e38ea60d6a055c0df005a056c30d407384fe078c0398dff063208ec39d8fcb203237aa039c27f03f63d0c17680e11ca609fc0f18067009e00bc370901880cb0014042806500e635b46f380e301a20a3c13f81e300ce013c05582c5059a092411a873b1f423dec830815f0322389c0d580db1c06373c1a182e502a5064621f86411c51038e0c780d582be380a055c3611c3501ce03980af01a20a3c1a483611b1101ce0398d6b1b120a3c13f81e306c203546b3819f1ade057405540d586c20a3c13f81e3033e35bc06a80ab832202aa06ac361033e35bc144828f01aa056c1348d69008a083c3598645059902ae07182c480e701cc05541d19e263d52039c1d103c609fc03981f904d6393a105c5770b1907e60ae8e3880e701cc1478361023e0b140f38249046a41a4377807f006600dc7888de283a304941b2828f04fe078c08c82c5049208d483486ef0da63772055c1d104fe078c02781e1082e365c6de828f00ce0d841628249046a1cec7bd837305ca047c0f380ab03f23722055c73d1ef20384055814483c306340ca8de8833f068c1b2828f04fe078c1a182e5033e0dca0e8c1a3051e04941488dbc833f1c241628fa101c7092411a4065810a036400280651c4235b46f380e31b3a057c7018cc9198e09fc0f18067009e0bb406d8dcf006605a40a980dd0e121c3c77583f71f4e3cf47d08f330d960204077820b04aa095c287839108c615cc1bf840481c7379c0af8e031c0e0bb40a3815901c6055e02781530072037412e414784fe078c7a38249046a1cec7bd8de7009e0bb40a980e39b9e036e08f8e1a80cb001413f81e300ce013c0328157033e08e41178c5f18c2363c6b7831900ea07440f080db0476000c071825504ae1b9c0de873d1f4202042858f7920c210443578146845f09fc1358e5303c6188424e822e847309fc0f1815d045b38f418c823b0e763dec0a48de882af096c116815703c6188424e823884b709fc0f181610392092e0ab827f03c60c6411d873b1ef6052411cc1191b990796008835080cb0014032822d000a105c0f2422f9b9a047c6fd422d9b1e12746b541e59b8612746cb41399d2a078c03a80df1bb90196042800504fe078c032822d039209fc0f1813903ca056401f8093059a111402f41e583c609fc0ac8f47049208d439e8891033e0d3c1178e3d02b60792117c27f067508b60ac800504fe078c0e4800504fe078c09c827f03c63d1c12482350e763dec0928e95029237ea0fdc197032a37fa032c00504fe078c04280650393363c18c823b0e763dec0a48d6a80cb09fc0f18065027304e46e1406582b23d1c03282bb0681067e0cb818d1c7904e618c823b0392365a06ac1591e8e02446b7804502b635a2032c03f00be110c0494005810a39640cf828f0472001406c822e800b021406c80851c1a07ec6bf80051b5a067c06a8e2f0472) (ReplayFast.packedGroup 6 0xe4605a80ad05990a0634d832505010dfe456801311510dee09e88ce86ef1984170436b86d623a42ff884e86d717cc2fc885086d3171c2df883486cf1a6c14043658eba1d521b1c33111250d862fe843c859f0cbc167433b80e201bc2fc8603067621aa1acc07100da0d4623882fe858f0734163433b8026219a18cc8b5096e232218ac8bb096e236217ec1cd06e10ba6035806d0a42073c0c242cf80de01b470e8e7d06323a5a163c0fb03010ace33e868e825704ac2014295833e1202148c67d09921ae434742879bbe38740b08dbe850b011c04a42818bf208c42088fbd063907c60f881f30cc909ae070820884d301a421d859884b703fc17142558b8a16fc5ab424d8b6616e42d68b5084970ca41ae42438ade162a11dceb30652408a11cc4e307fd08d6828807e846714d421e422d80de0a5405c42198a36061a107c3d908fe01547fe80ee8413013414342038d0219920ffc4a307a107ee16780b1058d07e6293808f0311079e147834c83cb117c254848283c70c3c80f41e18a3a1aca055c51d01550776238831283b703940a741d38b4e1ed20e4c6070d6507161c483cc83731ad435941b38772006c1e141ad819e02520d5c6610b25067e27e843c8323145c2358490809f102c027418b88d612520bec30b05c5059e34182fc82bf0eb4234849282b7101427b85d882af11a424841498d761aca0a3c51908160bea0a1c4f9087905063da854c827313f43f5868882571e7424141258fce120c3248688823f15ec2bc80268153140c054411ba05a0d72086c1d3038a02e2076c10905c1036e3ca853d04c503563d380c18fce1a22055c6bf0d6502a623084ec814b0a5480440a18a320bfa04ec0470125026e2be82ee8107030420d803701050216290818880eb00fc049405b89e20ba2027c4710a2a14e417d402981ca06840ba814e8027182405240118b0a08ca002c5a30b4a1992001c06b030d000604280050006027c00080111b02030c05e8e331b6a384c724806b007208640ef8e7f1bea0bb40a48f450405004600080030176004471980bf082e36d2008c1ad0003000c04e809f0176001404281e30026000406180bd0022380c6ce826b0052373c0228f2102f601d41078249010e08d40ed873b0346046c7ea81e51c4100a6135806b005200e614781a30b3900a67108de705da03741a88f45021900460018013017a030c04f8005010a00446d086f1044236540148dc303460d94147802d049a1b7402c8dbd07ba04a46e3402983c60c6411d873b1ef605240fd40118006004c0618005010a00a41108011007238e41b080ab1bd100e60228365034605ec32740118052000c00980c3000a078c04f822d03c63c8412482350e763f541a8811b00223a52014c0030026030c0028085007200a410c8f591c5500a6061809b013a027c05d8f591ba200b406f802902b237a402786dd0dfa016407783d507b611f471f804708621c0a027c1e3009e1b32014c28f00b600a46f4405b80d60f6c71f83590b3900a60f1804f00b200a436e85971e260dec159810e80af0e141dd40398006004c061800503c6026c04f804f007238f46e8831901be00b411d873b1f963f541f883771c56086402c80571f3d00e600980050006027c01c82191ca6078c18c823b0e763dec0a48dea8073000c009809b013e001404280391bba037c016805b1d29021e1b586b28073027c04d803901be00b402d8dff1ca60da4000809d013e021c00d80471d520f6c02c82430db9021e05d8075010e05f4359855b0c8a0b3c0478458810f027c05d80910126092421881410b123aa202dc1e3009e0c6411d873b1f963f541f880591f3e0ddc02bc3d50b2e0f3201ccde100ae3732009c003000a02140098d6d01b6381c10d805b1c42381c6e780391c36381c147809f01760d8478882c51c4a09242c4814080b7036c02d8d9d017e035202dcdcf02be380c0a381591c0e379c17681568027000c05d8005010a016c00980a9010e047c08c80a08153004c0548d891af2086c1b083fb068902a608f80a90436393a054c0bb023e01141078075015237ec055cf670bd502a61b38d430d6501d613486d4802702ec03a8013010f359c05f80ab1add004e0098087014336f405f8e38810f004c05d819f1bf5004e14781e30142027c05d804f06c2049416682c503ce062c31c824901be08d439d874120d2167c7bd8fd509ba02a400980bf1b2e0dcc32082010c4e372a009c6ef01363684019808701de004c1c88f111c7d02a67b3835080eb02ec03a8d69015602a46c480bb015635bc1b08d6b1af23d9c0ab40ab833e35aa03ac0bb007e01d40ee803f00d60a3c0f180a1013a027c05d8361058a0b34095824904d218e411a873b0e823dec26e80ab0276190407680e106e6043c10086271d5a126c75540ed843637aa055c1e3013e0a3c05d82c5049208d439d82cd00be026c04e804f0bbe165c055844d0c820be44d681b913e502ae7bd8dd11bd2037c08784991ba238ac01c816707e101d6035828f00e7068c05c405b80e6016c0028003013e03b408f8e95093a37ea039c0050006016c03a809f01d601cc11c8159015501d604f811f01d901ce12581431b11016e00281e30006027c02d80730272056c0c580df00ea370c05f8e3c8317374405f8d9482b702ec20b4139800a000c04f805b0272)) (q (ReplayFast.packedGroup 6 0x3bda197c3051e0d08b60d1822c85db0cb417641858d6206140c1804501290c562ba858c85fb13ec3e142ed8c0a01f420284f5084d03e616b80f905c10b3e1d183b1004d0a46266819084af011c04c413f80e201bc09f42539cae398c2ee8e6883ab0754000826f0616095c41a88e50b7616f447782531141095e0ea825704d717342d9883084af075441d830b0b9e16dc473889d04a7135c77241d5800209bc0ea867b11e223cc2e6883a83ab0004137830b00ee075447788350b8e11f446f41d5800207542df85cd08fa20ba0eac30b00ee000441b85c308fa23820e6c67b00ed0076035806d0399000643e801d0002214c0ea882106161afc129813d09aa1a3c12b826b050f08c4476426b80de01b470842538616094a12bc0b500e201bc329867b050d094e35f88d30a2a01c403682ff0caa3ad210ac6770ae23b0200ec01d00030004479417184d6163a0b1c2591b61007600e830b0522231a00ec01d06161ae405a80b3069a0bf2055c67b0d19007624c830b016601b400e854101560f0c70f40ab91b614ac469401d89320c2c00e80778d721a3200ec0b300e201b432a854505cd000643783f10616214c03b817100020fb44108163003a02ac464401d8cce02d4035806f003a01b4283813d05a20c9434d8e111b36379412b84410a8e0c7c176820d1c15058e429830b02e22084168832500d601b42f882150a0e04f40b18d9b04a6381210ac07700020fb446481d90d5a0c2c05a80ad06ea190c164401583b20dd2000c85300ee0c2c0b88821000222fc11885f905a20c94035806f0a22058c46d8db102ba0764718400190a601dc1f8830b02e2000441080b500e201bc10a88d9002a229c30582f906121acc2be86bd0c69005645b807100de236400988d500d6007c00a841900fa0cda10ac6bf061602d4059834d03b20dc201ec07100de004c035801f002a182c27840018616214c03b817100e201bc19c85150a3e0004118803d102a0c54407403d85a2199c11885f909fe0c9434d82810882058c197853d007a0fda000c85300ee0c2c0b883390a3e145427f86b105a219cc19286670d36085400082cf115a0dec2ad42cf861601c4037830904d7198416e421580e201bc1678811102a207423083090ad63b02000c2d1064a1a6c035806d000222b41bd826a800319cc33380b500e201ac037801d00da004c184856b0afa0854000833b0c0a01f47608d9b09ca23442df88ca86770dfc4518ec108c2229219cc4ff0d620b4433983250cce1a6c038806f102e22dc19c85191192118409e833b11b2004c18488d50ad6180c760433b85a20c942fc83f486730c2c40b88a700fa22dc038806b003e0054037806d1b62366c11883fb0026235419bc3c1073236ea18ac3f91cf50bc628780c0858f183c359407780ee0b1a167c07100de17e4301881d00262062163c82102e301ac03682c6824b18141bf407790a60c94333869b0616143409280770676217c220841107da14dc3d18863027a0d4c430846902e201ac037806d0982367c70a82531c1105c628684a70976216c3ac885d00fa05c40b780eb04c306bc0984077824a22fc1f683b907da234c1858853024a098428683250cce1a6c03b860308221e8c1a988c707da152405a80b300e201bc234854309821294774867f050f0c2417886070c690986333850d064a1a6c03b860308221e8c220854705a219cc0ac854904c20fb414388cf06f60d4c18f88c509820b3c25d8314850f0c9430182d104620ee40b14261864a1a6c30184410a7a1044038806d117608c42b7828102c60ff4197813d08ba22d405082ff114600f601e807d053e098203bc6730a1a152419286670d3601c4035806100de01b4143843d082a14d43f28689094e12ec2588077062a004c45c889b11860fb423488cb0eb204f4454826b80fa366a03bc2d10a1a08c41408e111be636c473d8339066e01dc0ae826b0876154218ac4a702b201ac0368315118a227c1f6846906f61d642198d9a850f01c4035806f0be218142fc837f11c6004c45d8523076610e2092c50d10a60c94333869b06160fc425b8573024a19cc34487e5082a180c4714125896e1434333806b00da0cec4338415024a1f940758689050e19c42e28861098e216a2b9c07100de004c25b850d02b20c94333869b00d601b42b985a11d661f9420a85f10bf20dac35e86b307f6384412b8d9a8b4317342dd886d10d2167630785998aea163a2b9c50d096e0c94333869b0ae610543f28eb3104915ce038806f002617e4419455b80e201ac00f801500da366c70d841b1c3211341dd44f18872110c1df44bd80e201bc30085f71096004c427449d8a26141c452447d80d601bc30b827084df01ac03782c104dd118e035806d0a4a04240c341d580d601b40ea44598a3a12f40ab443380fa22b220bc417105e16b441844178b76171c46e43fb89fe0c9434d866710d60dec33985170a2a146418a88ad0c0a0306060840287ef203c09e88a486b302cc038806d06b2151418043f58462058a1f8c0b5016601c41a6800686f70dec40e41d58a4207540c241258a12199c25b843d080613f4092437f80e201bc2fc860306fd0fb6038806d0a2e0fb20e6c1cd03010fb623582fe878720841dcc13d11a5058e34d806f00da0c8465d816284df184c137436386c621ba1c9c33110b9) (ReplayFast.packedGroup 6 0xaec12341dd8a720772404c69b0d2e2c023ffc6990d362bba3e5c3b70f951ff61d3846d88da12523fdc62b063511d633f84748ff31fe45d8850b16d91fe6284850f16f9058e73a81631c8d1a0630786810b1d1efe3df8bb30a1e2dfa3f4c0710fd11fde28489da8feb1ebc15847bb8ba216e4505414d829a1eea3f9c7af07951fc605784548fdf17444f647ed816211523f4c383004d1f8618587c08f630cd42bc87b08fbf037408747678cba1d9a3a3c3290e8d08766c58e87043a39923eac7d514e91c3658283311589098e11882628d0319843b443138f2a1c345d2414b82960c4a16cc68105b219923eec60504c91f665ad85bb137d1f5e1c082da8ef326744d38331136512163bc84848fab30d41188b048c5b0c2431682408fa7163c33085790af60b843e8c0f5004d0b6e16a82d7004d0306333866f01810b6616c82db004d1f362dd8a108f970e9c07e87c781f20b8416a80268f7f14242858b6e82370cc4191811a89771494758802701ee12420a4c5210291070e0c4818703860d1a25cc7bf097212ea3e0c0fb05c51efe5b38bcb096a304225cc4b9096e2d2a3dec1a50a891ede3db8e5b0442360a3ddc47906251ede10f82291af90bc633384ad05e11ece04782708f630e0c2c944e988c2140c27447af8cfe16a23d6c67315851ea62d78c2a8f4b17142e385bf13751e7e2e389ae8f2f07d450b44e989d210423cac46108ca2e7a3c9cb270652298a3c8c4b11735150633385408f1719fc33285eb8afe17aa3c3c4ad17b11e162e389f88f0714244e7477f897e055a31dc5c7130910961cc84250c751dee2b486e6890b12145d945a5820a02342d247798a1214045d344c5898a1a423bbc5090e2114f629e87c48eeb1a6434b8bf48ee70ea439a46ff804a11ea37ec6fd0dfd1dae1578a2c8ed303ec17047678616407a3b2c4450d811d8e307858e8ec303ac17047599d662ac2274c7a309d11d5e08282e086230c447724751876216423a7c69718691cb609b872c8e9b15d42c846c58ce21b12054c3f901511d2e00c80250775080e2ba82028e631a5c39844bb976612ec5a047498a12140c5f54747854e0d6a3a2c0ad08b502a628180a88e8714045d2466f8ce619bc55e46af8cce0302275c5010a9a1abc27547418212149439fc4950cc60b82001c06d0005072e0e58189019204ba39ec3f902811ce639c85f70e7717e4522473994de18145ca41418a56050454f47278e4e17dc2fc85f314811cde39b85f70bf2290a39bca6d0c0a2e4a39ac52501fa133c24b47338c1e06e2364c6150d911cc634c8bf88e5b06bc0c1472b89ae3b8a1afc4150ede0d7a394c5090a022e8a393c7271722181453547278bfa17fc51f47218e4216fc2e58b4e8e4330642e28b5c81230114048471f8a1614045b941d38a1a074a38ec46509cd1c6e2e388fe8e33183c18a47178e2e142c286893a8e2f2dec289895c8e2b1c545bf851312c91c56285850d12811c4e1538ec88e23291c2808a488e1f180c20a470d88be2f3a385c57b0b251a0e281850917d11216281850917d9109624287c2852b19ac14a438b8d06129217ec42505fa162a19cc38b06711c1e25684b717a51bf62fa86fc8e0701f4212470180fa098a37fc6ff0c06180451f46ff94ba18145c046fd8bf217dc51e46f58dea1bf449a850b12851bf6286851316d11bd628785090a2224e2379c94b0a262db2378c1b7070d1bbe14f826c890b13f424246e9833e1212372cc0109522f72370c38906791b562e885b913f51b4e2df85c116bd1b3e198811a86431d8419045418ce215020a0c75b02811b36069805e8d97171c50841f383e6163a364c3ab06291b1e06b845a8d8b12b406046c3836e05ca166c0d9059911d623a8664815311840548ef909011abe3d187b28d5717543e585d88237046c75943b5876a164a352c1a10171056e34b815a83a706dc2a981d302d91a560f58293048d150625880c085db144c17640c7818e150232dc0c3037918ee2fa863a8bdb0c9c2f644f181be13c212ac5ad04a90fee0d483fa89f700cc27d43c18d7a0f0201ec51f0079090e2fa824283cb14240f242f3817a0bca329c69f02aa008c34e8f511e6a069c00344bd8c0a12f2327c0fb065d192634d887c80b706a402d431785260c5a06ac67101aa2a7a322c5770c12163a31dc399048518de31b863b0bfa17ec5c0463b8c6e30643008b908c6f17cc2fb85f5170518ce28e84908c4f19d43388c2e8c43170431046258b8216d42e58c148c4718845a985cd136918862e785cb1401186e5de8399171917be2d585c10b7e2d62126cb53049a2d3211ac02b046901d606480748bdb141c78445eb8b02009a11ac0bd046a014a2f4c6b5061e1a322f0c60b0b06102417745df8a421aec14445a58a4e06222a0c1690a8108ce11985528b47136c1ff45a188f619922cfc35f0aa614d43ba457388320eea2adc5630abe1aca2a0c25900fd14de155832906bd13ee0b480bf010113c6019816101dd13962cf8714898f130c22a443384623aba213c6710d110ff60db855284ff09fc7cf42898c261aca005c00b05110fee279854287ef1844303833c87eb06bc09643f18c1e16321e1c44b0dbd0f0616083748773185c359438d88be12021bfc51b0d650dee30b81ab05b90cee06f8161028907be0f7820c86730e34332433789e6))) (q (q (ReplayFast.packedGroup 6 0x7c092807b0c92226452c866708061f9c1038815101a204434f8eb304062012103c07b1132007c092864914b2199c0ea84111f7a01ac037884d040e221c1d9887704623abc4328163860a058a103c01f00f6075444c812514b2081c426806b00de098c0db888104de01f46d782251051098e32482e6840f007c03d889903aa19240928a590cce10543da8207108621044018849096e0ff2103c01f00f622640ea8649024a29643338405040e098c169833305cf199c20a87b500e201b42a882330a52206c173831885a7007c03d81250c92226452c866708061f9c40a880d1d660b4c4024393943a105a169ca59101a0b4a131c8a7076621dc40b807d04c50cce0db888104de1c0203dc01f14b2199c05a80b3015a237c50e847d03aa0b2c3f1834306ce173440388271052208c030c23100e201ac030806f00da0aac03d83931ced01ee1188e791c1e37c46d78e7707e60654070807b06660cc43684367917a22bc447887b10da23a4428850f06460b4419883668fc702b405a847d05962874035806f060a193c3f188af103e28fc428807d1b611f8e1828a5900de173441488070fc60aac41382311ce9201e50e883283ab22a40ea4745901e201c1928802803f204c46888df0a32007c3a248139026296200fc519003d204e40c8812803f01b40388351003e110c1e542f18ce20bc210cc06b00da086240dc81b095a12dc460481b916612c445b48198a32111c1ac4813888a225c2e8882c901b0fb4408806d095a12dc40981dd102d200652c887b0b9a209a3f1c47d104511764288a3f105e22ba1c5c61507150c5675987e31d5d0b4e1f688110d3e080e40082d30c9229642e385d10b762064406881b0c1e11f410183150d9211741c78125052920fe18181d484df21cc1378a1d08fa2234118884084df21cc037826f107e212c39782311119202e405888d110a220443c887284df296413788b49097296442585c7104521e6118882e907f296444485ad1115105e037872f082d20be038806b00de01b403e8db51b320fe409e887883c31aec0f0480f86560cb41938873105e20fa24ec49d102a1414222880e9133226428885130a1a228c464c447116d2266408850f0a12203c2238816912b14142808895088e226224ec50d0a0e127422388c88767296403788d9143a1cbc46a85ad11ad0e2e29183b30715228645085d11069234652c88d10b9a20b2415c8af0b9a20aa452ca5d114e14044524a5d8a0a142c464484d94b2208c2e385bb1096167442644bd899618ca20bc41714b1049609284bd148922d644485c7105120de41b88b50a0a228a46fc36914b120be52c826f08fa0da61b4882f0b9a237a1b4c36914b323cc00f8a59079a0f4c18784c494b3007c33d8a5d0796132452c4a5d89ae19ec52cc30f0d21067e0f2866b033d1ace34f85150d6504fe306813e91d7186476348e18bf617cc4708a1d11d50c1e169830705b929561108229044e39021afc50d064e1a6c0db835e8e8b18543a24287850e21f23a2c74507560e2a467c8750462233a523c47d10a51a4e1878692947f2144474823110f50b9e23882e6946f195c16e4a2f8c2606e2516c6970bee144c20a40a1804611dc050829305f528964a5850912c528862868509128928760378071002528460668092940f1a5c2f986ae8a7b180c132853d0b150bce82882f293d309bc00049cf81ba067408749c589e63b9a13cc42b019e115a102c279040926ee7d384fa8337066c3ef46ef86460cc4757835b04561bba4d7c331041b1a6c1918ec883db08340f682dc9353128c1584299853207ba4d0c0450131262616a82dc9177185c2cc47fb8c2e163a064c525117500fe01f80c88e5f15f43fd41f78e5e11240fb49558c2a16524a9c5250929250e315809a92730a5c12349378cee080443449359d5e0cc436d492b8a46125a48fc66b0a22105248dc3cb0036017a488c9191222280450985ab1411246648c891b13fe16cc4fd491b8b5a16fc50349198b76171c2e68c129223244460f85b7182924462d885c31855243e2e48c1e844700bc111407f805601fa486c0e1021d241e2e388fa91eb03840a248f183e20902111c22300a523be1ef905c8a9b00ac02a431f85a20c7a149c1a9029d07ae0f58293041910fe21f854c91cf102c05048dd82060b8a36bc6d7084d131633e84c4918f040c2678492918b1a7c28d81b89187198c32b84a48f5703ec0e545338a6605147af87aa917f15f42d448bb9d62123a45cc40d05f50c0e1818f06915b0c9c20a48a98606019244fc69f1df5226e2fe89c4912317cc2fb89c690e3067424d87de8cb7152c0c9865a841f00b41074353827a0d4a437c4cf0321128622f84a090d70eb41f8486985a20cc417a48678c261af4160864690c3183c1d68314818f00cc06345e7835e179a3fdc6070ff50ed630c83b483bb14540ee414d8a360532412c6171049217e34f869d1e763bd400342158d2e0852368c04d0da121760c787de8e1f19a4387485b8afe0f2a42bc2af1d9121562668632909f213c61885fd1725213e2f985f7172d0ae613982710572091a1c5c06b00e210e20b3c38b0cc6059a064c0c9012921162bc83a70b1920de281850f114920c67ac80068a83142c2a04335866a001a412c57b0b1d0d1e0d083468e1b1c3459c481d8af61d8a29cc27104e6) (ReplayFast.packedGroup 6 0x13c2127c195121901fe127807e83bb0f9477b83890796077422a43bd87020ef20abc10302ad059e0db816689a310447de831e8913153c213448782020ebc249443f8cd604aa1f6c32b10ad096635e83ec83ef30bc61b861d186900d610b81df04b200d40fb4265865a01f42898ebd04c9108e2b2861e873f1ad41cf41e7851e0b2405781e688430b7432b868e85eb1d4c17a44018c12082a1e1c69b05a21f6a1d4c3330cbe239a1cfc4c905650d8e25483628607063c0de42878ada19d420042838756255211cc23912060c8c480423986520c9448b4233865a0c9c51442278cd61ba20a7c14f02aa06a417d420f8d3622b20dac331161506c6113858900b20f0c1cf416b87b2196c7e6828682cb037c1074143887608e20a0c11f06d5035619381430bd901e6072815080cf011404940098012019c26884c117cd019e004852300ce13445cc406780ce002428b851d09fe129c03c84d10e7a2ff203cc4d11821019e00484d1186900260048487099e2d842e585c50b7230cc60e871918510026004852300f21ac424384cf167a17140338b8680f3145c1fc84cf0fde2d1a004c51d0a2e148c0a0800900f217dc39884ff094e03545a584bf17b219c4357851d064e2bd206ac5170282002425384cf168e130406a8b4282b726fc2e38b5480f3133c59e40098012148c24480790b8a2e1a03cc523116206aa033c5b90b1a15d45c740098a2e1cc424484a700ce00242e28bef0a2e234c0d540678bee147446d84ff00ce10841cb81ab1805019e333878f09ea1f9c202832b16460c0c3ac40098a2e1cc424384ff0d62129c2e880090b8a15ac2c68a02801317442dc85cb0bee199c03c84230f1a13d426f87b9080a175c2ec8553065a0c9c21f828300ce06c40da800880f317dc031807d00f20594119840502b606c40ae84f709d6175c29682830c52137441c86fa82cb018c0b5832702ca154c27587b50a5e14b43e485d70bb20a0c004c6290f9e13747d086fb0012410a0a0c9730a3a148c4a0851712b60fe44b284ff094e0504260895083571ac41d481ab05c114a635d81c8849b09342d585b5136909364db85c113f509161268625048a17142dc8c12848b18941228c1e829714ec0a542458b0e18943d44025804a090412282970bc10616309818489df1a6c19386ae89d3184435d8eb8893b181c77b894283931a740e4445d946e1a4220bc2db05c10dde1bb859087e715d43a84305860a01921f6c2c106dd0f8e309861908ad0ece06c845a82af13040ab43a9874e0edc24687c681eb0b5c07a82e087270ea4495438b875a124c32f83f086d7185c2c9436981c21bda1b3c4ad06c7117c1cc850f09010d26194870e86871e1460143338816054a18cc10b05c10ba651285110a1a2ec214ec7490e862ec212ac6990cd613a2039c29d00e5093612682550bde2d8a04dc60b01350b9e2ac89c485a710a422b42c583d609c214ac60d04e509a60c98268850f030c02a426f8c82116a123c3231269088e0f88246818b0314111426b87123b32131c3e3003d08ee2798ef4844315742a241858c22061210dc6030c02291210ccb2d15f60cc455e4207956e2c9c1988af684073acc55b41d5930a16ec534414b8a36052a0c0c61b182905ce21586e082cf0cac286859e82c718ac45f40b5816a088410d8d74816b390c1138d7c80f706a42778f5080c301ec52a806100f629546b940b3953a2b8c1988b12815b2ba45538331163101ee1128227043635ea030c21f1ae1007e021805e800721f405a81d504062964001807b02e6287400f869909b602cc19280ad111a222c41485f90e3217441c7834900c221fc0c08163089a0eb42308295060a059a056c0ad016a07541018249058a2964001807b02e6287400f883b0ba20a9c476807100de08c473c83f90b3a227422288aa8407291c03d4181911621fc430888282e729642dd883a82cf129c059854302ce206a0b1c8730cce216416883630501018626d806b00da140c2808895093a018422280fd114a073c0c04061919220da00ec6671d91000e52c8369003e296450e800308fa018420c816308ba207c33380fb0c9e00741b34163803e1a6452c8a1d08fa0dac03085050cce05cc20884df02c6173405a80ad104e0b2452c85cd040608c44114203803e0fe4038806f0bc618f473c417394b2173423e874501f600744148323100101860b988af04061b240304203914229620b9c17314b2172c2d9861512aa16641d5889c82e720ac52c406194b209ac41a85bb11c9000e1c58a1d003e136c05a80b3015a01c4036847d020620fc3f182cb0686058c400800302e60184522883d10060fe4198813d1c4105ce4058840800714940014163943a296447485cd100d0186038806f04620184457886d07f20cc473f401f803e0fb4468801f07da20b400f83ed14b2171c2e885bb1196225c43088cc803f007c23e807a824b03ec001407b94b220ec2e388e2803f02b405a81d514b2007c324812502c61d14162807a82c7199c07d864f05d2086443188a5108e0c6411d888480f707544498853104201ec101889903aa007c092864914b2199c05a80b300e201b421e84f90726058c28a834905fe198c458807d050e01ac0378db31b5e0d543b0817282c721d403d86491132296433384111f7a01ac0378393119e3abc0b188628407)) (q (ReplayFast.packedGroup 6 0x1632411c9790b8e288a410c4450b95207e2e5830b00060b7417183c5103703fc16d4819860a261c2e38a7c902f0c1439048158d2e2b0238cca210e322ea2409ca310b8e25ea408c3051432171c4bb480f896e1d82390c99d0b8e2ada365c6970d961c823c6c3051566171c4cb446585a211922e5c5cb0f191cee33386890e761f92406c5090d5d147628e81568d8b1b1449e850512ad1b16289850716e9172e36285cb16ca17344df480b90160c8c1948a26901728cc1928ad08b971b142e585d1142912063268480900f0cb4195897a900b144428489648e230b4419046c58b3a1b121b7cb27183a298c57b823106290af618a8b26838f1af41b78371038e0af2091c11d02460dc2272c4e50e22140c52947db8fb616ec5dd480386520c8c4bc85cd144d1ece3d985cd0b762ca2400c8010b7616cc4488a0c9003200461285f7171520062f985fd17111fbe34b8c288fc71a5c61947db93aa16cc4eb47d98fa216cc4ea84ad13bd1f464eb84ad13c11f3e1ef874c8f93185c13947bb8b7629923a1c7bb0bda16cc3a189f08bdb17b44fa47bb8b9a16ec60284b717751ee6001859106ee15e407947b58b7630b23d9ca150b6626aa3d4c7a90b9a16ec5dd850918090b2606c82c88f531e942d989f10a1227523d2c9f50a12275a3a9c32512f5179e5ce85cd0bce1d4a3cfc8ff0b7625ba1e0c01707811cee34b8415145a1cea3c8c0f712a51cd61d687348f1f301c2dd89f88af72efc2dd89da880f2ecc2588ba08783000c2ca858f076e047a12cc3c10006219c203825881e715ec079478d8f761f6225dc3a109751d0e25b89d4847308e43a18327065a287a3c5c51316d51e16534832515f51bde26f86f68eef143c5d446f794061ba62dd8c1689bf16b42e38a0a862f137c37484df0dee26d20a7c131026a010436640e588d6145c0a780e505fd058e397862b02c6219c18b44bd8a12143c4e14495815e1512249c4bd0926125425f85170a7d160634f846b0cc915fe00185a90cbe16042bf80f307ca0f7c249476193b6171c5dc47598f222ea23a9c9cd0962274200cc01905c20114275463b8c76298a3a8c9b30b8e2c9a3a4c01f025d1d1642d85a88e870cac11c46c582b617442e28a0283131b140c444898a02122239ec71b0b8e16fc50a42658c0a0992398c50b0a122daa390c69718391c6e61085cd14051c66510851112b91c3e5da85cd13a51c06195891e88e711cc3c546ff82b62d9a0bbc69f02ed1bee3608ec68d5707ac3fa40158d7e0052276c51f0ac63b820dac4ed150a13b40da8ac689db2b641988a90864308c4190446584621aaa190c3f908ca04f419084ec891312c424446f78b762d32379c13d1d6d0cbe081832e8de302c476e446f8a4a0644248846f038503361188246812f033404b4537836e14da244c52b091107e607d81f885eb080417a42f78c321eca13fc32305a20cc4339886909ee09fc17b421585a20852374c5c70b5a26da36bc0210dfd15467de85508133026412b804509291b56081849488f311e445c80268da7004433246d18c16227a362c1050fa105c630b817083d318540f446a78cae1db218dc60d063518ce17086630c651a9628a85288317145c0c54695899e03b677e866301d91966047861904e50e3625686d70a220e3218fc323063d0e36256838c8523040c1484651864a0c9c48445af8b5e194460a85c916b119462de85b116a516be4de8a010b5e2822324c2ef06120a5c4784647820605f224bc525092d18f6020805e8c5b1c8460d86d3186118a603686a48c470bbc15c46218c421e943118b510ba227fa310c62116c6243c50946218c42188c2e189bc877f0efc1dd86150b3118962568be08c3f0a9c1578a708c3b19a43358bb6820319c408040d5864e03522f7c69f0cca11e623c85ee8c37073c29081828bdf11dc01345ed896e275a2f3c4ad096e27722f1c30b06d917865098983055626c22eecb250f3e2cd22ecc4370139175e34d8b048b0b18342c2823f063516e624d824e8b6b02bc22d452f8a5e248a2d5c52b1685167e23884a482ab1bcc288850f127d02860aa851901420b6a2c6c991133612dc4c6456b8c2e165441282ce8ab3195c33085a88aa7154c5c2860514c1154e3018601148515462fe84108727133c1c942f585ea0d721b2c13d063d083e33485fb041d038e19880e3126d095618f812b86ca24da06ac461027a1a6c12a812b0a9603522a7c3311e160c7a1d5c3ab0801153638d896885f308f417c452f8a5e24ba13bc0bd04ed150e28686f08a7730dc50b82af16710c7e198831e8a7325342868bb28a5f0cc448a452d979214246074523986617d46104487964a17d4597431d8cae1974331822284ff0c7c18e824f1e8a09fa0f8c6610cae197433181f10d2a24e42d4414f829e0bfa0aac0e702a904063398aa681e703cc0808026880f035c03940098a4a00220b5c03102d504560c781148143101c050442387ca108a156c4cf090d09be06c826e8537186444f427d817a15320afc4bf02bd099e303894284a3196432886a90d4e0f9c2d4869d0d3e1114209844d078e14fc15686471062099c15b885f20b209f42ee83e50536179c12844f78cd61b1227ac6070c5913ae309853883a70cac0e942fd8c020bf2212c50f084913962a4877689bf171436a446d870211b226ec33b09ca) (ReplayFast.packedGroup 6 0x17602e810584fe030202ec05d0b9604141d6874c821312f44e8850b138101762e5810507e6109c02e8769050104162e585dd0182173400c85cb0b6603f402e8a050d2e19cc16240fd8be6281436484ea80bb172c2ee80c10b9a16cc2e5805d01fa282a07ac82501ea0b3c0a040fd8a42073c07d8085020a134c36488bb0f56025202ec0c10b9a16cc02e8a0a818300640608407060a006413980c10b96042407e87350af62ab43648a930a1607c207ec2730bce0a02060c283057609cc00c85cb090e1a5c29180c10ce60d0c07e8eff072614dc2a0854c8687030429a880d096d0a0e15d86730b960a0c34a834307e6109c3b4434384e600642b58697058b1ea43a186ae857719cc13980190b96199c1fe8343058a040c41783930eea1b1431b84150fca1a241e382ba86870d0c1fec2730bce0a0433382830ad61a5c00c844f04e617b428684150fca19cc3a1868884e709cc00c85cb0d0e0ff42bfc3c712210ff600c85cb0f9e1ed450a427384e60dde00c83fd142909ce18280190f5a172c269828304e603ec0e7852101da021408281cb06ee1b2445d809486ef172c00c857f0fb615ac34b82f108861902139c0190cce0a0c2f3805d04e6113c3ed856b0d12144434b902283e3006414187e30d5e00642e58305078e07c2082c3b1020a0dda320c9c70b762e2a312c7bb130117b64fa85bb1809179e2e585dd875a1ee22b5c019141a16ec61242838032172c2b58283100115ae36488bb0e4d15364e385c7170514de4f085c717b501762e587cf00ba09fe2e685bf140501762e580190502017413f856b0a2212de5da85c713ad0176269830b03b204d402e84270ed909fe00c82810b961f8c20385970d0e199c2ee84b708821b642a38c210b8e275c13f89a2896f110c31b42818b960f1c2e584b707e6109c3b68280884f000c31d42818032172c25b85e70a9a173436488bb0e4e0a0433384270ee2100c34b89f311f226b429b897e884f0c143f384271d66263a2a6c5cb078e0c1400c81f1173a172c25b86c911761c9c14087e30d5d12de1408019060a0b142e685bf13de27f43878993096e1532162c2810032101c33984870d2e14d416286ae8a6b03042f684b70b8e2ed2060c0c117fd121e00c8c190b8e2832162c5cb078e0064203862517fe1c3c1408b9d17b63acc3f287eb0f3614d40f280eb058a05f4243463b878a0b6a312c0190b8e17d4506444f889e16cc2e688f68aff2f842dd89e082df04dc0b7457b955a12dc54c456b920e259a140c0190b961bd42b582810d9216fc38c456b850216cc2b585090a22257a2b5cbab0a1a251a2a6c673140d13ae2f9889a889f23ec2dd896a82130c140848998880f0c1455a85c713310ff62e38c2085770aec2e389f5096227821e0c39907190d0e00c8918858b2ffc1fe896685772ffc2588bda85030a044a4850d175d0a06284851112c109ce3ec85bb0c4a2eea128c6710ce62a820f8c6710ce62a8a084c5bb157103062e389f48033172c00c83c10181022e08182e08033022c2e5800300321494084873f075e0e843e340198182172c22784450116184c18281f1057619041e3825104e6006404982c50afe23bc32a88c684e7198c32b81ef0ab107c622784450c2609b40f8801904e5022e2e580c105021bdc1a180c10b96000c3b482d509d60f1404582da87e3101c25b878687831bdc140c00305010d0e06085cb00060a042e5844d018209641a14273812609ca1a1c54d0ea20cac367425986160962140c56b0716075607882e081e71b2c0ea40cb8e0e1d62060c5cb089a172c07982810782208439c87bf1012032c182834301821e142dd8985064a269a1e0c60f000621ac1d683c10cbe1e4408f438b8cc20b5416b82cf07e10dbe398877716f503ce2e5844d01e507563c5894481e70dbc2e5828101e6129c0ea40f38006183c435884501e60e2a237cbb9096e300a1b7c1d501960d0a0eac0cb0b961e7c3c7850d088a1e7c1b7832d03a90dbe39c83050cde030439d87cd0fdd0d0e3c784b70af50a1623086f285031bdc065c5cb089a172c1b782810686129c222810908de0a1401f80cb025d0a1624b828508dd0d0e1b782810a4a172c43083050ec204243bf81010c961a243f2875d0dfa20242e58767068618ec40b8751104e20bc35784330e3d1dce1d783a105b51d861b782810ee6172a140c59d0b961134140458d96461424589428185020d0c2848760850320ac140434985ba0b8c08282da85030a042ce858c8503192c1a4859d10121bf441682810ce61abc3b3c63b064a209a325c7e106dd1636407834286931d9c2e586c906921634414832510251636194832310450d263b385cb0d9220b4140875106920d0a140c6670f1a204440c8281064a192c2c643498ec212dc1a447678c220dbc35e87671d8d201e403894d0a1e2502403c5110a262dba367c6cf0a991b2e288850f12750dbe2ce86ca815304f405443498ce620243578eb30fca0dbc1a485f514dd1b2e2a685cb089a207c40386cb0b96199c416883102060e4c37e87510a860d0a418c8070d9d20be081886e900f0cb419588070b8e28c2416c305040e171c3a8882706622672415c44d0b9520a64cf85c715991b3e182875106861d840db84b7104e1b3c3904827934e171c57b458d8d960c14343878d102217e455b86af0b8e)))) (q (q (q (ReplayFast.packedGroup 6 0xd4c5d8434d95c22b9c0f28af286872e642898974864319a43454105820a2be218bcaf912da2fc41b28aba820b25b45f18bf1171a0c8453340e5820a0ce4072427f84462a6c5d28b9f177a2edc57083170f2a0b442a3827e862f2a6c5e18a4b08662b82121c58b048615b4613430d8d36150a176c24d146a24b45438b0f162e2b4c1a18b1d0e222cc2171cb1d16220b7e06a8b2085b70cac1918920859f18142ff8b96851b0e142d0421b84360a32165cb19095a2c4a164c8050a710b0e273871d08c22e6a160c31f1d5e08ac09b83a8857f0064611428d970e1814531424d849a28d4126828c85770c8c20a84410ede151c37742978a5e02cc056838d0e190a1e14b82868573006453a8019186a2c1459c843315890a661db82ba852f0c941948ad2850f28a41918a34848b1a7c1bf41d7848a0a1c60f40258b0600940eb428f95ea2c8c1988ab0851b0cac48442878bf618045cb426f85da2e94283894a82a730445f38b9906c62f2a00ac60b02a60054177424d865a0ca449642458bfa17ec5c2420f85b6009410742418c0e13d41774233816e02bc16542238d321a6c576420f8cc2075c16d41e997ce30445e584a903d107be8258bee83d330d45cc8bcb084a308a0ebc40902a506fe34d8af6835706ac2ff85fd0bf628f20d5c1ab14be18145c141ab8c02180c520405f98222ff42958be680af242c5398a63041e28aa005c30b00be015c0ec80570616002c261813480af0c2c0df800b061a22a402b41718ca208cc490405786160b8c005830b03ae015c0b886bd06ea047435e83750c22227c16e8ed3118505c602b82c1035600040eb861106160b7433081710b260a020d5c30b00160f2433f82dd0cc619840d5826f0fe5015e1d9830b0d8e015a0ebc1d708a505c60b887d683af075c161845483af1af4185837503ae11520e3c2e10cc21fea0d5c28d03dd058e196807d0fb9048e34e857d08ea11cc01340d183560c5a043c48f0d62164a005c7e10c8e002a039c62b04ce1aac397400b80e6002c3b682830c8a195c0b1828080e7002c14186450c41005614b824080170c2c02f830b002a22a416e865705aa17a400581d706160b7445489e90cc21d8c32b85e90cba198c14081c7053201cc2ac400b8d7a0dd409a902509b2111c321855b0d3e104c00540778c7a0b8a00ac0d10029015e111836c802b005402b812311521db40be866101fe000431687d70b21015e03b8015062218b43b682d50cae1974331830b06f6185c02b81e9010e04d203bc8a90eda05f407f824500ee00043eb40778eda19843fd8076848b0c2c122817d023a22a409184d90d7e079a122c76d0cc20dac03bc76d0cae0c2c00a80770c59048e00a812280af0ae402384370bb2284402b80b1050d088e2da8f1508b50346185805e802b00641a7801480bf019417180410232017c05880af01a20d342f141e985c603fc16787c904da024c0588222839b2d1c2d58b4a8383030c0e0417180920b8a00ac24d059205c45b382c9002a09145e5401586161afc00a82c905be0a3c6a281cd03d215d40aa8bcb12ea2f9c17180eb01fe0afc1b8424589562f9a0b8c24d05922d9c12682df05920914147857512ea129c164830b002a1afc34b82e301d603fc09081bf03d205545e5866b057e0dc45b88171149d0afe508830b06f6185c15f874b127209c21b8c45f0be61a5c119843e848b0c2c00a81d90a9207dc3188d491c7609140f485cf05c603fc0908a111b1a37f46e080c3031e176c13b42ed8a22140c4ac42df859230da15fc30b06f6185c16782bf07720eec1c185d90e96188a164c30b0d7e1354210424d849a2d9c61b85cf142d0a3e2e08c2285070c2c3538076849b1ae4185824d07660dd2126c1d708b507360fb828282e30e5417641238d720c2c77280770cae0b7c08e812306ea0a3c6198b61039a05c416441cd861607342e7824c83cf0dd40f3837086870d0c586850712490eb625984ee825f110c09742cf86ee11f41bd82dd01fe0b3a037c0fb06ed01ae037806b04e10e9e7878d7c8747111437f43778c320b841bb86611ee90dde23e82e1082e19841da43438a261414493431d949a12b45284085839e07e201fc1cf01f600fc04240f9820603e20e5cbb9095a2f7a097c103039503b626680ec807f00fc0974319866240a218bc7fd0e7e0edc3e342f18a1e28ea139c47d06f60b741d183b105b503e6139847d01f20b843fe83b705b50b3e1d282da839714840e784cd092e072c3a442c585b60b7215dc3a705b50a1e18e826c850718c4752414188fa185c2c786610eae1f4a07cc0f902820dac330831884ab0c8c12a4281862e16ba03fc0bd00fd087e10f87408363199c30e402f805e06c20ccc1990a6509fe334828684e711f40d5414188fa050210fc4630f9507c630981e0820b0cf407240fd9772142460140f58d061ca45d6401981fa03d400c830b02e1017610f8e86803303d402e8019020a07c419687e1089d04162e580fd07e6109c3b680f581fa017400c85cb020a185c00188bb0f66165419583b101ea113a0f8c6250b6617344be410580ba006440585cd10061d4c4cf40fd84fe0dda060c0c1123a0cac56640c186460c9c494405d860a03042d985cd00ba2654182805d102a172c0f880c10b66173408280fd0d920f1c4c6898b05e2263a0f8c5e70209) (ReplayFast.packedGroup 6 0x23201ec075007a0214054403d815201d409780a900ea073c00c803d0b4a083c3b440a981520064305869d00ea1a1c37d40c18a36053408240a98fc201d62c3873d0d0e002400c858709be15f422280a880c3102c28c835908e20d440a381a90c1618fc17c81fc803b1db440d817c8013015c0728b87060a039402b8061003a04040048667164e25a40a98c0280c3040402b80e50181007600c830500ae1bdc39e857d089a01ca004c3050bfa0024095801d01ca015c4b48af7156e2f7c60181b70962046a00ec0e500321a742f8805715ee280c55b8c210b76078460b81cb062a1cba004c0190256055418280e500ae0184004801d0a3a1c5a030c05701ca03cc004801d8202015c072860d0182081c0df801d053e0a54136807503d6018450140098d0e000c004415582aa0cbc343805702b61bda0aac30502aa1814350812b01ca040402b8171040e0d144b481810ee21f9c55b846f1d6506061ae835b036e0a7c4f78295044a08a403a8d7682e3039402b8a6282ab0c14343805702aa056e2be83c701510556488844d0501054e103830d15ed04ae080805701ca2c9a08fc57d05b103962e385bf0b8a006402b8a150dee26fc1e3849d105e0392082c10508f1028603680a0805f0f6c01741018202015c37b80190e7a042e3158866820322a4080410580da01c4180410180021a1c0be80fb0011022e3cd808a81ab0bcc13b4097836e2c1a045c4810829021e289870280231aec35940098012015c04386f70ba20042043ca030dee1714008c3c702b5002604b85d702e2004416b82d50cc2198c4ba8b9914ea0d0c03e800918460354334808717960e64080817d011603ac4d080ff02a607a46d287e909fa09041b08c3682030d143868da304ae3942043cc230cd22e6453a860512ea175c0b8864702061c3459c88550a863042004c097173229d4302834317ce05c400882d50cc200245e5866b010e175c0be808b01d6067c608408792ea2e6453a807d0c0a285c1a18ac50bae0d143868b3907da30dc307859d0b2608446178257040236aa004c0110cc2198c1678299010e002436a408b8616002c22686bf0115025e02b80970436040440380e50b8e072c57b84ef12d103964ed8a0311fe272c1e089e4815301cc310409780ae0044331810310aa025c37f810104361c542e888ff13ca0eb44d340978cc60b8a045c1d903cd015e32280188023075400882e10116015c3b6809713420d143868975173229d406a807d1b45025e38683450bae05540b8859d0c8a07ec16d828d1a5e11042a382b880af022c17080eb00221db407f80190bd6191400c82390202201c10d80570c561cbc13381eb0fea11341f880e480af201c413869b043608e4080866700ae105404b876f0151039634486af0fca1e6c07240578cce1a243f2879b00ae1054072c69b0c9a120c57140578d46015c196832512450356611879714e902a6165831d039616fc3a387d0812f081c05680b3052e13dc1cc869b15bd0046342809705c2004405480d50eda202411c82bf003205540c08a1681ab0b84342809701fe04ac23b83d281531db4342809705c20d1432280190e1a02a440e80ff023d004634f810b0b02004407240a983f618c416d81f71d15025e3b6808b020a025c17080eb0d0a244406a80ff015104ae34e86d2820b025c17080eb0d0a040c0f2876d01ab14fc1a280190e6e1c3402f8d5101a9025e3b6809705c21ffc342808b122203fc0548019057e041413f40a98d3a004419c40978eda0b8434282390206079400c821505da09bc39b812b0486183c40e82df0cd61ec410880a9089a025a0f2c69d03c90416189812b04aa041219cc66508f61b5c19c824085b70b6c2f041e58c1215dc0f241818dfa06c420284e1030216c4533411f823e17ba1b1c32b0a850b6e30f8b350c3e0b6a078c0f101fe009a18bc50b0a1228e2174c3230a9d0b6e1548a34850b0fcc31d425584aa16c455d42558ade19ac16d81c304aa0ba416882850baa2cac3af831685d316c457c428585a219ac2b883c30baa1d543d38937163a0a14496425595ba24fc5c68b0f04aa2dda10ac019109e05543a781c304860c4c335821505d216dc61b42e983862e341748c2a842b00645078a09133608544d2434d93120842193c6e5176d0c56115831485d32cac2a883168487090c58842e38ee6231a16dc2db154a19d455d42db8cee19e45f142cf943a0a64200410580322afc598810512e1090e16d894a830307d412185b1030104ae0b8898313d623f428389eb141e23f44f1899b134a1c444e4410585c62bfa054c22312b224fc4a7892112da244c4b8879507f219d4167409785be0a9c16d809701520b44171843302560412054ca8f152a2a945548abf072a12ac05442e397ee0954613409795f22a045768add15fe08041fc807d1cba025c6d642df9306286c5338a291212095452b42db974a2a6c5de89d915c2095609e8254859f15c4232428d859e290c2fe8a7083870b6c496832715a50236170860b0a4e198c32b866105ae083c324808d0816070a13fc27f1621035606a82db051a2b4a06ac22305d2100c22080d508790a3617482e312590796146859281ab1e742988547069a07941b180d505be0d920f2c94b129e07944b140d586c60d9406a813d063e2aba1b2cbcf03ca2faa1b1cb9f174a)) (q (ReplayFast.packedGroup 6 0x1400f8d07012213b4033403789a6001200fc0371cc2007c6d4817b1c5a05e4705818d000a05642a480451afa030c02a81bc808b007c6d481791c1601140ac8005001a341c0908e6507ce37b402480950bbe115a024c0e10a92341c21584351cc6155473384e3093610ec0cc4037803e36a4022800d0862020a00fc05b1c5a007c6be80371cc201240028521001a341c0408e6509160fa42b1855b085e06cc1638456810305640068081010501fe72b807f1cb5020e1ef83bd0d02115a040c02b017a341c20c842f010215543768e6708ce196a02dc0371cc2056400281751c1637b40ca855d0aca399c73285b90e123d7c47a84db09c63b3c731401f806e3984006812107d6046400f4037806e02f405f80bb1af900de00280371cca37b409081590a9235f42b28e2d0606015606c8724806f37b4253803702b200142a480550932126c733805b02ea38b418187231f4e020420c841b066e398a02dce0b01c20654002803702b2152402d80810dce1bb40518467028a0c0c26d81171c59016e20d8e6304d6157409a4055806e056402a86ed0102106420d8e631dee136c02d8e0b032a0da202dc6e11dee0564002800d066e05d47338e2d0d4a05ac062845680ab056400285491dd6119c12783031c1605d4716403184fa02f41174005800a00c4732400587ca0012018cded000a129c01884990936399c1f387bd026900c600283e7094e37b402a8e61000a0f546be803100b21b74789824f1c1600a409a40599afa02d402c405587be0012007c1191af9001606b80d501ae04846be80c91cc2039400783db0009003e0648e61001a106403380831b51001606b80e5001637b400784c91686001459d8097126100160648e610932031c08180d7093203fc0908d7d0192398401880c300aa1b7c22586dd0ad20394253801301d60e6c22f84830f321e841588e6301e6382c0508005039a10ec2d140058932129c6838e67094207fc02d866d000a1d12079c5691e260dcc0a18679094103960d7800f01ae003468381211afa030c07980e502fe116c0c281b881cb032473080d7024235f4018815901c903ce0648e6101ae04846be803102b205e4072cda90106020437580d99f96428a041c00d0832106c3f887ed120a398a007c0d7094e0324730810309b2047424c81211c5a35f46f680c30062020c02a800f0dba3c4c08a824f05ca03ac07d800b00ea2c245a481d31265020e06b81211afa0324041400f8062030c24c800d00aa1b7436f8f130896179400780d90739035e08180d70972399206bc0e501e6035a072ce6701ca03ce15986b501e503d631e8d7c81e7003422d40e59cca032473080f31c5a039415a83d081e704646be8ded07b2126c5a140e58192398400682b11cc60de421d83411afa00c41ec80c300aa073436e84db0ad20ffc06cc41908a9035e3de814e81ab047471640c9800601241c082c4803f007c09a40c786f20ac473140c587ce35f205dc1191c5902be0b481d110b9003606c80d31cb635f400680c51c8500360698d7d01ae38b40678da901b2396c00683d507ba39940638dd50106122c76c838100920efa041c3db1cc1003600680d301ae04d2006c00d1cc6020c072400d81b2396c0678da901ae38b40698d7d01920f946f686df08921b74789802b056212643db810f001a0444721408381ae38b406480bb01b2396c0678da901a635f40638dd507ca1b8c23386df1f4e1b7402580af04d2020c0dd815902ba076c705408381b2396c13d8dd5094e034c6be80d71c5a033c6d48d031a0a0d5c15182a1054a035411a808316ca107420f85431cc2089c228848b167d031e36f8fa7018e390a072ce670aae128c24a40c9831e37b2009c0e502b6032407a823101e6041c12382a7002604243d240138026006408f41098f7e1844064815b020e03d41188247054e0b24462811a81eb03cc00980190f7e0b2407a8109024a184446240f382b6041c31c80c90492004c17280f300320d1407282ab0662091c118812503f603f61878e8281cb03cc2c640138f7e182c064824901ca121420580fd0aee004c0f9801481cb12143df840b02fa099c0b885b101c905f60ad852d020e1efc07980c90d461634155817786621b6c16041558d6a02aa083c10702a905c66038509177d056e57a850915c504265e085091811032606480f38fc20b22064c0f301920b2408487f900de056c5db85091801056e08482c90ff21864037829d0d3e1bec08f85c907450426164815b021205041b7410982b6171c084415b860a0b24037803d01f903ce07980c8820f193c16440f381e61efc08382c882ab2a742848ab081e71ad407982c909fe28bc32e81e281e70b24272817701e5054e697820c829b13cc207412f86f2106c0a1877b0101001e00d86cd000e0fbc15b4007800e0416005834481ef132409740c18cf617a201ac1df006a085c102408d86521c4a013c46b020a023401380c107c203dc249414783de2f7a097c67d0d2104ae30b870a824b2f0c2848c0a823f27dc28489d88237046c4e8850313cd046e2808782820f0bdc32c828b0599041608383af12a5018603086d081e70c5c1788a4881cb1fdc4fc40c994b6142452640a98d3a047a046c4bb019100f603a808d007a149c00c869d046e1962039c2810afa01ca046c0750032149c34e812501f6) (ReplayFast.packedGroup 6 0x1a54021405593da01542e88bfc80ab015433d85e917f6173c4f6405593da16f45f9404b861e237201ecbfd007a2de402585c50b5a2f445a383c717e50016187800480a700345f9403989b60114029805f020600e2029c13d09b601143238103065e1c341a280390a7e388a028c6b709aa1a4a026ca370d19012e3388367095a04e201ec3050079011e18280750032137c2df8047009318ac39781eb0ab21da2023c5c71429011623488c702ae0e8423482ad0d62123403587c680870cbc03a4041937e2d94154876a807704f41744039899618ca01bc605010d00ce335808a8063132474b40078d3a1a7c0038334805f01cc310402d868a03f2006c34d001900ae2b7832080531a5400440238c1e167422683cd1db2006a00fc3050e19006e2bc8592802f015c5b3400f967230440db8974801b08040014005869a000e001800507be3982002c00d1cca00146ea80371afa003c731837908fe00bc721400d87ca000e01b8d7d000639841ed80171cce00340028dd5006e35f4016805b1dd61b8c02c4017801a00dc00284a3026500360148e2d002e003473381a50441005e0018e61006e0f6c6be400d800a375401b8d7d005a01640078e63087600341e58023000639841bc80291c5a1b742b483ff0286136c70581a102a2073c0e6400d8796006c0018e61001e398c0068d070832106c0188da88007010401b8d7d005238b40078e63000a37540068d0711de3b646f680391b5202f400183dd1cca005c2118e67083210ec0ce805b008a1c247058f5f003d000e0028dd501ba000c01b8d7d005238b4007800d04fa1b74789810f0226093c0cd819d05ca382c72f8e67014e04ec01580330f6e026c4dc40398862011c0184037805238b40938f111bda00dc0028dd51cca398423f800f1cc60de401d83e7005238b400683d71e1e36a420d839b0efa1e0478982eb10e213c47338e0b00560cfc308807b087100de0028dd51cca398423f800f1cc60de401d83e7005238b40068159039e37b422a80dd083203bc382849f07ae0e6a019c00d00da029c00780a504a500ae2ae8454805300a41f2802a806300c422a84570292024a018c43507c606b2015c037008639840078e63005610ec0c98069006636a401c80311afa012c06c8f94806300cc018403981860e9a019c037008639840078e63005610ec0c98069000a375405f841b007200ca01bc00d006e12640248d7d07ce246a024c051000a0fd201bcded000a375442e80491afa00dc7ee8da880933bac371809f0086428c7304043835e0014788812c80831264477402b800a00ac130403393764182018cf0f1b5100ae7338005001a005e251855707ca115422d83cb03fe14fc28c846d02aa1362007c01707ca003c4d48e66801f00c47168193006636a40028dd5017e005c00683e5001e126402d8ded0e1202bc7d385490056115201cc04d1bd900ce2158017001a0f9426382b08063005c0188da90856108a018c017024e00c40198e61002e35f405e84a31cce016c77586e3214500c601883d5056100c600280170066375401c8e0b02c2049c6be8e61007600c420c80408073005c1738e67001f005c158800f00a500ce00b80551b52010c0314017802e01e46d44017802e38b4014c0291cc9005e00b80391cce35f473280331c1615741fd4033871202f40028dd502c2059401980491cc1005e73280051baa0e2403f8e6108fe0f9c7668067093237b400b8e0b09e21be41274017868e0e2477681c5056201c4010801701d2039c2528123047501fe006826280cf00146ea8e65001a019c2148e6108fe0e2477682b100fe167a01ccd7d017a00e203fc4db000a37542798ded1c16065426e406787123bdc033845680f339940028dd5001a10ac0b98ef7032201e41ef83e71cc2100423f8e43016a16244e9407988563bdc1c4827900cf11541fb8010801f00341f282b100b61c247d3800f1c5a00ac263400f884610ac6d480bd001d014e1f283e7007339940028dd51afa00b405a80530dba3c4c4388dec806701c40028dd5006609f401884191dee053426d80391c15018e1f082b080b700146ea8499139e37b202ac00d085a027403883830691010e1f48383093200146ea80491352399c6f6819d0fbe1c247758fa70dc609f46be8043024e38b4260857309f501261ea81c505620014006842905a611542ce84590365011603180051baa003406e819d04121f7c13a87090c523e9c27d8e2c807300146ea816101be1b7436f80a31f4e00e40a24041800a375470581611afa02f40068e6102ca07747324039800a37540b0800d032e397c116803900fd00de0028dd501ba05a4019825d10b900ae0028dd5083210ac27d8da8805306bc00284a70261007e271833a801f049c6be40059bda0324730802b1cca003400283d507b203d2002c037000a003c2ae8e66801f00a4705802b1cca16e477586e3001e007c002800d1a0e09f46d4856701223aec0334029805200de015800d026a01041be402b80560324730402b809200140908d7d008a36a401580bd0a9215942af85571c5a399c0c980371cc610ec1bc841b00b6382c02a81c100f203643c44079869e398c00f8d0707fe136c03c81a71cbe0d5472d82370465015605e805480b705740974037800a00dc26182b0809300340028d0707ca0f8c2ad4045801a))) (q (q (ReplayFast.packedGroup 6 0x147c01186bb0362006c03d805f054e011c04b8011039200ec044825e8067006c019808700f2026c0098011008e01ec3358415011a1dbc82080e3001d00ce0098079004a026c008801b008e01ec33582a70066099c39780c904561a6412f859d00bd00ce03d8079004a026c05180330b620292019c0470036004c30880110756010425c876f00660e3c10540418d020eac03d80ab208100ee2818013017e13a2012c02500f6006c01f806d008e19ac03c82a70022025c033835f00ae008c02f8264804b01ec036801b008e143c34080a500f2025c07180408023004400a806c8033020c02c40158c0217dc0528645004d0046012801904b2005405285f5004e007c0084019802a0294301801a802b0094011806f003217c4222800b060a020c02c8071002a01e401f800f009200ec0334071810617c402c80d1004d00562bb801480df01bc34080dc803317c400c80270bf2020c02c801a804b022c03a4019811601d41d58019004a01c200cca1d0be20062045c5fd00da17c404585fb014a17cc01380ef0033038400c401581820052077c63901b900661bb801901e103862bb812b047e0382074ccf104c9039e19e804280130124185800881a317e400d402b804e021c0154045808a012c06880e580d20292070c271085a0c22068c1030096020c06840458bba0f1c025804501be038422684bf1e02012c05280a30ada00f4022809108d2191c072838f118d03962c587c50ac201ec00d8079001e4102070c1030096057c2bf407f818e0384300807f01490386293806c818f13fc063852500ce01e40708699008e01ec00d866b011a038e327808e81c313fc06386990a4a05040d886b10c9e020615d804880ff18140a0801a805f01fc04082af005d037e02f801a81bb006c2ff807480d704f405a406981b201ea010c017018a124200ac0c900d20054021806b00420a4a002c3d9000903662e4800481af12bc00240d5896a0012065c5cf0009010e17f80428193102c02140c78a36010a062c5170085030e28a8042818311c402140bf8d3e010a05ec32301c502ee19183188173143419586c2816b1a6c26840af860a023a006c0b5015e00fc283800c816b00fc2888046815f015c286803e8157002c00740a780ae01e41b1803e801b0a44021400980120032052c0091845007e004801e80230024008405f8012017a01cc0090071003e004800e8147002461740a18012070a04fc0090499027600481d68137002414340978012175a04ac00905b5024e004853a812300242a9408f80121c32045c00911c1022600487d4810f00243a74083801223ca040c009161d01fe0048b9680f7002450b407980122ce203ac009186d01b60048b9880cf0024582406180122f9a02bc009182101260048ac4808f00245e5403f801225d2017c009139100b600489d8805300245e34027801230d200dc00914e9006630a83a50035005e23580428013015c03a80470dd200b40048057004e00b4182802f002e134c01f401780ae0c1401783c7005a015c182802f0052015c023802d060a1a1c00b801304a200640048049005a04040138057008e06ac0df87930d5d00b602b8047060a00bc00c8687007a00b4036801704061f943ad806104ce1cf2030c01307de102c0218147058500b602b8305078e00ba013c057008e0064013810b0e35009e01680270032015c24e873c805b0c1402b8019005e1a74343806111d6110c3b2402780ae0064013862b0e79009e02b8047060a006409f860d005e15f42c2831b05de08ac20680790cfe019c2268721005a009c06582bd15ed019e182805700f219540238067003215f430682ef081a0c6c11e8585027e1a1c28d82450d8204340a580b90112062203cc0190afa0c1418d81eb0b5101d60238057140501ce0c5804280e30f3c158826680db110c2e5406b85f6010a030c07500cd0036172800d185d013e1998042803f01840478527167203ec3278187158a04dc1748b0480232ce450b89750656007c14d840b160a004400786c1009e099c5f38c2f0c4e0c14562870d05a20bd2008cb0516720cac30c80110a7605dc035401f967225d450b86690086088c283806d0a3e14a461b85fb003e0fb2036c97500862ce40078b05027a0ba4035c305158901a628c8042805f0064343802e80cf00b455b4063872e11340024061835e07e201ec103072500b61728075164e0b9403a802d0b76280a016c2e500ea0064016896900121cf42be82e504ce1cbc31584470816300c01e81b709122f7c0f587ae805b0b9403a8c16802f032c1934005800a005c01686b7061e1354347867b16b500b6182800b1616018c00b867b0bd201840168b550cd226fc5488b65055e17ec4d78ad8805b018c016859880c301840094063800a2d6a020c6690c060232002c597060a26fc5488201060a001400b402d937e00b430b80170d521ac45178b650b862d52016c02d137e01045aa80170b6203045ad40618096005a016c00b0059010600586b10d52005c399802d83f60104182800b002e06d40164017802e1bfa027c04f00c1017e50b81f51845016e638812918f9016641281c70b1e15e4078404d861e013202ac25b0589013635a804c80a702ac3568598808700f45fe830713da2aac01e8bfd00aa2d1c187872b00a500f602b8bef0d0e01545a3803d174e) (ReplayFast.packedGroup 5 0x410f8007800e015c008803f0012028400680a5002601b43008001008a01840728669012e019c20887a306a6031400b800f099e123a007c0010012019c008803f000e015c0228061001a029433480a1002601b4300809708221e8c1a9843d09f2003c072801502da03ac2678020802b007c009806d014a1804008803f000e015c0068009014219a404b80670002011403084110f460d4c062801701ca0e841d7800f070e023c041813701ce02a401d401180021a540724007800e03b4000400780ce004c036803f000e00740128001002200cc0f88653007100460048001014a19a404b8015004e029a003c013003a00940048097014a19a400a800100220c141a2800703e2029a012c013003e0024050809d001a00040128027865e023a012c009012e029433480931d91007e0048078803b004c00e801b00120294334809503f600fc03680df01d1007600e80130122002404f800d014a000403c806d007e006c06f807d004e00ac00f80a30ada0bf4190858b0a7a0fbc34c87c306aa031400b8024804f00fc00d806d00fa037c0048079014a19a41c78063001e009c13282a700f5009e0008699018a005c04c805b091d007600980910012027c00680a50cd2000400e807900da00fc00d807d01be009c1c7806300ae003c1b1824b0d321dbc03985a701d602e2013c0a50056007c01d402589f205bc021401f80fa099c39783ef0456036c01b401d8026002404f807900da00fc03a801b05560d6c3b785d301be058a009c0a5000200f40344011815e0026323800180f6004c2db80a30022170c0528009000222a4008400180160004142876c803302dc2a2400980f600444548013001222ec2e180a480130024008401380ea004c03d801100160964454800105ba0e2c0528019078a007200cc5b10145004e1858011803201d40238013007e01e41958011012e1c043b78305011e40a403d40138c9e019c03c8049003e00940098323011e006407d861b026e0c7c3ae876f06b600bc2878029017600b2012c345011e006403f8011004e03ec0088025028206c2012c3230d3602d43968386803f0d1404780190022009400f8027812a07ec0a940258026021400c8095008e006c03d8503017a033412380a3004e08ac2be804e8033019c1828041004a00640d88011011e016400680a1009201ac01f4059804a00640d8805900f2004c00880c7011e025c191838708223ef40d780fb030604dc18f804880b30d142ef8085089a001a020c041008d00663098018808319ac01280330026025c3098011060a020403c403b814616c403d4033817e1aec0618288804b01e4012809b0066)) (q (ReplayFast.packedGroup 4 0x41400480071b0e0f4476c8e93000a00c2008c59700220f440088105001e165c1098003001200540008597073e18d2008c001098a00042cb800f002218bc31a800f0b2e084c0018009001a005c0098011001e165c10980030b3637f4753849b1d49004e00085970026135c000800f0c5e18d2009c013001e165c10980030012003400bcf05002b166c74d4013801e165c1098003001a00445ec80130b363a942a58ea680270004188800f0012005474d80131c75005600785970426166c001401383460d2a008c4d70001003e00880b1001a003c22d804d0001003e0008009001e00343e086f11c6e135c74b80130012003400c8e990a962f6424d8df8802703dc0004011868a003e141800080130004141830500020024029800100120134007839103f601541c0837a801f0004006828f009602cc3bc8009001e004406a834d0002087426483d08023000402682730e5607ec1a687b6801f000402580b3001201343bc800d051e001c13984c5001e135c0fd80ad069a12a402e8002801f014c00040098ef2081c06c800100121cac10c400d80a20002003c00701a601da004c2070b621de2003c30f0003000400380f9000e002400080450bba00340078023003601e4030807b007e015c15380d702cd003e00080070bba01d4065807a801b) (ReplayFast.packedGroup 1 0x20c3c03280010006135c22e4003801e07b400281050022003c000800302aa002c00682cd08b6033c0048db91d0600d472640058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29329 : (runProg 6 (evenMask 217) (s29329,get4 s29329 0) p29329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h75 h76 h82 h84 h90 h93 h94 h99 h103 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u40 := (R u104 Z2030 104)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s29329 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4052 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,(R Z5181 u84 84),Z926,Z926⟩,⟨Z1894,Z5841,Z1894,Z1894⟩,⟨(R u62 Z2789 62),(R Z7266 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,Z4428,Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z5429 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,Z6068,Z2157,Z2157⟩,⟨(R u121 Z3059 121),Z7675,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4923 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1393 u75 75),(R (R (R Z5583 u63 63) u93 93) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u62 Z2351 62),Z6408,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3415⟩,⟨⟨(R Z699 u94 94),(R Z5070 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5739,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2548 121),Z6823,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4120 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z980 52),(R Z5227 u93 93),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1945 u40 40),(R (R Z5861 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2829,Z7364,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z306 7),Z4504,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,Z5475,Z1184,Z1184⟩,⟨(R Z2210 u35 35),(R Z6176 u75 75),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u62 Z3192 62),(R Z7756 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4977 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1472,Z5636,Z1472,Z1472⟩,⟨(R u126 Z2390 126),Z6469,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3469⟩,⟨⟨(R u71 Z733 71),(R (R Z5107 u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,(R (R Z5760 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2631,Z6940,Z2631,Z2631⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4204,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u93 93),Z5265,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1998 u35 35) u40 40),Z5918,(R (R Z1998 u35 35) u40 40),(R (R Z1998 u35 35) u40 40)⟩,⟨(R u104 Z2914 104),(R Z7490 u82 82),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z337 7),Z4596,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R (R Z5505 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u76 Z2272 76),(R Z6256 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R Z3315 u127 127)⟩,⟨⟨Z618,(R (R Z5011 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1579 u63 63),(R (R Z5671 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2449 u103 103),(R Z6547 u28 28),(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3525⟩,⟨⟨(R Z783 u12 12),(R Z5138 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1763,Z5783,Z1763,Z1763⟩,⟨(R u52 Z2678 52),(R Z7000 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3780⟩⟩,⟨⟨⟨Z194,Z4336,Z194,Z194⟩,⟨Z1100,Z5301,Z1100,Z1100⟩,⟨(R u57 Z2089 57),Z6007,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z7589 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5549 u93 93),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2308,Z6325,Z2308,Z2308⟩,Z3353⟩,⟨⟨Z657,Z5039,Z657,Z657⟩,⟨Z1637,(R (R Z5704 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u104 Z2495 104),Z6672,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3595⟩,⟨⟨(R u1 Z817 1),(R Z5162 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1846 99),Z5808,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2740,Z7139,Z2740,Z2740⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4069,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z942,(R Z5185 u84 84),Z942,Z942⟩,⟨Z1903,Z5847,Z1903,Z1903⟩,⟨(R u126 Z2803 126),(R Z7316 u82 82),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z287,Z4448,Z287,Z287⟩,⟨(R u7 Z1149 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,(R Z6104 u75 75),Z2175,Z2175⟩,⟨(R (R Z3094 u28 28) u64 64),Z7699,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4935,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u76 Z1430 76),Z5596,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2360 62),Z6416,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3424⟩,⟨⟨(R Z704 u94 94),(R Z5089 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5743,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u52 Z2576 52),(R Z6842 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R Z4140 u84 84),Z35,Z35⟩,⟨(R u52 Z989 52),(R Z5233 u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u104 Z1951 104),(R (R Z5865 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2850 u63 63),Z7387,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4532,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1195,Z5486,Z1195,Z1195⟩,⟨Z2243,(R Z6192 u75 75),Z2243,Z2243⟩,⟨(R u126 Z3197 126),Z7770,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4985,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u62 Z1515 62),Z5644,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,Z3489⟩,⟨⟨(R u71 Z746 71),(R Z5119 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,Z5768,Z1749,Z1749⟩,⟨(R Z2661 u116 116),(R Z6961 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨(R u104 Z2071 104),Z5956,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2940 57),(R Z7506 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4624,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1231 u84 84),(R Z5510 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2278 76),Z6271,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3320⟩,⟨⟨Z625,Z5018,Z625,Z625⟩,⟨(R (R Z1603 u93 93) u127 127),Z5691,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2454,(R Z6568 u28 28),Z2454,Z2454⟩,Z3545⟩,⟨⟨(R u76 Z791 76),(R Z5146 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 Z1805 99),(R (R Z5787 u63 63) u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u52 Z2682 52),Z7024,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4352,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R (R Z5306 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z6028,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4712,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1353,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1353,Z1353⟩,⟨Z2318,Z6340,Z2318,Z2318⟩,Z3373⟩,⟨⟨Z663,(R (R Z5046 u63 63) u127 127),Z663,Z663⟩,⟨Z1649,Z5710,Z1649,Z1649⟩,⟨Z2503,Z6742,Z2503,Z2503⟩,Z3610⟩,⟨⟨(R u1 Z830 1),(R Z5168 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1855 104),Z5819,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2767,(R Z7196 u75 75),Z2767,Z2767⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1920 u103 103),(R (R Z5852 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 Z2812 126),(R Z7333 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z294,(R (R Z4467 u63 63) u127 127),Z294,Z294⟩,⟨(R u71 Z1165 71),(R (R Z5453 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u122 122),Z6120,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7722,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z516 u12 12),Z4962,(R Z516 u12 12),(R Z516 u12 12)⟩,⟨(R u76 Z1439 76),Z5615,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2367 62),Z6428,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3441⟩,⟨⟨(R u7 Z713 7),(R Z5095 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1717,Z5747,Z1717,Z1717⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z6857,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z5241,Z1032,Z1032⟩,⟨(R u104 Z1963 104),Z5869,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7424 u28 28),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4552 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,(R (R Z5493 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2248,(R Z6224 u75 75),Z2248,Z2248⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z4991,(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z1554,Z5648,Z1554,Z1554⟩,⟨Z2412,Z6500,Z2412,Z2412⟩,Z3501⟩,⟨⟨Z762,(R Z5125 u84 84),Z762,Z762⟩,⟨Z1754,Z5772,Z1754,Z1754⟩,⟨(R u52 Z2670 52),(R Z6972 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4244,Z141,Z141⟩,⟨Z1080,(R (R Z5284 u63 63) u127 127),Z1080,Z1080⟩,⟨(R u104 Z2076 104),Z5972,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2954 121),(R Z7531 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4640,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5518 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),Z6292,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3324⟩,⟨⟨Z647,(R (R Z5028 u63 63) u127 127),Z647,Z647⟩,⟨Z1608,Z5695,Z1608,Z1608⟩,⟨(R (R Z2478 u40 40) u64 64),Z6589,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3550⟩,⟨⟨Z798,(R Z5150 u84 84),Z798,Z798⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R Z5795 u63 63) u127 127),(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R u52 Z2686 52),Z7076,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4369 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5310,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u121 Z2121 121),Z6043,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),Z7620,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4728 u63 63) u127 127),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1360,(R Z5568 u93 93),Z1360,Z1360⟩,⟨Z2334,(R Z6359 u82 82),Z2334,Z2334⟩,Z3382⟩,⟨⟨Z677,Z5052,Z677,Z677⟩,⟨(R Z1655 u94 94),Z5723,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6793 u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩,⟨⟨(R u65 Z854 65),(R Z5173 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,Z5830,Z1873,Z1873⟩,⟨Z2772,(R Z7227 u75 75),Z2772,Z2772⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z5216,Z973,Z973⟩,⟨Z1924,Z5857,Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R Z7354 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,Z4488,Z298,Z298⟩,⟨(R u71 Z1172 71),Z5470,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7738 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4968 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,(R (R Z5624 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6452,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3447⟩,⟨⟨(R u7 Z720 7),(R Z5099 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R (R Z5752 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u52 Z2617 52),Z6920,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,Z5258,Z1048,Z1048⟩,⟨Z1975,(R Z5886 u75 75),Z1975,Z1975⟩,⟨Z2878,(R Z7447 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),Z4568,(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨Z1210,Z5500,Z1210,Z1210⟩,⟨Z2256,Z6244,Z2256,Z2256⟩,(R u126 Z3303 126)⟩,⟨⟨Z605,Z5005,Z605,Z605⟩,⟨Z1565,(R (R Z5652 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2428,Z6524,Z2428,Z2428⟩,Z3519⟩,⟨⟨Z778,(R Z5134 u84 84),Z778,Z778⟩,⟨Z1759,(R (R Z5778 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u52 Z2674 52),(R Z6992 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3761⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4320,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1088,(R (R Z5291 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u104 (R Z2080 u103 103) 104),Z5988,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2958 121),Z7572,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4660,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1276 121),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2289,Z6308,Z2289,Z2289⟩,Z3339⟩,⟨⟨Z652,Z5034,Z652,Z652⟩,⟨(R Z1627 u28 28),Z5700,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2487,Z6620,Z2487,Z2487⟩,Z3579⟩,⟨⟨(R u76 Z803 76),(R Z5155 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1833,(R (R Z5801 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2731,Z7112,Z2731,Z2731⟩,Z3833⟩⟩,⟨⟨⟨Z262,(R Z4408 u93 93),Z262,Z262⟩,⟨(R u7 Z1135 7),(R Z5422 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6056,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z7637,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4917 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1372,(R Z5579 u93 93),Z1372,Z1372⟩,⟨Z2345,(R Z6380 u82 82),Z2345,Z2345⟩,Z3388⟩,⟨⟨Z683,(R (R Z5059 u84 84) u93 93),Z683,Z683⟩,⟨(R u1 Z1666 1),(R (R Z5731 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6800 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩,⟨⟨Z887,(R (R (R Z5177 u63 63) u84 84) u127 127),Z887,Z887⟩,⟨Z1879,(R (R Z5834 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R (R Z7248 u28 28) u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,(R (R (R Z5182 u63 63) u84 84) u127 127),Z938,Z938⟩,⟨Z1895,(R (R Z5842 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u62 Z2790 62),Z7301,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,Z4432,Z270,Z270⟩,⟨(R u7 Z1145 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,Z6080,Z2159,Z2159⟩,⟨(R u121 Z3060 121),(R Z7688 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4924,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 Z1421 90),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2354 62),(R Z6409 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3417⟩,⟨⟨(R Z701 u94 94),(R Z5071 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),Z5740,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),(R Z6829 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4124 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R Z5229 u93 93),Z982,Z982⟩,⟨(R Z1948 u40 40),(R (R Z5862 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2831,Z7367,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z309 7),Z4516,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1187,Z5478,Z1187,Z1187⟩,⟨(R u99 Z2220 99),(R (R Z6180 u75 75) u82 82),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u62 Z3193 62),(R Z7758 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 Z1504 62),(R (R Z5637 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),Z6471,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3470⟩,⟨⟨(R u71 Z739 71),(R (R Z5112 u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1741,Z5764,Z1741,Z1741⟩,⟨(R u99 Z2651 99),(R Z6950 u82 82),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4216,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1073 u93 93),Z5266,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 Z2067 104),Z5930,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 Z2920 104),(R (R Z7491 u28 28) u82 82),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z339 7),Z4600,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,(R (R Z5507 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u76 Z2275 76),Z6260,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3317⟩,⟨⟨Z620,Z5014,Z620,Z620⟩,⟨(R Z1600 u93 93),(R (R Z5679 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6548 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3528⟩,⟨⟨(R u76 Z785 76),(R Z5141 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1764,Z5784,Z1764,Z1764⟩,⟨(R u52 Z2679 52),Z7003,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4340,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1101,(R (R Z5302 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u57 Z2091 57),Z6008,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4692 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R Z5550 u63 63) u93 93) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2310,Z6327,Z2310,Z2310⟩,Z3355⟩,⟨⟨Z659,Z5040,Z659,Z659⟩,⟨Z1638,Z5705,Z1638,Z1638⟩,⟨(R u104 Z2497 104),Z6692,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3596⟩,⟨⟨(R u1 Z823 1),(R Z5163 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1848 99),Z5809,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2743,Z7146,Z2743,Z2743⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4072,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z943,(R (R (R Z5186 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨Z1905,Z5848,Z1905,Z1905⟩,⟨(R u126 Z2806 126),(R Z7322 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z290,Z4452,Z290,Z290⟩,⟨(R u71 Z1158 71),Z5445,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z6108,Z2177,Z2177⟩,⟨(R (R Z3118 u116 116) u122 122),Z7704,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4936 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5597 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2362 62),Z6420,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3425⟩,⟨⟨Z705,(R Z5091 u84 84),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5744,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z6844 u28 28),Z2585,Z2585⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4148 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1023,Z1023⟩,⟨(R u104 Z1954 104),Z5866,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2852,(R Z7405 u82 82),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z317 7),Z4536,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R (R Z5487 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2244,(R (R Z6196 u28 28) u75 75),Z2244,Z2244⟩,⟨(R u126 Z3198 126),Z7839,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4987,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u62 Z1516 62),Z5645,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,Z6492,Z2402,Z2402⟩,Z3491⟩,⟨⟨(R u71 Z751 71),(R Z5122 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,Z5769,Z1750,Z1750⟩,⟨(R u52 Z2667 52),Z6962,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4232,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5275,Z1077,Z1077⟩,⟨(R u104 Z2072 104),Z5960,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2941 57),(R Z7516 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4628,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R Z5513 u93 93),Z1232,Z1232⟩,⟨Z2279,Z6272,Z2279,Z2279⟩,Z3321⟩,⟨⟨Z629,Z5019,Z629,Z629⟩,⟨(R Z1604 u127 127),(R (R Z5692 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2461,Z6572,Z2461,Z2461⟩,Z3546⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R Z5788 u63 63) u127 127),(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R u52 Z2683 52),Z7026,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4356,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5307,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u121 Z2115 121),Z6032,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7599,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z440,Z4716,Z440,Z440⟩,⟨Z1355,(R Z5562 u93 93),Z1355,Z1355⟩,⟨Z2319,Z6348,Z2319,Z2319⟩,Z3375⟩,⟨⟨Z666,Z5048,Z666,Z666⟩,⟨Z1652,Z5711,Z1652,Z1652⟩,⟨Z2507,(R Z6758 u75 75),Z2507,Z2507⟩,Z3613⟩,⟨⟨(R u65 Z849 65),(R Z5170 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1857 104),Z5821,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2769,(R (R Z7209 u75 75) u82 82),Z2769,Z2769⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4088,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5190 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1921 u103 103),Z5854,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u126 Z2813 126),Z7337,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z295,(R (R Z4468 u63 63) u127 127),Z295,Z295⟩,⟨(R u71 Z1167 71),Z5461,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u122 122),Z6124,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7733 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z517 u12 12),Z4964,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1450,(R (R Z5616 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u62 Z2368 62),Z6436,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3443⟩,⟨⟨(R u7 Z714 7),(R Z5096 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,Z5748,Z1720,Z1720⟩,⟨(R (R Z2611 u82 82) u122 122),Z6873,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5244,Z1044,Z1044⟩,⟨(R u104 Z1965 104),(R (R Z5870 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2875 u103 103) u127 127),Z7428,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4556,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1205,Z5495,Z1205,Z1205⟩,⟨Z2250,(R Z6232 u75 75),Z2250,Z2250⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z5000,(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1555,(R (R Z5649 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2423,Z6504,Z2423,Z2423⟩,Z3503⟩,⟨⟨Z772,(R (R (R Z5126 u63 63) u84 84) u127 127),Z772,Z772⟩,⟨Z1755,(R (R Z5773 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u52 Z2671 52),Z6973,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3758⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4252 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,Z5285,Z1082,Z1082⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5976 u82 82),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u121 Z2955 121),(R Z7533 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4648 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5519 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2286 76),(R Z6296 u82 82),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3325⟩,⟨⟨(R Z649 u93 93),Z5029,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1609,Z5696,Z1609,Z1609⟩,⟨(R (R Z2480 u40 40) u64 64),Z6592,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3572⟩,⟨⟨Z799,(R Z5151 u84 84),Z799,Z799⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),Z5796,(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨Z2722,(R Z7089 u82 82),Z2722,Z2722⟩,Z3824⟩⟩,⟨⟨⟨Z247,(R Z4372 u93 93),Z247,Z247⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5311 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u121 Z2123 121),Z6044,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z7622,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4732 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1361,(R Z5570 u93 93),Z1361,Z1361⟩,⟨Z2336,(R Z6360 u82 82),Z2336,Z2336⟩,Z3384⟩,⟨⟨Z678,(R (R Z5053 u63 63) u127 127),Z678,Z678⟩,⟨(R Z1656 u94 94),Z5728,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2521 57),(R Z6795 u82 82),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3617⟩,⟨⟨(R u65 Z856 65),(R Z5174 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,(R (R Z5831 u63 63) u127 127),Z1874,Z1874⟩,⟨(R u62 Z2774 62),(R (R Z7228 u28 28) u75 75),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z974 52),Z5220,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1931,Z5858,Z1931,Z1931⟩,⟨Z2825,(R Z7356 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),Z4492,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),Z5471,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z6160,Z2196,Z2196⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7740 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4971 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1464,Z5628,Z1464,Z1464⟩,⟨(R u126 Z2384 126),(R Z6456 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3452⟩,⟨⟨(R u7 Z722 7),(R Z5100 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z5755,Z1734,Z1734⟩,⟨(R u52 Z2620 52),(R Z6922 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z5261,Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5902,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2882,(R Z7452 u28 28),Z2882,Z2882⟩⟩,⟨⟨Z334,Z4576,Z334,Z334⟩,⟨Z1212,Z5501,Z1212,Z1212⟩,⟨Z2259,Z6245,Z2259,Z2259⟩,(R u126 Z3304 126)⟩,⟨⟨Z606,Z5006,Z606,Z606⟩,⟨Z1574,Z5656,Z1574,Z1574⟩,⟨Z2431,Z6532,Z2431,Z2431⟩,Z3521⟩,⟨⟨(R Z779 u12 12),(R Z5135 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1760,Z5780,Z1760,Z1760⟩,⟨(R u52 Z2675 52),(R Z6993 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3762⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4324,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1089,(R (R Z5297 u63 63) u127 127),Z1089,Z1089⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z5992 u28 28),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u121 Z2959 121),(R Z7578 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,(R (R Z4672 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5538 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z6312 u28 28),Z2295,Z2295⟩,Z3341⟩,⟨⟨Z653,(R (R Z5035 u63 63) u127 127),Z653,Z653⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5701 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u104 Z2488 104),Z6628,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3589⟩,⟨⟨Z808,(R (R (R Z5156 u63 63) u84 84) u127 127),Z808,Z808⟩,⟨(R u52 Z1834 52),Z5804,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2732,Z7122,Z2732,Z2732⟩,Z3835⟩⟩,⟨⟨⟨Z263,(R Z4412 u93 93),Z263,Z263⟩,⟨(R u7 Z1137 7),(R Z5423 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,Z6060,Z2131,Z2131⟩,⟨(R u121 Z3046 121),(R Z7646 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4918 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1389,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1389,Z1389⟩,⟨Z2346,(R Z6392 u82 82),Z2346,Z2346⟩,Z3390⟩,⟨⟨Z689,(R Z5060 u84 84),Z689,Z689⟩,⟨(R u1 Z1677 1),Z5732,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2542 121),Z6807,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3627⟩,⟨⟨Z917,(R Z5178 u84 84),Z917,Z917⟩,⟨Z1885,(R (R Z5836 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u62 Z2783 62),(R (R Z7251 u28 28) u75 75),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z5183 u84 84),Z940,Z940⟩,⟨Z1897,Z5844,Z1897,Z1897⟩,⟨(R u62 Z2792 62),(R (R Z7310 u28 28) u82 82),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z271,Z4440,Z271,Z271⟩,⟨(R u7 Z1146 7),Z5431,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,Z6092,Z2162,Z2162⟩,⟨(R Z3069 u127 127),(R Z7691 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 Z483 90),Z4929,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2356 62),(R Z6411 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3420⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6833,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4132 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z983 52),(R Z5231 u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1949,Z5863,Z1949,Z1949⟩,⟨Z2837,Z7371,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z314 7),Z4524,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1191,Z5479,Z1191,Z1191⟩,⟨(R Z2238 u75 75),(R Z6184 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7765 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4980,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 Z1509 62),Z5640,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z6472,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3471⟩,⟨⟨(R u71 Z740 71),(R (R Z5113 u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z5766,Z1744,Z1744⟩,⟨(R u99 Z2656 99),(R Z6951 u82 82),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4221,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u93 93),(R (R Z5267 u63 63) u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u104 Z2068 104),Z5942,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2924 104),(R Z7495 u82 82),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z340 7),Z4608,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R (R Z5508 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2276,Z6264,Z2276,Z2276⟩,Z3318⟩,⟨⟨Z621,Z5015,Z621,Z621⟩,⟨(R (R Z1601 u93 93) u127 127),Z5683,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6556 u28 28),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3531⟩,⟨⟨Z788,(R Z5144 u84 84),Z788,Z788⟩,⟨(R u99 Z1794 99),(R (R Z5785 u63 63) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u52 Z2680 52),Z7010,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4344,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1102,Z5304,Z1102,Z1102⟩,⟨(R u57 Z2095 57),Z6016,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7593 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4700,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5555 u93 93),Z1341,Z1341⟩,⟨Z2313,Z6328,Z2313,Z2313⟩,Z3357⟩,⟨⟨Z660,(R (R Z5041 u63 63) u127 127),Z660,Z660⟩,⟨Z1640,(R (R Z5706 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u104 Z2498 104),Z6708,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3608⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R u99 Z1849 99) 104),(R (R Z5813 u63 63) u127 127),(R u104 (R u99 Z1849 99) 104),(R u104 (R u99 Z1849 99) 104)⟩,⟨Z2744,(R (R Z7178 u28 28) u75 75),Z2744,Z2744⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4076,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5187 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1914,(R (R Z5849 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u126 Z2807 126),Z7326,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z291,Z4456,Z291,Z291⟩,⟨(R u71 Z1161 71),Z5447,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,Z6112,Z2180,Z2180⟩,⟨(R (R Z3119 u116 116) u122 122),Z7706,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4952 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u90 Z1433 90),Z5600,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2364 62),Z6425,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3427⟩,⟨⟨(R u7 Z707 7),(R Z5092 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5745,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6847 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4160 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,Z5235,Z1027,Z1027⟩,⟨Z1957,(R (R Z5867 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2855,(R Z7413 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z318 71),Z4540,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1199,Z5491,Z1199,Z1199⟩,⟨Z2245,(R Z6200 u75 75),Z2245,Z2245⟩,⟨(R u126 Z3201 126),Z7841,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z4989,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u62 Z1520 62),(R (R Z5646 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2403,(R Z6496 u28 28),Z2403,Z2403⟩,Z3498⟩,⟨⟨(R Z754 u75 75),(R Z5123 u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1752,Z5770,Z1752,Z1752⟩,⟨(R u52 Z2668 52),Z6965,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4236,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1078,(R (R Z5276 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u104 Z2073 104),(R Z5964 u75 75),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2943 57),(R (R Z7522 u28 28) u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4632,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),(R Z5515 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2281 76),Z6280,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3322⟩,⟨⟨Z632,(R (R Z5020 u63 63) u127 127),Z632,Z632⟩,⟨(R (R Z1605 u93 93) u127 127),Z5693,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6580,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3547⟩,⟨⟨(R u76 Z796 76),(R Z5148 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5792,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u52 Z2684 52),(R Z7047 u75 75),(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4360,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5308,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u121 Z2117 121),(R Z6036 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z7606,Z3018,Z3018⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4720 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1358,(R Z5564 u93 93),Z1358,Z1358⟩,⟨Z2320,(R Z6352 u82 82),Z2320,Z2320⟩,Z3376⟩,⟨⟨Z675,Z5049,Z675,Z675⟩,⟨(R Z1653 u94 94),Z5715,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2509 57),Z6773,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1862 104),(R (R Z5822 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2770,(R (R Z7217 u28 28) u75 75),Z2770,Z2770⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4092,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u67 67),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1922,Z5855,Z1922,Z1922⟩,⟨(R u126 Z2815 126),Z7339,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,Z4472,Z296,Z296⟩,⟨(R u71 Z1169 71),Z5462,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2187 u122 122),Z6128,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3124,(R Z7735 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4965 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1455,Z5618,Z1455,Z1455⟩,⟨(R u126 Z2377 126),Z6440,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3445⟩,⟨⟨(R u7 Z716 7),(R Z5097 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R (R Z5749 u63 63) u127 127),Z1723,Z1723⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),Z6895,(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4180 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨(R u104 Z1966 104),(R (R Z5871 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7438,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4560,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1206,Z5496,Z1206,Z1206⟩,⟨Z2253,Z6236,Z2253,Z2253⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z5002,(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1558,Z5650,Z1558,Z1558⟩,⟨(R Z2425 u63 63),Z6512,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3505⟩,⟨⟨Z773,(R Z5132 u84 84),Z773,Z773⟩,⟨Z1757,Z5776,Z1757,Z1757⟩,⟨(R u52 Z2672 52),Z6976,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3759⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4313 u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1084,Z5288,Z1084,Z1084⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5980,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u121 Z2956 121),(R Z7540 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4652,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2287 76),Z6300,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3326⟩,⟨⟨(R Z650 u93 93),Z5032,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1614,(R (R Z5697 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u104 Z2482 104),Z6600,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3574⟩,⟨⟨Z800,(R Z5152 u84 84),Z800,Z800⟩,⟨Z1818,Z5798,Z1818,Z1818⟩,⟨Z2723,(R Z7097 u28 28),Z2723,Z2723⟩,Z3825⟩⟩,⟨⟨⟨Z259,(R Z4392 u93 93),Z259,Z259⟩,⟨Z1129,(R (R Z5312 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R Z6048 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R Z7633 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4904 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1363 u28 28),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2342,(R (R Z6364 u28 28) u82 82),Z2342,Z2342⟩,Z3385⟩,⟨⟨Z679,(R (R Z5056 u63 63) u127 127),Z679,Z679⟩,⟨(R Z1658 u94 94),Z5729,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2535 121),(R (R Z6796 u28 28) u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3618⟩,⟨⟨Z877,(R Z5175 u84 84),Z877,Z877⟩,⟨Z1876,Z5832,Z1876,Z1876⟩,⟨(R u62 Z2777 62),(R Z7232 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4108,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R (R Z5221 u63 63) u127 127),Z976,Z976⟩,⟨Z1933,(R (R Z5859 u63 63) u127 127),Z1933,Z1933⟩,⟨Z2826,(R Z7358 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z304 7),Z4496,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z5472 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2202,Z6168,Z2202,Z2202⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7742 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4973 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1469,Z5630,Z1469,Z1469⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3456⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5758,Z1735,Z1735⟩,⟨(R u52 Z2622 52),Z6926,(R u52 Z2622 52),(R u52 Z2622 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,Z5262,Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z5906,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 Z2885 52),Z7455,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4580,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,(R (R Z5502 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2269,Z6248,Z2269,Z2269⟩,(R u126 Z3305 126)⟩,⟨⟨Z609,Z5009,Z609,Z609⟩,⟨(R Z1577 u63 63),(R (R Z5662 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2434,(R Z6536 u28 28),Z2434,Z2434⟩,Z3522⟩,⟨⟨(R Z780 u12 12),(R Z5136 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1761,Z5781,Z1761,Z1761⟩,⟨(R u52 Z2676 52),(R Z6995 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4328,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1092,Z5299,Z1092,Z1092⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z7582,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4676,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5540 u93 93),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2299,Z6316,Z2299,Z2299⟩,Z3351⟩,⟨⟨Z654,Z5036,Z654,Z654⟩,⟨(R (R Z1629 u28 28) u64 64),Z5702,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u104 Z2489 104),Z6660,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3591⟩,⟨⟨Z811,(R Z5158 u84 84),Z811,Z811⟩,⟨(R u52 Z1838 52),Z5805,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2735,(R Z7131 u28 28),Z2735,Z2735⟩,Z3837⟩⟩,⟨⟨⟨Z267,(R (R (R Z4420 u63 63) u93 93) u127 127),Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5425 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z6063 u28 28),Z2136,Z2136⟩,⟨(R u121 Z3047 121),(R Z7648 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4919 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1390 u75 75),(R Z5581 u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2347,(R Z6400 u82 82),Z2347,Z2347⟩,Z3412⟩,⟨⟨Z693,(R Z5068 u84 84),Z693,Z693⟩,⟨(R u1 Z1678 1),Z5736,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2544 121),(R Z6808 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨Z919,(R Z5179 u84 84),Z919,Z919⟩,⟨Z1888,(R (R Z5837 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u62 Z2786 62),(R (R Z7256 u28 28) u75 75),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4068 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,(R Z5184 u84 84),Z941,Z941⟩,⟨Z1902,(R (R Z5846 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u126 Z2800 126),(R Z7314 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z272,Z4444,Z272,Z272⟩,⟨(R u7 Z1148 7),Z5441,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z6100,Z2173,Z2173⟩,⟨Z3071,(R Z7693 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z484,Z4933,Z484,Z484⟩,⟨(R u90 Z1424 90),Z5587,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2358 62),(R Z6412 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3422⟩,⟨⟨(R Z703 u94 94),(R (R Z5088 u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5742 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6839 u28 28),Z2560,Z2560⟩,Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4136 u84 84) u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u52 Z986 52),(R Z5232 u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1950 u40 40),Z5864,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2848,Z7385,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z315 7),Z4528,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R (R Z5480 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2242,(R Z6188 u75 75),Z2242,Z2242⟩,⟨(R u126 Z3195 126),(R Z7767 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4983,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 Z1510 62),(R (R Z5642 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z6480,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3472⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R (R Z5767 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u99 Z2658 99),(R Z6953 u82 82),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u93 93),Z5269,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u104 Z2070 104),Z5950,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2926 u116 116),(R (R Z7502 u28 28) u82 82),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4620 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1230 u84 84),(R Z5509 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2277 76),Z6269,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3319⟩,⟨⟨Z623,Z5016,Z623,Z623⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5686 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6560 u28 28),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3534⟩,⟨⟨(R u76 Z790 76),(R Z5145 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u99 Z1799 99),Z5786,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u52 Z2681 52),Z7023,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4348,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5305,Z1105,Z1105⟩,⟨(R u57 Z2100 57),Z6020,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4704,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R Z5557 u93 93),Z1352,Z1352⟩,⟨Z2316,Z6336,Z2316,Z2316⟩,Z3372⟩,⟨⟨Z661,Z5044,Z661,Z661⟩,⟨Z1641,(R (R Z5707 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u104 Z2500 104),Z6725,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3609⟩,⟨⟨(R u1 Z827 1),(R Z5165 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R u99 Z1851 99) 104),(R (R Z5816 u63 63) u127 127),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨Z2766,(R Z7182 u75 75),Z2766,Z2766⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4080,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5188 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1919 u103 103),(R (R Z5851 u63 63) u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 Z2809 126),Z7332,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z293,Z4460,Z293,Z293⟩,⟨(R u71 Z1163 71),Z5452,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2183 u122 122),(R Z6116 u82 82),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3120 u122 122),Z7719,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4958,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5606,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2365 62),Z6427,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3428⟩,⟨⟨(R u7 Z710 7),(R Z5093 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R (R Z5746 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z6850,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4168 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,Z5239,Z1028,Z1028⟩,⟨(R u104 Z1962 104),(R (R Z5868 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2858,Z7417,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z320 71),Z4544,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1200,Z5492,Z1200,Z1200⟩,⟨Z2247,(R Z6212 u75 75),Z2247,Z2247⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R (R Z4990 u63 63) u127 127),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1553,Z5647,Z1553,Z1553⟩,⟨Z2405,Z6497,Z2405,Z2405⟩,Z3500⟩,⟨⟨Z758,(R Z5124 u84 84),Z758,Z758⟩,⟨Z1753,Z5771,Z1753,Z1753⟩,⟨(R u52 Z2669 52),Z6971,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4240,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5283,Z1079,Z1079⟩,⟨(R u104 Z2075 104),Z5968,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z2948 57),(R (R Z7525 u28 28) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4636,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1234 u84 84),(R Z5517 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2283 76),Z6284,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3323⟩,⟨⟨(R Z646 u93 93),Z5027,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,Z5694,Z1606,Z1606⟩,⟨(R Z2477 u64 64),Z6588,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3548⟩,⟨⟨(R u76 Z797 76),(R Z5149 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5794,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u52 Z2685 52),Z7062,(R u52 Z2685 52),(R u52 Z2685 52)⟩,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4368 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5309 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),Z6040,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z7619,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4724,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1359,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1359,Z1359⟩,⟨Z2325,(R Z6356 u82 82),Z2325,Z2325⟩,Z3378⟩,⟨⟨Z676,(R (R Z5050 u63 63) u127 127),Z676,Z676⟩,⟨(R Z1654 u94 94),(R (R Z5716 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2512 57),Z6787,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩,⟨⟨(R u65 Z853 65),(R Z5172 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R (R Z5827 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2771,(R Z7221 u75 75),Z2771,Z2771⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R (R (R Z5192 u63 63) u84 84) u127 127),Z971,Z971⟩,⟨(R Z1923 u103 103),(R (R Z5856 u63 63) u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 Z2816 126),Z7347,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,Z4484,Z297,Z297⟩,⟨(R u71 Z1171 71),(R (R Z5463 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u122 122),Z6136,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7737 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z519,(R Z4966 u93 93),Z519,Z519⟩,⟨Z1459,Z5623,Z1459,Z1459⟩,⟨(R u126 Z2380 126),Z6448,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3446⟩,⟨⟨(R u7 Z719 7),(R Z5098 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z5750,Z1724,Z1724⟩,⟨Z2613,(R Z6911 u75 75),Z2613,Z2613⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R (R Z5246 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1968,(R (R Z5872 u63 63) u127 127),Z1968,Z1968⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7444 u28 28),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4564,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1207,(R (R Z5498 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2254,(R Z6240 u82 82),Z2254,Z2254⟩,(R u126 Z3302 126)⟩,⟨⟨Z599,Z5004,Z599,Z599⟩,⟨Z1564,(R (R Z5651 u63 63) u127 127),Z1564,Z1564⟩,⟨(R Z2427 u63 63),Z6520,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3517⟩,⟨⟨Z774,(R Z5133 u84 84),Z774,Z774⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R u52 Z2673 52),Z6986,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3760⟩⟩,⟨⟨⟨Z164,(R Z4316 u93 93),Z164,Z164⟩,⟨Z1086,Z5290,Z1086,Z1086⟩,⟨(R u104 (R Z2079 u103 103) 104),Z5984,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u121 Z2957 121),(R Z7568 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4656,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5528 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2288 76),Z6304,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3337⟩,⟨⟨(R Z651 u93 93),Z5033,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1620,Z5699,Z1620,Z1620⟩,⟨(R u104 Z2485 104),Z6608,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3575⟩,⟨⟨(R u76 Z801 76),(R Z5154 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u52 Z1832 52),Z5799,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2729,Z7101,Z2729,Z2729⟩,Z3830⟩⟩,⟨⟨⟨Z261,(R Z4396 u93 93),Z261,Z261⟩,⟨(R u7 Z1132 7),(R Z5418 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6052,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7634,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R Z4916 u84 84),Z473,Z473⟩,⟨(R Z1364 u28 28),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2344,(R Z6368 u82 82),Z2344,Z2344⟩,Z3386⟩,⟨⟨Z680,(R Z5058 u84 84),Z680,Z680⟩,⟨Z1659,Z5730,Z1659,Z1659⟩,⟨(R u121 Z2538 121),(R Z6797 u82 82),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩,⟨⟨(R Z885 u26 26),(R Z5176 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1877,Z5833,Z1877,Z1877⟩,⟨(R u62 Z2780 62),(R Z7242 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4112,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z977 52),(R Z5222 u93 93),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1934,Z5860,Z1934,Z1934⟩,⟨Z2828,(R Z7359 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z305 7),Z4500,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5474,Z1182,Z1182⟩,⟨Z2208,(R Z6172 u75 75),Z2208,Z2208⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7755 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4975 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1470,(R (R Z5631 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u126 Z2388 126),Z6464,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3458⟩,⟨⟨(R u7 Z725 7),(R (R Z5102 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,Z5759,Z1736,Z1736⟩,⟨Z2626,Z6928,Z2626,Z2626⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4200 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,Z5264,Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z5910,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u104 Z2912 104),Z7462,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4588 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5504,Z1222,Z1222⟩,⟨Z2270,Z6252,Z2270,Z2270⟩,(R u126 Z3306 126)⟩,⟨⟨Z615,Z5010,Z615,Z615⟩,⟨(R Z1578 u63 63),Z5665,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6545 u28 28),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3524⟩,⟨⟨Z782,(R (R (R Z5137 u63 63) u84 84) u127 127),Z782,Z782⟩,⟨Z1762,(R (R Z5782 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u52 Z2677 52),(R Z6997 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4332,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1098,Z5300,Z1098,Z1098⟩,⟨(R u57 Z2086 57),Z6005,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z7588 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4684,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2304,Z6320,Z2304,Z2304⟩,Z3352⟩,⟨⟨Z655,Z5037,Z655,Z655⟩,⟨(R (R Z1632 u28 28) u64 64),Z5703,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u104 Z2491 104),Z6664,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3593⟩,⟨⟨(R u1 Z814 1),(R Z5160 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u99 Z1845 99) 104),(R (R Z5806 u63 63) u127 127),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨Z2738,(R Z7133 u28 28),Z2738,Z2738⟩,Z3841⟩⟩,⟨⟨⟨Z268,Z4424,Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5427 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z6064 u28 28),Z2151,Z2151⟩,⟨(R u121 Z3058 121),Z7654,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1391 u75 75),(R Z5582 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2348,Z6404,Z2348,Z2348⟩,Z3413⟩,⟨⟨Z696,(R Z5069 u84 84),Z696,Z696⟩,⟨(R Z1680 u35 35),(R (R Z5737 u63 63) u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨Z922,(R Z5180 u84 84),Z922,Z922⟩,⟨Z1893,Z5840,Z1893,Z1893⟩,⟨(R u62 Z2787 62),(R Z7259 u75 75),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29329 ok29329)
