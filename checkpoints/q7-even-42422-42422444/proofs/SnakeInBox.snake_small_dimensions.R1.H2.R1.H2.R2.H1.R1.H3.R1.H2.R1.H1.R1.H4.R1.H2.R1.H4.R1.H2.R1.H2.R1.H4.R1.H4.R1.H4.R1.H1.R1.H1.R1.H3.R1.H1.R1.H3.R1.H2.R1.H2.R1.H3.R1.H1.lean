import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s29052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 5682263784414951669772) (lf 127007083520195) (lf 127007083520195)) (lf 62129856929895)) (node (node (lf 1138699) (lf 900822189115768890) (lf 1138699) (lf 1138699)) (node (lf 164929965686796) (lf 8265042165009354391606) (lf 164929965686796) (lf 164929965686796)) (node (lf 1695823) (lf 7453223277486374420500) (lf 1695823) (lf 1695823)) (lf 958565)) (node (node (lf 12013707411) (lf 16107044888) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 9150566950839874437184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256153) (lf 909828290133966874) (lf 6510256153) (lf 6510256153)) (lf 3244303)) (node (node (lf 18143888236565) (lf 119857237147676) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 9150666049822886068324) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 999900283486847014) (lf 15772459235) (lf 15772459235)) (lf 3408193))) (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 7453178237092054122508) (lf 5436416069) (lf 5436416069)) (lf 140203907735787)) (node (node (lf 918813498284261508) (lf 1117002668079775816) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226795) (lf 8265123229802647207990) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412365) (lf 909808495569223700) (lf 53331750412365) (lf 53331750412365)) (lf 2023655)) (node (node (lf 117108525670533) (lf 1053947873035026456) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371814629402) (lf 9371900862525073948744) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 7453250305681208459296) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 10805813389) (lf 7084387479601361141788) (lf 10805813389) (lf 10805813389)) (node (lf 5033730115) (lf 111058526797898) (lf 5033730115) (lf 5033730115)) (node (lf 15369781412) (lf 909820588586516522) (lf 15369781412) (lf 15369781412)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 131956428636256) (lf 12416508069) (lf 12416508069)) (node (lf 13490487432) (lf 7010555458514021908492) (lf 13490487432) (lf 13490487432)) (lf 9372026984762366017710)) (node (node (lf 1695883) (lf 1008926172627337306) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 7822284280641524072506) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 7453232285785140805654) (lf 6107586627) (lf 6107586627)) (lf 1720444884026638398)) (node (node (lf 12282224791) (lf 1008922871206674456) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211759) (lf 8486529206778466173004) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357932668928030) (lf 8781559994178788212768) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162407)) (node (node (lf 12819112095) (lf 112162400469046) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 6051252706886319079432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846534) (lf 107764488405060) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359067))) (node (node (node (lf 319495) (lf 15033171979) (lf 319495) (lf 319495)) (node (lf 7181131819) (lf 139654083887216) (lf 7181131819) (lf 7181131819)) (node (lf 8634058123378647646346) (lf 828744804740546580) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175186096)) (node (node (lf 3288604689) (lf 1026906483658555416) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 9371981919621785370682) (lf 65425170161703) (lf 65425170161703)) (node (lf 117112082825364) (lf 6051252716781923729434) (lf 117112082825364) (lf 117112082825364)) (lf 3482023)) (node (node (lf 50031738740763) (lf 1035953265466703896) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117023) (lf 9150593986731289870426) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510338129) (lf 7453340379872779288612) (lf 6510338129) (lf 6510338129)) (lf 3309873)) (node (node (lf 87046200935750735069642768) (lf 128655343566906) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 765686710423339016) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282160193960349040712) (lf 108858631127110) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391851)))) (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 136352864600136) (lf 3422871587) (lf 3422871587)) (node (lf 15503777987) (lf 7010429357724455305228) (lf 15503777987) (lf 15503777987)) (lf 62129856897071)) (node (node (lf 614411) (lf 1053947875249963072) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8855337975369133785142) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 6494019607249497178132) (lf 7449747535) (lf 7449747535)) (lf 8121147495)) (node (node (lf 14161207443) (lf 954863182198259736) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8634103152771341254720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510157849) (lf 909811792493494298) (lf 6510157849) (lf 6510157849)) (lf 3178773)) (node (node (lf 1279039888305635348) (lf 128653330300956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575601) (lf 101164465954828) (lf 12953575601) (lf 12953575601)) (node (lf 15504007363) (lf 909818389563260966) (lf 15504007363) (lf 15504007363)) (lf 3547567))) (node (node (node (lf 1335435) (lf 1138712) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 131955623329876) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899512329) (lf 7010483400919983849484) (lf 4899512329) (lf 4899512329)) (lf 132507192058063)) (node (node (lf 385041) (lf 1026932874555457612) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 8486511180285328752694) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 7453178242589612261398) (lf 62127843418185) (lf 62127843418185)) (lf 8121147497)) (node (node (lf 116558232961156) (lf 954873077803057176) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276715) (lf 8412724213885960978504) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489244826) (lf 792721500716531744) (lf 122060489244826) (lf 122060489244826)) (lf 3293467)) (node (node (lf 2214846491) (lf 9150449837458353291292) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 6493884492663606050824) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 855785096081817648) (lf 1892455) (lf 1892455)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 12214951990) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 128658162139236) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 909828289194442764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9372022478413690945710)) (node (node (lf 1433759) (lf 1117012563684425818) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 9150449853951027707962) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 765694407004733462) (lf 14295916691) (lf 14295916691)) (lf 140204243271870)) (node (node (lf 1677910037) (lf 1080980466318344216) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148511) (lf 9372026965513663807564) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321423) (lf 828753601907441700) (lf 15101321423) (lf 15101321423)) (lf 3309863)) (node (node (lf 14966579355) (lf 125356540198966) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 828750301493461000) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720617126) (lf 111063023091786) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277151))) (node (node (node (lf 1368199) (lf 15435874315) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 8264979114614571089974) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 6272586620770541846548) (lf 44535388921869) (lf 44535388921869)) (lf 974947)) (node (node (lf 10805715085) (lf 1144000075715018776) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 9371846814931498893376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14161600663) (lf 7010483408616565243930) (lf 14161600663) (lf 14161600663)) (lf 3211529)) (node (node (lf 85232590957989897410068490) (lf 1080990361923141656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866543) (lf 9150666044325327929434) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457250336) (lf 8191264186018032074788) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522871)) (node (node (lf 123705863954589) (lf 116561118134336) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 101164197216264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1630363545429098570) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 123158993305676) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 6272568601973985820684) (lf 44535120453701) (lf 44535120453701)) (lf 61030076833839)) (node (node (lf 1663115) (lf 1026930675263766600) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 8043735279319965663286) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 7453277320681902964756) (lf 7449731143) (lf 7449731143)) (lf 7986798647)) (node (node (lf 1220629) (lf 1053942375476805656) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 9372062987713613070400) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248150851608) (lf 6493992592248802672672) (lf 1549304248150851608) (lf 1549304248150851608)) (lf 3293461)) (node (node (lf 88521223397525) (lf 6863008536317934354460) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 909811794976522266) (lf 106115691323553) (lf 106115691323553)) (node (lf 8634112179769926238370) (lf 828759099868315690) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227973))) (node (node (node (lf 1597603) (lf 109960223064088) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109417990) (lf 126458467762266) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 7453223273088327909388) (lf 57729796874249) (lf 57729796874249)) (lf 140203773485287)) (node (node (lf 81605370723245044590002182) (lf 1117004867103031372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 8486529194683838267446) (lf 4362477585) (lf 4362477585)) (node (lf 101553310987325458780586000) (lf 7453205264187376533526) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712122552)) (node (node (lf 84022336846697872777953286) (lf 1053952271081603096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855786745484361882) (lf 9371954905720602493000) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 101165807829024) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 2080595991) (lf 8855355975473992138780) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 6493920521460625080328) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 909823887121399856) (lf 57731273252903) (lf 57731273252903)) (lf 3244369))) (node (node (node (lf 10000375941) (lf 13422878792) (lf 10000375941) (lf 10000375941)) (node (lf 12416589961) (lf 128658296356966) (lf 12416589961) (lf 12416589961)) (node (lf 120410282221763) (lf 7453340366678639755276) (lf 120410282221763) (lf 120410282221763)) (lf 62129856716849)) (node (node (lf 1187857) (lf 1117015862219309152) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 8486457139288823463994) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 101165136740374) (lf 14698569923) (lf 14698569923)) (lf 3162371)) (node (node (lf 18143619751945) (lf 1080983764853276696) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251527134608856825886) (lf 8855446078252865290324) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202833862815) (lf 765702103586127908) (lf 140202833862815) (lf 140202833862815)) (lf 3244331)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 6272631650169745866760) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498697) (lf 12348883024) (lf 57731273498697) (lf 57731273498697)) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 16107044875) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944578863022218) (lf 7822284278442500816950) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1495237412451287052) (lf 6051252713483388846100) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023651)) (node (node (lf 11879587985) (lf 13422362648) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 8043735284817523802176) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830104774) (lf 7010501423015074758682) (lf 135254830104774) (lf 135254830104774)) (lf 3326217)) (node (node (lf 120407194820755) (lf 1117021358502264856) (lf 120407194820755) (lf 120407194820755)) (node (lf 7084410014100092207262) (lf 9371972933313251541088) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101313184) (lf 7453250308979743342630) (lf 15101313184) (lf 15101313184)) (lf 3473723)) (node (node (lf 123708011454621) (lf 126456722931776) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 7453376393276635529224) (lf 1630279) (lf 1630279)) (lf 131407411962059) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 131955086458956) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 6125012663782550487052) (lf 44535120453641) (lf 44535120453641)) (lf 110621361578709332567638062)) (node (node (lf 81000833945388945089052676) (lf 1053952273296474184) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 8634031089679745056822) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 7453340371076686266388) (lf 16040714443) (lf 16040714443)) (lf 16712130743)) (node (node (lf 10182728842672787832836) (lf 1035930175722176536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576115739) (lf 8412670170690432434248) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 828753601639006240) (lf 50033349713947) (lf 50033349713947)) (lf 3227927)) (node (node (lf 10537361557) (lf 8412535038512355262492) (lf 10537361557) (lf 10537361557)) (node (lf 106115288670369) (lf 909820591069544490) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604255219359170596) (lf 909828291207708714) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 128652189450264) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 139652607492186) (lf 15503646887) (lf 15503646887)) (node (lf 110514207752328) (lf 828755799320117260) (lf 110514207752328) (lf 110514207752328)) (lf 140203773485231)) (node (node (lf 1433745) (lf 1053958870366240852) (lf 1433745) (lf 1433745)) (node (lf 16174686383) (lf 9371981917422762115126) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461164236816) (lf 6493992586751244533782) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 69826438225983)) (node (node (lf 10256632915856606773254) (lf 1035940071326973976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12886425756) (lf 8855473093253559795784) (lf 12886425756) (lf 12886425756)) (node (lf 69825364451407) (lf 7453376406470775062560) (lf 69825364451407) (lf 69825364451407)) (lf 3293473)) (node (node (lf 6375596055) (lf 8634085118581622439964) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 828744803935240200) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 891817192172601406) (lf 131407143526599) (lf 131407143526599)) (lf 3178841))) (node (node (node (lf 13221666949) (lf 14228217940) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275464) (lf 131957099724906) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 909804097522712588) (lf 129207314768067) (lf 129207314768067)) (lf 1657386792661942320)) (node (node (lf 5435957261) (lf 10469212184) (lf 5435957261) (lf 5435957261)) (node (lf 837769598262853778) (lf 8486511182484352008250) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 909809593470238742) (lf 117112149942421) (lf 117112149942421)) (lf 3260675)) (node (node (lf 1269787) (lf 1035951066443415576) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 9150666041026793046100) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114587343) (lf 792723701350400036) (lf 17114587343) (lf 17114587343)) (lf 3457325)) (node (node (lf 35736342732817) (lf 119859250413626) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111478853765) (lf 828753600028393480) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642341) (lf 8191264200311683235902) (lf 66528037642341) (lf 66528037642341)) (lf 3457383))) (node (node (node (lf 9731907717) (lf 954863185889493046) (lf 9731907717) (lf 9731907717)) (node (lf 2885984269) (lf 9150449851752004452406) (lf 2885984269) (lf 2885984269)) (node (lf 112713499443340) (lf 7010483405318030360596) (lf 112713499443340) (lf 112713499443340)) (lf 1859763)) (node (node (lf 1812127763) (lf 15033171992) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 9150539929242110165056) (lf 105015642841239) (lf 105015642841239)) (node (lf 135254830006422) (lf 828755800259641370) (lf 135254830006422) (lf 135254830006422)) (lf 3260685)) (node (node (lf 8043492070650799079562) (lf 105563585773596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371810785588483047582) (lf 9371999954911015813216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181475939) (lf 882806693175001126) (lf 7181475939) (lf 7181475939)) (lf 3277119)) (node (node (lf 1008911880453079196) (lf 112163608428616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027628456416746422278) (lf 8191264170624869285896) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 130857656139946) (lf 3539315))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (node (lf 13893181639) (lf 6051198665889813790732) (lf 13893181639) (lf 13893181639)) (lf 69826572574827)) (node (node (lf 106507) (lf 954865384912748602) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8412616117599299239990) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 738671709728833556) (lf 5436465227) (lf 5436465227)) (lf 958549)) (node (node (lf 14161191059) (lf 16643981336) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8486511185782886891584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120868937) (lf 101165405175834) (lf 8120868937) (lf 8120868937)) (lf 3260687)) (node (node (lf 18143888236557) (lf 123155772080156) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 9372063007504822370404) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 101166210678822) (lf 15369789635) (lf 15369789635)) (lf 3440961))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 1315106069256880132) (lf 125358553464916) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729796874309) (lf 6051252709085342334988) (lf 57729796874309) (lf 57729796874309)) (lf 132507192090831)) (node (node (lf 918820095555379338) (lf 1144024265575612488) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16040452267) (lf 8486484158687564480566) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434573) (lf 8781559987581718446100) (lf 62127843434573) (lf 62127843434573)) (lf 16577781943)) (node (node (lf 85771907383428) (lf 1080969471201902616) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414162721943142426) (lf 8265123239698251857992) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 765699904562872352) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 10537312397) (lf 8264979100320919928860) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 111058526994506) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 8191264189316566958122) (lf 125909249589412) (lf 125909249589412)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 819740903416971292) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 136354475212896) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 7453277316283856453644) (lf 1663051) (lf 1663051)) (lf 8855513644349823500462)) (node (node (lf 1302663) (lf 1026940571136852058) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 8265006138411358617658) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745107) (lf 6494019608349008805910) (lf 1745107) (lf 1745107)) (lf 140204310257855)) (node (node (lf 819742003734659206) (lf 1026937269984591896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 8855473095452583051340) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321435) (lf 87967910199328) (lf 15101321435) (lf 15101321435)) (lf 3211559)) (node (node (lf 14966595743) (lf 116560447045686) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 6125039683181291503624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846502) (lf 909835988728627270) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490139))) (node (node (node (lf 581639) (lf 15033524320) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 139654620758136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 7453160227091591118868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175186096)) (node (node (lf 5436088337) (lf 1035913683047514136) (lf 5436088337) (lf 5436088337)) (node (lf 11437260579116744491030) (lf 9372062984415078187066) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295793812) (lf 6272613645666841002010) (lf 14295793812) (lf 14295793812)) (lf 3547567)) (node (node (lf 85231410240267290920763402) (lf 1080989262411497496) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 8855473103149164445786) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338081) (lf 7453367401470543560740) (lf 6510338081) (lf 6510338081)) (lf 3359031)) (node (node (lf 87046201075363972919820304) (lf 131953878499386) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182341) (lf 7453277314084833198088) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196226605860028488) (lf 111057654382666) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457387)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 6644097059) (lf 139651399532616) (lf 6644097059) (lf 6644097059)) (node (lf 15503843527) (lf 7453151215494289850380) (lf 15503843527) (lf 15503843527)) (lf 69826572574799)) (node (node (lf 1155211) (lf 954873081225707592) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 9150485880549023481910) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 828755799856988180) (lf 5302214727) (lf 5302214727)) (lf 8121147447)) (node (node (lf 12013756563) (lf 1008906378532012056) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9150620994035402981440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967193) (lf 8191264180520473935898) (lf 8120967193) (lf 8120967193)) (lf 3195157)) (node (node (lf 1279039888305635340) (lf 131951865233436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575585) (lf 909804098395127820) (lf 12953575585) (lf 12953575585)) (node (lf 15504007331) (lf 8191264187117543702566) (lf 15504007331) (lf 15504007331)) (lf 3457347))) (node (node (node (lf 1597579) (lf 100064886702104) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 7453205258689818394636) (lf 57729259970569) (lf 57729259970569)) (lf 132507192058031)) (node (node (lf 647185) (lf 1053954472319729740) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 8634085132875273601078) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 6125039690877872898070) (lf 62128917192781) (lf 62128917192781)) (lf 1693419988264583272)) (node (node (lf 954848892909928580) (lf 1008916274136809496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276699) (lf 8486511190180933402696) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489179290) (lf 792721502327144480) (lf 122060489179290) (lf 122060489179290)) (lf 3326235)) (node (node (lf 2214846487) (lf 9371810766343270563868) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 7453115184498247565320) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 909828291610361904) (lf 61029942616135) (lf 61029942616135)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 12483387450) (lf 10000343173) (lf 10000343173)) (node (lf 12416589989) (lf 131956697071716) (lf 12416589989) (lf 12416589989)) (node (lf 99740291179273090748661770) (lf 101164465651724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1974385)) (node (node (lf 1695903) (lf 1144034161180262490) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 8265042167208377647162) (lf 3691405347) (lf 3691405347)) (node (lf 1794259) (lf 7453277321781414592534) (lf 1794259) (lf 1794259)) (lf 140204243140798)) (node (node (lf 18143619768329) (lf 1144030862041055256) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705591) (lf 9371927890719907987540) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 7453232293481722200100) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 12819095703) (lf 126456051843126) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 7453205256490795139080) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 999910180299456586) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 1630343) (lf 15436177510) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 8486340043499488362550) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 6493947549655459119124) (lf 42336231399437) (lf 42336231399437)) (lf 974931)) (node (node (lf 11879456909) (lf 12214255640) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 7822338327135587500096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577716423) (lf 7453205266386399789082) (lf 16577716423) (lf 16577716423)) (lf 3227913)) (node (node (lf 120407194837147) (lf 1117019159478976536) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866527) (lf 8486529217773582450784) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843422) (lf 909817291662245924) (lf 1843422) (lf 1843422)) (lf 3359035)) (node (node (lf 123708011454623) (lf 119859653066816) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 101164197412872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1630363545429098538) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 125358016593996) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 6493929530858903093260) (lf 4899528773) (lf 4899528773)) (lf 69826438291535)) (node (node (lf 1155085) (lf 1026930675532202056) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8265096208204882935862) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 792714905257377812) (lf 7449862223) (lf 7449862223)) (lf 17114800375)) (node (node (lf 46731190509587) (lf 1080963973643681816) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711688377) (lf 9150503904843137646664) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248956157976) (lf 7010501426313609642016) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 3326229)) (node (node (lf 88521223397517) (lf 7084369465202851627036) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526449) (lf 855771897982861344) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 7453277332776530870314) (lf 1876069) (lf 1876069)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 109960491499544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 128657491050586) (lf 12282290339) (lf 12282290339)) (node (lf 7047028745) (lf 738667311682322444) (lf 7047028745) (lf 7047028745)) (lf 131407411994831)) (node (node (lf 1187979) (lf 981901276328181844) (lf 1187979) (lf 1187979)) (node (lf 7583834161) (lf 8634103147273783115830) (lf 7583834161) (lf 7583834161)) (node (lf 101553901283135817486237712) (lf 720658410730946582) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2039992)) (node (node (lf 10256524826167014998022) (lf 1080973869248479256) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581243) (lf 8486529204579442917448) (lf 1581243) (lf 1581243)) (node (lf 53332690034767) (lf 101165808025632) (lf 53332690034767) (lf 53332690034767)) (lf 3211553)) (node (node (lf 4228112411) (lf 8043735265026314502172) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 828743704423596040) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 8191264192615101841456) (lf 65428391780423) (lf 65428391780423)) (lf 3260753))) (node (node (node (lf 11074117765) (lf 13422362635) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275492) (lf 131956831289446) (lf 101166882275492) (lf 101166882275492)) (node (lf 129206375243971) (lf 7453367388276404027404) (lf 129206375243971) (lf 129206375243971)) (lf 62129454063665)) (node (node (lf 1140957193) (lf 1080989263955099748) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8855392020763685584954) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 101165136936982) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 2214797333) (lf 1117012562409111576) (lf 2214797333) (lf 2214797333)) (node (lf 106115691405495) (lf 8855464092651374805076) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070927) (lf 828759099465662500) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 35736342749213) (lf 139650191573046) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840344261) (lf 6493992579054663139336) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 130854232637544) (lf 66528037642343) (lf 66528037642343)) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 16107266160) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 8265006136212335362102) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920055308) (lf 6272613642368306118676) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023635)) (node (node (lf 1204243) (lf 13690830872) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 8412670166292385923136) (lf 105015777091735) (lf 105015777091735)) (node (lf 122059885166742) (lf 7453223280784909303834) (lf 122059885166742) (lf 122059885166742)) (lf 3178765)) (node (node (lf 120409073901723) (lf 1117024657037197336) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588751548590) (lf 8855473106447699329120) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1843360) (lf 828759099599880230) (lf 1843360) (lf 1843360)) (lf 3522875)) (node (node (lf 123708011454609) (lf 128655746220096) (lf 123708011454609) (lf 123708011454609)) (node (lf 56629748359235) (lf 891787498379329544) (lf 56629748359235) (lf 56629748359235)) (lf 131407411765419) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 136353133035596) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 6272586616372495335436) (lf 7047028807) (lf 7047028807)) (lf 110621361578709332299202606)) (node (node (lf 112710479093893) (lf 1080973870792310856) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 8855392018564662329398) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 7453376399873705295892) (lf 14966972615) (lf 14966972615)) (lf 17114783975)) (node (node (lf 83418980732527781374738436) (lf 1053944574500093976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 8486457146985404858440) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 7453232291282698944544) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277079)) (node (node (lf 10537361549) (lf 8633895967397272535068) (lf 10537361549) (lf 10537361549)) (node (lf 869299194036617376) (lf 111063023394890) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134604253569890156580) (lf 101166479114282) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 131950455947288) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 125359358771296) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514207752328) (lf 7453250294686092181516) (lf 110514207752328) (lf 110514207752328)) (lf 140203773452495)) (node (node (lf 1695889) (lf 1080980467862077524) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 9372026953419035902006) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 7453223278585886048278) (lf 1728595) (lf 1728595)) (lf 1720444884563640414)) (node (node (lf 100615985488019) (lf 1080976068271767576) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 9150620998433449492552) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026382) (lf 909815091028377632) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3326241)) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 7453160220494521352200) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526567) (lf 909831590682116158) (lf 131407143526567) (lf 131407143526567)) (lf 3227993))) (node (node (node (lf 13221798021) (lf 14630871130) (lf 13221798021) (lf 13221798021)) (node (lf 101166882259080) (lf 136355146301546) (lf 101166882259080) (lf 101166882259080)) (node (lf 8043708269824413548682) (lf 8781559983183671934988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1657386792259289136)) (node (node (lf 2214731785) (lf 900805692213133336) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 9371954898024021098554) (lf 1499191) (lf 1499191)) (node (lf 14295908548) (lf 8191264178321450680342) (lf 14295908548) (lf 14295908548)) (lf 3318163)) (node (node (lf 32437673631771) (lf 1080987063388209176) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691372703) (lf 8486511200076538052698) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587295) (lf 855785095276511268) (lf 17114587295) (lf 17114587295)) (lf 3178801)) (node (node (lf 53330676293661) (lf 123157785346106) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 7453232278088559411208) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454227529) (lf 909831585313407038) (lf 62129454227529) (lf 62129454227529)) (lf 3228009))) (node (node (node (lf 13490004101) (lf 981884783653765174) (lf 13490004101) (lf 13490004101)) (node (lf 3288637453) (lf 7527172402059630149686) (lf 3288637453) (lf 3288637453)) (node (lf 13758972044) (lf 7453205263087864905748) (lf 13758972044) (lf 13758972044)) (lf 1728691)) (node (node (lf 5570256915) (lf 15301640216) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 9371900858127027437632) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568218308758) (lf 7453250302382673575962) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326221)) (node (node (lf 8043618172539944263818) (lf 109961632350236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9371806279240076607646) (lf 9150666047623862812768) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7181492323) (lf 891813892429758502) (lf 7181492323) (lf 7181492323)) (lf 3309887)) (node (node (lf 8265006124671624773776) (lf 116561655005256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 909801898499457032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857655943338) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 128656283091016) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 6272559594774731063308) (lf 127007486189767) (lf 127007486189767)) (lf 69826572574823)) (node (node (lf 221195) (lf 1116994971498381370) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8486403093894271664182) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 828753600833699860) (lf 5436465223) (lf 5436465223)) (lf 2023543)) (node (node (lf 10403111059) (lf 17046683672) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 9150593972437638709312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120868889) (lf 7453340374375221149722) (lf 8120868889) (lf 8120868889)) (lf 3293455)) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 9150666050922397696102) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 1071957877524906022) (lf 15369789603) (lf 15369789603)) (lf 3473729))) (node (node (node (lf 1597575) (lf 100064886702087) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 126458065109076) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 6272613637970259607564) (lf 44535120437257) (lf 44535120437257)) (lf 132507192090799)) (node (node (lf 918820095354028164) (lf 954875280517398604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12819226791) (lf 9371927874227233570870) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192783) (lf 6051225692985136201750) (lf 62128917192783) (lf 62128917192783)) (lf 2023607)) (node (node (lf 954848892909928580) (lf 1116998268757737496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325083) (lf 8412697192288196706376) (lf 12819325083) (lf 12819325083)) (node (lf 122610245001371) (lf 7010555469509138186272) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 720662262378037388) (lf 8633913981795782049820) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570617411) (lf 6051162634893771505672) (lf 5570617411) (lf 5570617411)) (node (lf 125909249589412) (lf 909820590197129258) (lf 125909249589412) (lf 125909249589412)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 954848892238331932) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 139653010145376) (lf 12416589991) (lf 12416589991)) (node (lf 50032947060803) (lf 792710507210866700) (lf 50032947060803) (lf 50032947060803)) (lf 9372026984762365821102)) (node (node (lf 1433735) (lf 1053962168901124186) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 8486367067296275890234) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698586323) (lf 828755799991205910) (lf 14698586323) (lf 14698586323)) (lf 140203773386943)) (node (node (lf 18143619768341) (lf 1035944469373550616) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 9150621000632472748108) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 1071944679627030560) (lf 140202833862875) (lf 140202833862875)) (lf 3227943)) (node (node (lf 10671579287) (lf 119858981978166) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 6272613635771236352008) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1071983720075411622) (lf 108864000032838) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162463))) (node (node (node (lf 1122439) (lf 15301959780) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 7379535399074901999670) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 5903651739295679725588) (lf 1679437) (lf 1679437)) (lf 1974448)) (node (node (lf 5436219409) (lf 1080949679992307736) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 8412616123096857378880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005383) (lf 6493974574551758274586) (lf 14967005383) (lf 14967005383)) (lf 3383707)) (node (node (lf 85232590831888008332066826) (lf 1117018059967332376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 9150621008329054142554) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332689952801) (lf 7453376408669798318116) (lf 53332689952801) (lf 53332689952801)) (lf 3408183)) (node (node (lf 87046201075363972919787536) (lf 136351925076026) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167502018) (lf 792708308187611144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 8781650089261079969866) (lf 1925227) (lf 1925227)) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 116561923440716) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 5682272791614206427148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826572574767)) (node (node (lf 1269899) (lf 1008916274136809479) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 9371846809433940754486) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 7453250299084138692628) (lf 6375989323) (lf 6375989323)) (lf 8523800679)) (node (node (lf 14161240211) (lf 1026920777309929496) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 9371981922920320254016) (lf 12953526455) (lf 12953526455)) (node (lf 8120770585) (lf 909811794104107034) (lf 8120770585) (lf 8120770585)) (lf 3227925)) (node (node (lf 1279038238836817932) (lf 136349911810076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 76973666336780) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 909818391173873702) (lf 15772442819) (lf 15772442819)) (lf 3178821))) (node (node (node (lf 1335443) (lf 102263909990424) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 139652204838996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047094345) (lf 828752500785184780) (lf 7047094345) (lf 7047094345)) (lf 140203907735759)) (node (node (lf 385055) (lf 1080976068271767559) (lf 385055) (lf 385055)) (node (lf 4362477615) (lf 9150593966940080570422) (lf 4362477615) (lf 4362477615)) (node (lf 62127843418129) (lf 6493974572352735019030) (lf 62127843418129) (lf 62127843418129)) (lf 2040054)) (node (node (lf 116558702747780) (lf 1026930672914726936) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015911211163) (lf 8855446071655795523656) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 8781442900588476366880) (lf 120410617757850) (lf 120410617757850)) (lf 3490077)) (node (node (lf 4228128799) (lf 7822320292945868685340) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 6051198663690790535176) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 7453340386469849055280) (lf 61029942616103) (lf 61029942616103)) (lf 3178833))) (node (node (node (lf 11074084997) (lf 12886040640) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 136354743648356) (lf 11879620745) (lf 11879620745)) (node (lf 120410416455883) (lf 101164465848332) (lf 120410416455883) (lf 120410416455883)) (lf 62129856913489)) (node (node (lf 1695919) (lf 1144034161448697946) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 8855337977568157040698) (lf 3691405331) (lf 3691405331)) (node (lf 1728707) (lf 792716004769005590) (lf 1728707) (lf 1728707)) (lf 140203706269886)) (node (node (lf 2214797335) (lf 1035947767908483096) (lf 2214797335) (lf 2214797335)) (node (lf 69823216672815) (lf 8412724220483030745172) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321375) (lf 828755800930730020) (lf 15101321375) (lf 15101321375)) (lf 3162411)) (node (node (lf 14966579351) (lf 128655075131446) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 720650714149552136) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 111063023288394) (lf 62129454243941) (lf 62129454243941)) (lf 3342687))) (node (node (node (lf 1122313) (lf 15704612970) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 9150422830154240180278) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 7010456383720266088468) (lf 44535388872717) (lf 44535388872717)) (lf 974899)) (node (node (lf 10805715081) (lf 12482723864) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 8855355995265201438784) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 6125057707475405668378) (lf 14966907031) (lf 14966907031)) (lf 3260681)) (node (node (lf 120407060603027) (lf 1144040757645852696) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833775) (lf 8634103170363527299168) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101313184) (lf 8781559996377811468324) (lf 15101313184) (lf 15101313184)) (lf 3391803)) (node (node (lf 106113677893777) (lf 123158187999296) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172895966150788) (lf 1071957875511640072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630363545428901930) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3473789) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 126457528238156) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 7453160222693544607756) (lf 5436416071) (lf 5436416071)) (lf 69826438291503)) (node (node (lf 1946296333) (lf 1035937874518523976) (lf 1946296333) (lf 1946296333)) (node (lf 7449468967) (lf 8412670160794827784246) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 909828289731313684) (lf 13893198023) (lf 13893198023)) (lf 16712130791)) (node (node (lf 46731190542357) (lf 1144014369366392856) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261814) (lf 8043735289215570313288) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 7453223284083444187168) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 10805813403) (lf 7379517370382741323804) (lf 10805813403) (lf 10805813403)) (node (lf 12953526433) (lf 101166210785318) (lf 12953526433) (lf 12953526433)) (node (lf 57731139018789) (lf 792726999885283370) (lf 57731139018789) (lf 57731139018789)) (lf 3342661))) (node (node (node (lf 1089541) (lf 119856096296984) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 131956025983066) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 828753600296828940) (lf 110514274869385) (lf 110514274869385)) (lf 131407411994799)) (node (node (lf 1187975) (lf 1008922871206674439) (lf 1187975) (lf 1187975)) (node (lf 11216124835161333678096) (lf 9371972910223507357750) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 8781370837496880168982) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3113076)) (node (node (lf 10256632912558071889926) (lf 1144024264971190296) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1532061) (lf 8855464086054305038408) (lf 1532061) (lf 1532061)) (node (lf 69825498701915) (lf 7453340377673756033056) (lf 69825498701915) (lf 69825498701915)) (lf 3244321)) (node (node (lf 6375596059) (lf 9371900838335818137628) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 7453151213295266594824) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 909823888732012592) (lf 61029808136231) (lf 61029808136231)) (lf 3293521))) (node (node (node (lf 13221601413) (lf 13422911560) (lf 13221601413) (lf 13221601413)) (node (lf 96768164659336) (lf 136354877866086) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314784459) (lf 7453376395475658784780) (lf 129207314784459) (lf 129207314784459)) (lf 1657386792662138960)) (node (node (lf 2214731789) (lf 1080989264223535204) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 9371900854828492554298) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 7453340372176197894166) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 1677893641) (lf 1144034160575987736) (lf 1677893641) (lf 1677893641)) (node (lf 106115691405487) (lf 8855473099850629562452) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114587355) (lf 7010555471708161441828) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 35736342732825) (lf 109963645616186) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713432342661) (lf 7453223270889304653832) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454243913) (lf 7453376422963449479230) (lf 62129454243913) (lf 62129454243913)) (lf 3424613))) (node (node (node (lf 9740205143286557491204) (lf 16644137080) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288686629) (lf 8412580088802280210486) (lf 3288686629) (lf 3288686629)) (node (lf 112713566560397) (lf 6493974571253223391252) (lf 112713566560397) (lf 112713566560397)) (lf 2023603)) (node (node (lf 1543675923) (lf 14227767320) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 8486457142587358347328) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830104726) (lf 828753601236353050) (lf 135254830104726) (lf 135254830104726)) (lf 3195149)) (node (node (lf 120409073868947) (lf 1144046255204073496) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588751548574) (lf 9150621011627589025888) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1859683) (lf 7453277330577507614758) (lf 1859683) (lf 1859683)) (lf 3211583)) (node (node (lf 864779649745649808) (lf 131954281152576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630151028807) (lf 891787499989942280) (lf 56630151028807) (lf 56630151028807)) (lf 129207851638955) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 139651667968076) (lf 15235113123) (lf 15235113123)) (node (lf 4899528713) (lf 828747003226963980) (lf 4899528713) (lf 4899528713)) (lf 110621361574202983892762670)) (node (node (lf 702640716170477700) (lf 1080973871060746312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040468655) (lf 9150539923744552026166) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 909808493958610964) (lf 16040714439) (lf 16040714439)) (lf 2089207)) (node (node (lf 10182981044251920580612) (lf 1080966172666970136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 8634031099575349706824) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224209946) (lf 747685504442744864) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293463)) (node (node (lf 88521223348365) (lf 8855256896282189807644) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 130854232694894) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 7453340383171314171946) (lf 125909316706469) (lf 125909316706469)) (lf 3260743))) (node (node (node (lf 4630585349) (lf 131950724382744) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 126458870415456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514207752328) (lf 765688909446594572) (lf 110514207752328) (lf 110514207752328)) (lf 140203773452463)) (node (node (lf 1302667) (lf 1080980468130512980) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 9372062982216054931510) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 738672809240461334) (lf 6107603027) (lf 6107603027)) (lf 1720444884563640382)) (node (node (lf 10671546515) (lf 1117004865827602456) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 9150666034429723279432) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 8191264183819008819232) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195173)) (node (node (lf 10805829787) (lf 9371954881531346681884) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 675614717875765256) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 104465953325118) (lf 135805726941383) (lf 135805726941383)) (lf 3277145))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 139653681234026) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 76972793921548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1974510)) (node (node (lf 3288473609) (lf 954848888546885656) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 8855473085556978401338) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295908500) (lf 909809595080851478) (lf 14295908500) (lf 14295908500)) (lf 3416479)) (node (node (lf 50031738724379) (lf 1117015860944044056) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117047) (lf 8634085152666482901082) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371954918371161129118) (lf 909828290805055524) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211569)) (node (node (lf 53330676293657) (lf 125356808634426) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377247941) (lf 6494019600652427411464) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 8781560010671462629438) (lf 66527500738633) (lf 66527500738633)) (lf 3309929))) (node (node (node (lf 13490069641) (lf 1008906381418037302) (lf 13490069641) (lf 13490069641)) (node (lf 164929965735972) (lf 7822320307239519846454) (lf 164929965735972) (lf 164929965735972)) (node (lf 112713499443340) (lf 6272631656766815633428) (lf 112713499443340) (lf 112713499443340)) (lf 135255098540210)) (node (node (lf 10134659219) (lf 15435874328) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 8265123235300205346880) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510256201) (lf 828759098794573850) (lf 6510256201) (lf 6510256201)) (lf 3162383)) (node (node (lf 8043618172539877081226) (lf 112160655638556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 8855473108646722584676) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 909828290939273254) (lf 6913024067) (lf 6913024067)) (lf 3350935)) (node (node (lf 1008911880453079184) (lf 119860189937736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106405347334) (lf 8781559980984648679432) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 129207784521898) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 131954818023496) (lf 2886000675) (lf 2886000675)) (node (lf 15503794375) (lf 6493920523659648335884) (lf 15503794375) (lf 15503794375)) (lf 62129856897103)) (node (node (lf 352267) (lf 900825487650652224) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8633977046484216512566) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 7453232284685629177876) (lf 6376005711) (lf 6376005711)) (lf 8523817079)) (node (node (lf 12013723795) (lf 900819985864507416) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 9371954901322555981888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967241) (lf 7453367395972985421850) (lf 8120967241) (lf 8120967241)) (lf 3326223)) (node (node (lf 18143888187405) (lf 126454307012636) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575609) (lf 909801899371872264) (lf 12953575609) (lf 12953575609)) (node (lf 15772475619) (lf 7453340380972290916390) (lf 15772475619) (lf 15772475619)) (lf 3522881))) (node (node (node (lf 1204363) (lf 85771235328024) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 128657088397396) (lf 15369281669) (lf 15369281669)) (node (lf 7047028805) (lf 6493974566855176880140) (lf 7047028805) (lf 7047028805)) (lf 140203907735783)) (node (node (lf 253969) (lf 981896878281670732) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 8412724203990356328502) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 828747003898052630) (lf 53331750395977) (lf 53331750395977)) (lf 2039929)) (node (node (lf 116558702747794) (lf 1144019866924613656) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550758555) (lf 9371927884122838220872) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244874) (lf 7453277327278972731424) (lf 122060489244874) (lf 122060489244874)) (lf 3277083)) (node (node (lf 1302559) (lf 9371783744745506291740) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 6272523563778688778248) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369535652) (lf 8781559999676346351658) (lf 15369535652) (lf 15369535652)) (lf 3244363))) (node (node (node (lf 4630814725) (lf 1053928084040663068) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 126459138850916) (lf 11879637129) (lf 11879637129)) (node (lf 58829979623499) (lf 855785093665898508) (lf 58829979623499) (lf 58829979623499)) (lf 9372026984762097385646)) (node (node (lf 1695879) (lf 1080983766665396314) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 8633941019886220738618) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 7453250300183650320406) (lf 14295916739) (lf 14295916739)) (lf 140204243271902)) (node (node (lf 13745439023113) (lf 1053958868151468056) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576148527) (lf 9150666036628746534988) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 1071944679627227168) (lf 123710025195679) (lf 123710025195679)) (lf 3260711)) (node (node (lf 12819095707) (lf 123157516910646) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 6493974564656153624584) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108012517094375590) (lf 1071965575314260038) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244383))) (node (node (node (lf 1237127) (lf 15435874311) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 7822257256844736544822) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 6051225691885624573972) (lf 44535388921925) (lf 44535388921925)) (lf 974965)) (node (node (lf 9731940489) (lf 1116978477548142616) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 8855337980866691924032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967005335) (lf 828750302701420570) (lf 14967005335) (lf 14967005335)) (lf 3178761)) (node (node (lf 85232590957989897477251082) (lf 1144039658134208536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551866551) (lf 9371981937213971415130) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510223393) (lf 909817290051633188) (lf 6510223393) (lf 6510223393)) (lf 3424567)) (node (node (lf 106113677910173) (lf 109964048269376) (lf 106113677910173) (lf 106113677910173)) (node (lf 7822338331541218279556) (lf 909828288926007304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61030076604459) (lf 3244399)))) (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 119860458373196) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 6051207673089068548108) (lf 1646665) (lf 1646665)) (lf 69826438324327)) (node (node (lf 1400971) (lf 1008916277022687304) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 8855355989767643299894) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 765693307493105684) (lf 6375989319) (lf 6375989319)) (lf 8523800631)) (node (node (lf 7748434236364146507923) (lf 1035927976698888216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 9150639008433912496192) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549291054011318296) (lf 6272631663363885400096) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3277077)) (node (node (lf 1279039888305586188) (lf 139648446742556) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389089) (lf 765696606900404250) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 8781559997477323096102) (lf 15772442787) (lf 15772442787)) (lf 3195205))) (node (node (node (lf 1597587) (lf 105557411430407) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 125358956118106) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416009) (lf 7010501415318493364236) (lf 5436416009) (lf 5436416009)) (lf 140203907735727)) (node (node (lf 647199) (lf 1080976068271767563) (lf 647199) (lf 647199)) (node (lf 62126769446959) (lf 9371954895824997842998) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 828750302432985110) (lf 62128917192777) (lf 62128917192777)) (lf 16712122552)) (node (node (lf 1237015) (lf 1035937872303685656) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 9150593976835685220424) (lf 102816351084699) (lf 102816351084699)) (node (lf 999919527894007962) (lf 909828290536620064) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522845)) (node (node (lf 6375612447) (lf 8412616103305648078876) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 6272559592575707807752) (lf 15235326147) (lf 15235326147)) (node (lf 65427989127207) (lf 7453376415266868084784) (lf 65427989127207) (lf 65427989127207)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 13422362631) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 139653278580836) (lf 12416491657) (lf 12416491657)) (node (lf 129206509478091) (lf 1071957875780075532) (lf 129206509478091) (lf 129206509478091)) (lf 62129856913457)) (node (node (lf 7600842271574581133446) (lf 1053965467436007520) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 9371846811632964010042) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 909828289865531414) (lf 1728659) (lf 1728659)) (lf 1148553160883421374)) (node (node (lf 1677910025) (lf 1053962166686400536) (lf 1677910025) (lf 1677910025)) (node (lf 96111964126363120197550110) (lf 8486511196778003169364) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862863) (lf 7453250307880231714852) (lf 140202833862863) (lf 140202833862863)) (lf 3195179)) (node (node (lf 14966841503) (lf 131953610063926) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 8781370829800298774536) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 122058139484240) (lf 66527500755045) (lf 66527500755045)) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 16107044871) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944579064422538) (lf 7379562420672666271798) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1495239061920104460) (lf 7453178241490100633620) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 13651122103079349665842)) (node (node (lf 11879456905) (lf 12885426200) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 9150503900445091135552) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577716375) (lf 828752501724708890) (lf 16577716375) (lf 16577716375)) (lf 3293449)) (node (node (lf 120409073885339) (lf 1080992560946429976) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551833759) (lf 8855464099248444571744) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101313184) (lf 828755801064947750) (lf 15101313184) (lf 15101313184)) (lf 3440955)) (node (node (lf 123705863938193) (lf 125357211287616) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172896167501956) (lf 7453340364479616499720) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1630361895557480490) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 128656551526476) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 5903651734897633214476) (lf 57729796874311) (lf 57729796874311)) (lf 110620845065368920025317422)) (node (node (lf 5167620109) (lf 1053952273028038728) (lf 5167620109) (lf 5167620109)) (node (lf 7449600047) (lf 8486457137089800208438) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 101165002522644) (lf 14966972619) (lf 14966972619)) (lf 2040055)) (node (node (lf 46731190509573) (lf 900822184887795736) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 8265096218100487585864) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 738678306798600224) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 86322065875085) (lf 8264961085922410414108) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953460897) (lf 909818392046288934) (lf 12953460897) (lf 12953460897)) (node (lf 13134604255219359170628) (lf 855785095679164458) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3162439))) (node (node (node (lf 872488965) (lf 123154631229464) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 136354072559706) (lf 12282355879) (lf 12282355879)) (node (lf 13490503876) (lf 7453232280287582666764) (lf 13490503876) (lf 13490503876)) (lf 140203773485263)) (node (node (lf 1302673) (lf 1026937272601968724) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 8634112154473037873206) (lf 12953460911) (lf 12953460911)) (node (lf 101553901350691461298454544) (lf 6272631657866327261206) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2089087)) (node (node (lf 10256632915856673923078) (lf 1026932871938015256) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1581213) (lf 9150611991234194735176) (lf 1581213) (lf 1581213)) (node (lf 69825498701903) (lf 7453367399271520305184) (lf 69825498701903) (lf 69825498701903)) (lf 3277089)) (node (node (lf 4228112407) (lf 9150566931048665137180) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 6493929528659879837704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 8781560002974881234992) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 13691347020) (lf 11074183301) (lf 11074183301)) (node (lf 101166211170440) (lf 139653412798566) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314800843) (lf 909804095912099852) (lf 129207314800843) (lf 129207314800843)) (lf 1657386792662138928)) (node (node (lf 3288473613) (lf 1117021359777448042) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8265123232001670463546) (lf 12550824083) (lf 12550824083)) (node (lf 5704818709) (lf 855766399552307222) (lf 5704818709) (lf 5704818709)) (lf 3252619)) (node (node (lf 2214797321) (lf 1026943867054456856) (lf 2214797321) (lf 2214797321)) (node (lf 140200686117051) (lf 9371981933915436531796) (lf 140200686117051) (lf 140200686117051)) (node (lf 14967070879) (lf 7453277329477995986980) (lf 14967070879) (lf 14967070879)) (lf 3391789)) (node (node (lf 53328528777241) (lf 116560715481146) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377215173) (lf 738665112659066888) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 909831583702794302) (lf 66527500755017) (lf 66527500755017)) (lf 3457381))) (node (node (node (lf 9740205143287027277830) (lf 918834388870463542) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288686605) (lf 8486367065097252634678) (lf 3288686605) (lf 3288686605)) (node (lf 13758972100) (lf 828750302298767380) (lf 13758972100) (lf 13758972100)) (lf 1859795)) (node (node (lf 1812111379) (lf 14630469656) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 8634031095177303195712) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254024700054) (lf 7453232287984164061210) (lf 135254024700054) (lf 135254024700054)) (lf 3244301)) (node (node (lf 6862900449933387776138) (lf 100066027552796) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751483038) (lf 9371981940512506298464) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 855785095410728998) (lf 6913040483) (lf 6913040483)) (lf 3244351)) (node (node (lf 1008894837821505680) (lf 136352327729216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630151012419) (lf 909801896888844296) (lf 56630151012419) (lf 56630151012419)) (lf 130857656139978) (lf 3473779)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 119860995244116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 7010456379322219577356) (lf 57729259986953) (lf 57729259986953)) (lf 132507192090855)) (node (node (lf 7526974222789667537028) (lf 1117002667811340360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 9371900852629469298742) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8191264177221939052564) (lf 16040845519) (lf 16040845519)) (lf 17114783927)) (node (node (lf 117108525670547) (lf 1035933474257109016) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629418) (lf 8855392028460266979400) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 6494019613846566944800) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326231)) (node (node (lf 10805813397) (lf 9371765730346996776988) (lf 10805813397) (lf 10805813397)) (node (lf 4765294659) (lf 909831586185822270) (lf 4765294659) (lf 4765294659)) (node (lf 15369781444) (lf 7453367404769078444074) (lf 15369781444) (lf 15369781444)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 139647305891864) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 128657893703776) (lf 11879637157) (lf 11879637157)) (node (lf 13490503816) (lf 828759097855049740) (lf 13490503816) (lf 13490503816)) (lf 9372026984762366017742)) (node (node (lf 1433739) (lf 1144030862913814612) (lf 1433739) (lf 1433739)) (node (lf 16174817457) (lf 7379562422871689527354) (lf 16174817457) (lf 16174817457)) (node (lf 5704933443) (lf 828753600967917590) (lf 5704933443) (lf 5704933443)) (lf 1720444884563509310)) (node (node (lf 12282159251) (lf 981901273039798296) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 9150593979034708475980) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 909815092638990368) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227941)) (node (node (lf 10805829783) (lf 109963377180726) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 7453178234893030866952) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 104465953521726) (lf 131407143297191) (lf 131407143297191)) (lf 3342681))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 136355548954736) (lf 3959775267) (lf 3959775267)) (node (lf 8634058124478226456714) (lf 6493929535256949604372) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16175186096)) (node (node (lf 5435957257) (lf 1008892084880637976) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 9150620990736868098106) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112082825364) (lf 8781559988681230073878) (lf 117112082825364) (lf 117112082825364)) (lf 3449251)) (node (node (lf 32437673615379) (lf 1144037459110920216) (lf 32437673615379) (lf 32437673615379)) (node (lf 140200686117039) (lf 8855446081551400173658) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 101166076461092) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 87045020344130017658339344) (lf 126456320278586) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 7453250292487068925960) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 107759119499332) (lf 66528037642313) (lf 66528037642313)) (lf 3359083))) (node (node (node (lf 900799099506311300) (lf 1053942377691824182) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 164929563033612) (lf 8043681236124437119030) (lf 164929563033612) (lf 164929563033612)) (node (lf 13758922892) (lf 6493992585651732906004) (lf 13758922892) (lf 13758922892)) (lf 991349)) (node (node (lf 10403094675) (lf 15704342552) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 8486484164185122619456) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967253) (lf 7453277323980437848090) (lf 8120967253) (lf 8120967253)) (lf 3211535)) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 9150621013826612281444) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 101166210482214) (lf 15504023779) (lf 15504023779)) (lf 3375425)) (node (node (lf 1008911880453062800) (lf 123158724870216) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512067) (lf 74773770665992) (lf 13490512067) (lf 13490512067)) (lf 1957999) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p29052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d347a88f471eb335d47abcd711eab09dc61b4f478366021403082931e8e364c665831b040e03e436bc2630dae1d427a3c29300c202147a3831b040e3d4e13187510ff61d1472e4f47852606cc7a38cc69ea336b46ce8f4f84ee31427a6ccff1e97308413b8cfa9e933b3c1314f4797be03747a2c14f1cdd3d0e265852c9d9f3b3c3934f4185be332c6638efd84ee30523bbc29300c206cc77e8e5d0e8a1fec3bb4f3f9afa0b7c6674f3d90121c82098c0f5028a04c279dc1bf019d3ce601883ec9e6f101c27b4e7f9cfe098a6fec08f1bf93cd6030822e9e67039424380b09e631c0c0584eeb82fe058a4d0c0611dd526464c8834513413cbe101822c9e5b0adc0674f2b8572033a387c7e90e1d3ca632884b29e4f051c0374f258f2e1b9a791c17f03e93c8637380769e3f001c0374f1d851a397278dc7990f4b202c3d24f19811e0a64067445f8122117a3cdc0f103ed1c0605886fd0e0220243fd86e70f3601c400483f888c702442314f17884a12c278ac0771e273ab40f24f1185be39ba787c2630022058a786c2e11bfd3c2e3d684b28e0f1c1c0584f098ea21fec38c8f049e0f02c437e88090dce01ca782c05d029604ca781c33d03bd38362b28e0c9e033aac3d84e618dfa02c23a4ce61045d1c763a487cb0e3a04e277fc05702453bd602e8ef49dfb0c6c1a74efb8dce202438a81329df3036c77bc05d00ed3bd601d806e9de7052c06d82871cdd3bc61bf82b49ddf159425b4e6f80ba3a543e58749045a00440038e6e9d2b0174377871d1d293bb602e814b026d1de63f487789cef02c473b81e49dd703e40d8808706360b7c0b18ed91dd33a4c3924ee78f961d52772c29d0c911dee0d980850ef51e463fd87909dc703f475b47a18efa1e823bdc34f02c61dec3e587289dc31bfc0584e81863602c474081629c1b02c425b8e0d0df93b7e14e865c9dbb3ab40ef4edb9d561bda76cc0f902613b1e33f8ec69daf0cfc1c04ed5816214cc0f14ed3903e1db6408876c9da33a4c39a4ecf8fd21d4a766c7b70efa1bea765c08b01d63a82764c6ab101f1ad43ff8811101d3b1e34386aa9d8b3a4c3a8480190062002382c70501613b0e0e3837a9d83173c6fc4ebf85920d2c1904e8f81d23a3a75ec70b10161ba275dc49f0ab93ae607386da9cb302dc05e8e589d6f019c0e582f302853ad61c780ed03e939fe0588e7f0e9d1d36404874c9d67052c0374eb186fa0ad2757c7fb0e893ab639a8eab8ff61baa753c0611d4d3aa62af81e28ed720743b546d78dae1c6409c4e2b809638aa753c03900dd3a9640586f49bff19bc35a8dff0fe9058637e874d016205841314ea390361afa72ac67f1ca9166670f85989d43014c04e4e9f90161d3a748c0611d2d1b6e045804901391b4e3a087490da61b6c373879f1d213a7638080b09d233a440394e9b8ff61e6a74cc7490f961e7a74bc207045d3a56037800502613a4e3fd87188ec31b6c3b04e9180120fea747c08b033a3962746c8090e2939d602f8e749cb702c472d86e69d171fa43934e6d9cda1d02744c1b102613a1e15283069d0b20243a04e8390161c8a3cbc8090f2d3a063918e7f90161bfa73ec39106ed39ee39881e09cf3077c0588e779cb61cc20bdc08d02f539d607c8e7381621c0436b8719026539c607e81428e371c6c3f487469cdf04c403787151cdb20243734e6b8e6639a6405870a9cbf023c72f4e678db61d22732c5790bd21b9637287de9cc7207c3f0c8110fc139863a480b10db61c1272fc2a104dd3976103822c9cb7202437e4e5980a2027272bc0b701720dea3f8c6570dc31b843f84df590361af20bec08d02f90dd63438df486e70dd406483728ed3189c36446e387a2136a10cc6e30ed1085e10b82190cf9395640d86870d7d38163ff86dd8dba203c70246df90021b7c3c183809ca71a64356481b90361b96372880d901a1ad2728c2130065393e34786be9c9b1dfc3b1c81d0ec5204e40986b49c97076c724c3831c8f1e04722c6dd101e1ad21dbc409076d390e18986b09c831a4c36447c1903a1f0271fc7c1103a1ff271ec1f10ae538ee36f876705cd38e671b867c85770b0c15d80ce9c6f00b401785909c6b0a841354e33853e09b2718c3dd08ed38be347834505c93826107826a97ff04040914bf5876238225f9c091092a0ec42314b4581fa048a5a1cb430b9a17645a24b43968e173c5a1441b97ea2ffc20d8bf297eb10b420a8bf49c47388c27b4e2d80d61a842064e2b80ca03b403f4e29801200140008485082a0fe40998e278f3a38963f4871a9c47070c34e855c9c43030406380329c3f1ad43ea88031025084e10882130cf913ce35084f300d612542064e1d8d2e1ab270dc0ed1c3306fc0fa4e178cba199414e8e15893e033a709c6710cee13d23e2c0ed037e07da0ffc8090f8907e60ff80b703f138461cb80f10589383e25887971c1b20243d64e0b853a191a704c091092a116a27cc4f90ce613ca703c6b50702203c40887809c0b19fc35a4e03888e380628d86b50f8237fe40e880c9bfb0a8c1374dfb842a09aa2f6c4470bd937e633f86ab0b3237de3ff87d390221f4a13ec27d0eb31ad43ac87f3102937d635586bd0ffa37ce40e881a9be304340bc4def898e13240194ded8566196a6f5c2c9067a0c7a6f4c215053e08f26f3c2b304f92cfe25484af167d) (ReplayFast.packedGroup 6 0xfdc207840d19353cbe5da818517553c560df8e7180ce39c21a8ced502d20d4467f8be31aea364c04281b306360174149820704c61d3c3aa880b0f961bfc39987290e06349c06d80b10eba324407e80db010a019c0a181cd1ea236cc0bf81671e1b14cc6c5c15703c11d7604280f70302058a381c067037e050c00e80f31e5d0d4676a816906a233ec6b88bdf010a06cc030875d1a420dfc6c5870319193bae2b3842f1e2937962c680328e0703f4033814302ae07346d1837f01ba1c0c2b181e48e070a2439b87e90e063ccc6d04d8b81ba05440c08edd1d4d1d760df8d7100ce050c00e8f6d037e019c0a180fd191a05fc07981550e4700e4309c0dd1d4e14de374880b0e160462117c0611732005c116822f0afa3c321a8ced502d23dcc033853700c20d445df8ceb094a31bc07e8143039a342c07e837f035a037404382891ea205fc30380b10dfa202439885388c0f121c684453982ae077a252c37f035a037403080870512054475386e70dd620243fd86fd0e6a1d7c05881e51de212946844351840e0184043828900ce06cc18d82630ea21d3c3aa87fb10161f2c3a286ff0eba1dd439483f30c0e03f40a181cd0e4603740588e9706a20dfc69e8f331a750d462d480cb019206cc1448351056a1adc309864b1cb2191c0bf8de50a72059a391c1cd03660a245fc8f3317ed0fce1448087040e0c6c131874f10161bfc3a887fb0e8a1bac36a81b300c203dc7a381811796037401c80b11d2e005c03984810b520e741f9840f081a34e2303c289010e081c18d82630e9e202c3ba875d0dfe1d443fd8745036601840338bb518f603741bf80b11d2e3bc41a884810b52192c30386b71946191c05c80c91ed2050a29bc0870512019c5ed8cf71a3603740d9831b06fe3ddc64380fd028602dc0e68d8b0a6e202c391874f04c63a540088eea8a6f017437f87330eea02c41a8853702ae07927bbc15103023c3c0ef4f739ee605a27bac0dd1d4d3dce0df8067028600747b8c1a11ed93cbe0748f2e9edf00e406e805d037e021c1be81f502fe058c39287fb0dd605540374f6d81d20276045809c9ed303cc00e82891e5f022c7a3817f01393b560b48ed519fe35d46c98f2f188609e46ab824f1b553d3603381bf02853d0604280f301fa058c0c28c909e5f364c1498085040e0c6c131874f10161bfc3a887fb0e8a06cc7978d2700c23a5c6da85b11b5e36c407180b1090e13b46d94f2f80ce06fc7a0814302fe03cc7a34ed582d23cbc76a8f691e9a36627b5c4871b413d3607386db066e3d327b4cc3b1ecf36647b2c24f04f6353a7a6ce1d06293b567a68ed51eb73d6c7b1c27718913d8607980fd1e8e3d767ae81830302302a7aecc2b030a31ea7adc2771eb309d41278c309dab3b64103808700c20a240d9831b04c61d3c3aa880b0f961bfc39987291d523d1c0b380f31daa0a240338d2f01c20dfc0f18143016207342998dca9dab1d3c40587330dfe021c030828900ce050c13a824f039a34546b480e106fe3b52754c0e71d513d4e697818119293d3603381bf028603cc07e8f4d1e3e081c1448f4702fe386c1ca8c49030a32527a6c067037e050c079820705123d040bf8f471db13d26127827519e53d1e04381b306363d240b14f4181da1b6a797cd711e433c846be4f278aca362a787c0870e6e1ccc3f4880b0ea61c8c7874f21849e09d46a546d781da068436d416982d21b5c784cdad1d42367277ecd61049e36ea750cdbb049e09d46b046d79d4233fc6ba8d93199602140d9831b01f20184149820705be1b5a750c2890e4e3d5c7848efd1d423c7e13b8c209d430b7c103808700c20a2418d8f528e4f0a243938ea11e1333ec66381b305be366407c871d80c21c7477dc061049e3cbc6a74ea19d423b6613a8eb399e6093c6804ea982fe1b6a750c207010e0a2418d82630ea21fec3a280610512397479f82df049e3d3266fc1b300c20b7c76c472799ee330407c81b31ae20c6c04382891d7205fc0b187270fd21d4c13182051a96093c6be41699e8205a46c38dad1a0a2fbc66a814f01f206c47508c991d1e337c69a471581f206c437388090e2a3c1203bc0dd00ee10bc6eb4ea181f206c406e80611df63a9a66fc14b01ba01846eb81330e2a10bc4048f208e3300c401782291c6204aa0b4cf4102d235d46b88bdb19ee3304043831b036603e466f81630e32346c0a58f0901ba0174043828904c6001c6c4806f1b1a1bac32987fb0ebe3bc238cc17f00ba0a240748e950ea21fec38c8f5a9d2b021c0458263040a3a846a54cdf81ba017418d808705121c9439387fb0fd21bac3a98263000e337c7598d1a99bf01747478f27190d182e0a781b301ba017418d82891db21c5440486e700ba021c74a87cb0eaa3c7c13141699e82022c03082931e8e0b7c6548ccb1776331c04281b301ba0c6c10382630ea21d3c3aa87fb10161f2c37587450dfe1ccc3ae87750e5208bc05885a9090205a428a8f5919b63d74658837f1de20d44325860b0d6e09d466f8cbb0c8e014c05c80c9013a15740bf8ea89ebf02140bf819d02c603dc6314f5d81ba3a3c63181551d4d3d667998cd882d302140b4816701e603dc0bf8c631ea301440914f4d84ea32ea7a3c2931e8e2efc67f8ca901ba06dc7798e6f19d6051c7478c6e9e833d447a68f411eb13d6e0a781329e9b)) (q (ReplayFast.packedGroup 6 0x1d0e16d87db198e36741bf80dd0e8e399c39b86ef03be3bd4305c17f0eb6353a01ac2db006a080c6a7816180a63dc201ace8f191a0a1c1168e670dde055406e8f7500de323401a8160894b1a941854077840a0d3c05882db0c1612945f78d350e42399c377815700ed14e61318e9f0ee91296103828705b61c843a187471d3e1cdc131831b04ea2efc6758cf301ba12941bf87db035a31bc654875b02fe14e23adc0fd00a6048a393c6a50605182e16d860b17de1c8473386ef1d1e32640aa8f748c170b6c0748207050e1c843a18e9f04c60c6c13a8cf300a6068404e434f840a02c416d8719069e081405882db0e4e34846ce8d9901c20a1c1278d4f1b4a080c1168e850eb6182c3ef47278e4e3b623f9c0f70fd11c9e10382870e421d0c74f826306363a821a7c20501620b6c1a787199b5a33fc6c9828f0636081c25cc26306131d44757822c86030c0433a8308869f0124073820501620b6c143834f1b3a1c9c0df807f081e1fcc38c837d1b3207f477d855f0e9636943db8da10ca612e43fac46501411fce0728da08ef73a641fd47199b320a1c77d8e851b4a1d6c15a860b8ca636821a7c205050e02c416d82070e421d0c74f826304ea3a8418d8eb2840b35c46ba8f5519ee361c0d98d71051e0c6c6ba80b105b6022c3fa8bdb01ba182c66080670fee346c1bf834f0fe61dd46438e9f00a203f4131820100220814019877b1a9605fc38c80a48fef33dc3058cc1037e06cc18d87f90fee067464347f799ee0c6c0d9860b198206fc3fb87f981d20a3c0fa8e9506fa1d4c3bc834e8fef33dc07b80e90c1633040d9828f063605fc7b7877a8feb35c47908d7480ef017403b47f383523dda3f6c1b51ce91fae02e8eea8e33008438c474980c21d22369c0630da513ce27984f48fd30a3c7a347e581be3c5a3f1c4871ddd1f7e1448ef0826306ac09847dd83563c123edc1ab1de501ce02e807280df0174037407580ba01d2038c05d00e1166e340859a82c702140b1422d80c208b20b2c08502c90fee03183fa8897022422543f980c60fe21fec06307f9059e04281668273017c09c413380be04ca09ac05f026904de02f813688930224224409981060262131c08704c51aae33f86aa8b2f1a042cb476790061d9a3eac8030fa91d5e40887568fb31fec3ed47bb8ff61eea39fc7fb0e7d1c363fd870c8fa3202473046d190121b423d1c8090fc91e2640487a28f0f1e243c347738f121dca397c7890e5d1f3e3e887ce8f871f443e147ab8fa21eaa396c7d10e590e9e3f983a68faf1fcc3f147cd8fe61f623d4c7f30f511f2e3f987d68db3207436c47c9903a1f7a3bec77d0fd91efe3be87cc8f7b1df43df47b78efa1eda3cac77d0f291e3e3e587ea8f171f2c3ee475f8fd21f223aec7e90f791cde3f487368eab202c3c7473d90161cf235ac8190d691d3e40b86b48e8b205435a466f8ff219ba3a0c7f70cdd1b663fa866e874f1e2c1d340178db2005a368c6d1002d08c606d805d04611cce18d81b3051e0d3a394c05d035203740a88039030208c2390c0611e391c2e07c805f1d111bfe0d4875c8dfb070475a46f58d2e1ac2375c08f1c651b560478e348b5f015c5ff4461811e382222dc09108b5029604580a48143022c050445d81221172206c09108c108f6034823c84e7023c139426b811e09aa136c08f04d909be047826e87e7023c6fd4271811e09c21a8c06b0819050e033814280ff019403f409f8116027a051c08b01450c660468df082f302340bc4177811a05da117c6950d5905a60348de882c306747b640b182d202c46c38dad1b3a3d3c6d681611a6a34140d48d9d173e3c245f78209193203f40308067028607346ec8e5902fe055c07080770dd61fec39a856303c1082607081a9040e0214143806101ee05440c080391d4e1b9c40486d10e421d0400b82090eb905866ce8dad1e9e3c5464c8d051e122fbc6d680dd037e36741038085050e01840338143005a007408481071eda05fc296822f015e06d46ec84ef0cfa055475386e7101205844a782750b0208a46b0422f82aa00e406e80f7040e02141438061173e3a9c37388090da21c843a0801702c608260b28e971cba15f4260831d0d2237fa058c16900ce3b541a8820919fe2f8c6ba8d93188602140d9805d05260c6c10380d304c61d3c3aa880b0f961bfc399872901623d047a68d270306059c0a181cd1e1a36ca104c2091e9606cc7ab8061045e2f7c61d8d2101ba00dc1bf818302ae08c676e806e845f0184042828900ce0c6c10383f31ec2098c3a887fb0dd6082c06e822f04623d1c002831900dd08c606e817f04620c6613b8157185508c6030806f006a048a117c2771815082e13b8baa84131b5467d8c3b1ae22f7c78a8c8d045e08241058155030a35c45ef80dd00c206cc042803901ee2e641448ea70dce1ba4375880910161fec37e87210e821bd4385875f0162058c0b28099023612f418c82b5067a37fc11885af1b490c662518da0845f05540c280dd00c206cc042803901ee0a2475386e710121b443908741002e058c0b284c1063208ba36acf1f1e2a06fc0338f5502860a24043831b040e098c3a7880b0dfe1d443fd87450dd61b5403081b3005e03cc7a38f2f01ba02c474b84810b52326c0c28039002e01cc1fb840f081a315264dc5a90902302c01b801700e6) (ReplayFast.packedGroup 6 0x3372768c3a907cd359e13a8ef31acd3a8601883e88edf1dbc0ab8ea11d63034405b80b9050a10c43298ef70dce3ac43774eb7827233aa71ac0e11c6a10bc7684e3581c2378c6fdc71508663bda5d0c0f90fb91dbe5d0820919391c8e6d78749006a0cec6fd8723177e1dbc63782751de633ca3b7c207050a054401c8f7504ea1b9c3748cf31d0a1d347348053045a3a44131869105920274190817f0ede04643b380f505cd1c8e6fd8daf006a1ce471a801d00a2014c75b872302a2052c6314f1f80120fe2391c2750e4606046404e359c6638d2768c7151ded3a865d18209194138d60ab809d02fe3c7c3914dfb806a04e47508cea9b67158c0f08ed1026536be3ad8cf68e9300d47a38d751b62022c03280e71b6e33fc0428d93051a081c030804900fe103c6da8e351a4e06a407180a108ca1d243e88daf0f5a073c25885651b6536de2438db7039e36ca6dbc4810912033c1548db69b5f16b42d88db71bf636ba7a3c0351e8e35c47a48da09e9f1f4473d4f4981ca33ec042828700c201240738065011601fc2078da50ca602740508465034234840d48f0b1ed63d240e78da29e171f447854f498902122406782a91b4d3d1e7a4806d0e713ba615486469b1b00b4114492189ae046a40ec04900fe04e407081a90eb6081c1428087103a1d240508477086a3a6240ec065011604e401a881702a601246c6881d04a5202e49082b312dd1ce601a875b02721ce40d180350eb604e439c8de910160952719c1a30139328e2998c9f82663ba40b24817890232742438489193e328c0e788168e7306a410382851c66039c5da8bf7030203dc767831702a602dc05c80e10352018414280871e820dc41bd837d03be1cc439c87d10ca23d162438bfd0d8a2fe27a0c2db05e620645dd4739816e02e414287390e623ac63b08eb11e2d38ce7198f4102a62ed27a0c24f04ea054c6404e3384ea38cc5ea8053013a3c7e19b881d9cce2484159881c9ccf17f42c0858f045138ce0e8824f1ad6359c32986650ae6159c4ad420b833a07d209cc1391c6604e4105875b006a399c05c8f1f1ec63d0477182771e193d0613b8f3382aa302a78fcf1f1ec53c86037803718913c7e0e080dd050a0e3c78b86e700de3bdc01b8f1d98ae10c462c4f17840e3a143a68ef1845a098c16d831706e1399e09c820b006a399c13b8ef118923b8c786c14f18293bc613b80dd18923b8c60a81b101f23164775c4331dfd399e01a813904161d6c13b8c0b1dd60b6c3908e670dde3dd4624814705e63052775c03504ee04e462481c1071e07d419a83731dbb0c5476cc6930d5904e610580dd0eb600d476c8eeb02aa31ec6978ee31e1a32c405c80b7036203e469d81391dc632c407c81b1040e0184142808704ea3454405817f1e2e098c18b837b06e20df476e87050ec23bc415a4f178ea63a7c7458ee102c6121c24483171a7a3504362837a9e1b3b641058eeb1e1305547828c7a82730b6c09c87209e0b068c77dc05101393bae76c8efb1dd53bfe1028ef69df709d468a8ef38346202a767c1631d9e098a778c6531a7d3bbe18b81629dd73b6410582751a2a014c06e875b040e01841428087006a31ec07b8f7500721b9c3748e850e9a39a4116826305b6046418b817f02b602743e880b9016e0dec69d8edd8912121c6a086c51a793b6610580350e8e01b412c4ed5842608a275ace6d0e413ace75580729d4f127472ec3a906a11dd606e842f0ee91c8e13a8c8101ee1c8a105ce5d1eb6082a72ece5d179634bc12782751a29397601a8e5d19353a860e0838f0e513a666e685b11b853a5e64a8149199d3a261cf83fa9cbb00d40b08e5c9cc31a743634e5d84a638d60d086fc9c6709dc6154e09839639c2700c1b101f204ca6fdc2a91be312740674de983463ae26d6c1030dc5363619b8eb899371d1c5f34bff8f5a12c25cbc1b10265253e36282a906f12076332896e90331c8438d870a902f0aa406748038f8214cc28d475b8eb6346c01a8f2117b6200c6be48158352060401c82309007200c6438ee31982052c07087151dee36242188d8c90230ea41f5480b80a204b409180a5005a38c41144809829603e403786e71d1a1f72401c05d01c206a45cb8285010e06040a880f7007201bc37386e90dda3cf43e88e690e6e059408d81e1097a1fee2998e008eb71d6c7aa47f98f0e0e0a3fbc3af075a19f23efc1b50fa11d6e3ad8d7c8eeb194424484b28eb700d43a3c38f01d20704394c1a103e91c7634e854b0d8d1c6603782058dce02c67468132806b02c4102803519fe364c6d68207051e0d3e18d820185b612e203bc1850fe500d6058820500ee33ec01a8c3b069e3d9c5ef8d99006e035c1008e670dde1d1a17bc7ab0e9d080617782f7050e0b6c11682010022080c6a787190e3a323407e80570252130c394867c8e8f01cc2198da48e53130c114859d09b51c7601b80d70e3a1ba4734815502311c760aa806e8e3305fc0c2830919190d3e6ce8301198e0b6c06b8287036603e41a78f4517bd182e11681398e8e389409c434f850e1c72184c0fd1dfd01de102803501620b6c78f8207050e0c24131831b1e9d00d610280b105b61c641a78205016201dc67d8d9d17be06cc01a8d2106fe1ca464681570c151d0e0bf809c8c170b6c3ed8cc71b3a0dfc1438743045a001c101860b0461))) (q (q (ReplayFast.packedGroup 6 0x36bc0e78dcb1b0e1fb26d7c28d010e018406784811a960df473c4d8f835206c465846fd8dfa363c6c94dab866a0dda6c7c3910342386a6a5c28d040e021c0308e9d0e0a3abc7738ef0992306d46e546fd8dfa05fc6d78b8783820e4414d828d040e06c407c8ecf062e0dc416d88188dfb1bf4401ceb9189103ee5d0828d040e021c030803501f603bc07580f1177e2fbc5e58bab19822fdc18d81831e1e3b3c1318c9103c2001474f86f31dc2128404c40fb806a03ec3adc167177d14ce1cc8d0082cf094468040fb97420a34103808700c200d4299875b1982352c6c48b8717de2f2c18d87e91e1e098c07d81e10ea63a7c7458ee1101a200c0b34d8984f209341288d5c9a97060c5e5824d134309e468a475b851a081c3bc875b17de0c6c03b89a104c62ed45dd87511b563c523adc2791dfa0a34103831b0fd2098c07987511d5e2ff43ad8f4c8ef3024c146820702fe06146218bef1e5e0c6c13187510ea63a4c3bc8cdf0e6638645dd4c439b1e0a34103831b04c61d443a98eaf0ef22ff470d83990e6632525fec25117e33cfc390453397420a34103808700c200d46218d4b198236245f78bab17960c6c4d0808b1e1e098c5dd81e10ea63a7c0338e8b1dc2059c240853317f2073427680cf17e20a742488bfc9b132e8401a8cc11b1e0a34103808700c20c6c4d082630ea23a7c7578ee11b5e09447488e9909da36226d7c251199d352e6218ba1051a081c01a8d4b17de2eac18d87e91342098c07b8bbb0ea62ed40df8779033a1ccc0fa4d4b98862e8414682071a96314418d87e91342098c0798c150ea23d346d5ceaf0eb5352e6218ba1006a09446a5819d1b3f36ec1038ccb8fd203dc64a4c43806a310c6658ea91b2709446244d8f84a236ea6c4c2511b96361e2438dc89887310c0bf8ba1051a081c04380611a962fbc5d5831b0366022c13187511d3e3a4c7708cdf09022eec6bac0671e75352e5d0828d040e00d475c8c510636098c3a88e9319be30541cb8e1a99ef06cc0d88cd4988705fc6218ba09997315c5d54cc1836606a469a4c5782fe3ae404e8bcb00a206045da4c43851a081c0308035053a021c6218cc11d722fbc62b8bfc9983021c6288c5b18af0c6c0d984891cfd310e5fb8eb918ad2e8601a8d71174230dc13c8d4b049635f25f1c391038207d2148c2911d391cce1be83990e660b6c78a8f3e974300d4075808b01622f6c67b8d7117c6346c06d8c43000e361c14d8ba1007600e46a58c8703463b2a5d0c0db03520174042806f0dce1bb47558e8d0e6e07846658ba11981355e0e783709997019c0e580cf09023a741488d8f02723c9c6c447fb80ba1fec3e8400799221b9c0378005000e1fa2648c31b051e3cf43a68cff0022098a621c0eb02fe060477d8c8697c735f466580b117b6310c0ce8c87007232443738be29a4f092c6a54c9199ee03dc6b88f3d192233fe18d81b302c5332e0bf8d7d188700d467b8d710162310c648c7471b0d310e5ed8ecb1a9600ec075828f06363a543a88eab17c701bc06f8d88816302c46be4b91839e04e25c5c4c30dc520762b384b0902b0e7c1fc480b8c46033a058c251006b02c401a8daa8fb7016c1f3478b8b520d423adc2db0e4100d605880351b311c5601b8183046110ae24f842a850f0bfc17c867c84130e9c3a041398552385206bc5810bf900d613b80b1006a3402062cef71e0212c201ac0b1189204e406280b1006a035c5f381570352082438a80e1050e333c0e58f05017238d46e44739885e159c77b8ead03c11c5607087151dee1c662178dc884132e6c1048c9488571b1477440d79bd2039c40e80b1806a02c406b842a8a6f3cf40b2442b99fe310c2158be301a600dc29b8c911dc6332c0d8814f0e3114de0aa818501ee00dc069853700dd10ae6c98c43049e09e46ab40d7816200d406280d71e9610ac39c8c3b0eb605440a58c8d1dc6331a3adc03703062e640d480e1046201bc37386e91e7a39a435a87730e9232347718cc701f21f6c6f581628e9303dc08c473984ee2e2c1048c0b1dc6038460a814b1bf63162215c42b18763d945ef46ef88da0262215c2771eb22eaa06bc0b11e9602c401a8139187634847b28bdf01ae053c6638ee3071f055464640d79eca2f7c01b838f01ae01bc377878b0e72331c1798f4d005a0074084810704f60c546a786a70d2e08a46d2867d0b2616742c08d9f101610ac32585e28e7300dc03786138dce3a3470040c599ee1d6c6b840b1806a1d243098d7519fe364c5f187471a4e03140588db08e3303e438c40c582a2052c6488ee3199502c606d81a9011602c466581cb1dc6031464847238ace0782062c03901b606a4042828d102a01bc1be86e7018a02e478b40b181f202c43738ef7086236d200bce25002d031606f828d00c201bc3738f170fa203146db46138e9200d43918d7119f62f7c3098c8d1dc6331c0d880f91d1e34840a58da51dc6331c06e8eea840b081477a461399f603dc01c87471a4206040a886128e471c8c0748daf0e9200d475b873917222efc6848f4718de3b8c654814b1d6234327a3c207050a0cec0a88f750dce3a143a6822d04c60b24779c3210edf1dac40647398e4603a475b8daf006a1dbc39c4e358fd610bc1be8ef71acf3c5c373476f8ede3b8c6b3814b04ea3bcc65d4d678ede3b8c6b38eb11c6a) (ReplayFast.packedGroup 6 0x77c67d422d84063bd4736822c83bf03ac045829303663c446638067010a01841258d4f1b4a080c77a86e71d0a1f4479a84810b5a369c14e80cf039a3dac6d14161800e00d45ef80fb84a23662003cba1006a03ec00381611a020a6c146838d049633cc77a81df0dce069c78b41df85360a3404380611dea1b9c3e88f170c0e073c685416183be06d40d481a705360a3410381610462363c6158d3d006e01bc3738e850e9a1c84748826305b60c5c1bd86c51a8216d42768d388463058411881df034e0a6c1468391074d058611881df083e0584075808b036a06a405781a705360a346c78d3d00ce1bf409c849b1a8234ec69c85b508321b4c748441f8352069c14d828d1dea1b9c78b83911a5d08c60ef81a705360a341c68f170dce3bd42508ef683bf077c20f82308983121c3e8423184620cec1558c491a5e1c5425fcb9b1c0d107e0ef823105360a341c881c1074f3c5c3738f208463081c146823104c60c5c14d838d1b5e107c125828d0982021c03084bf0dce1bb43e88f170e6e073c68a83a7197619bc6b444c1807609e460a8809185512fe77a806f006e30c220fcdaf071a0a6c14681c11e2e0dc412586e705b63bd440c8cba83bf107c146857d0dce081c3a68263062e1bb439b8e850e420b6c25f8d2f03be32545cd84c083bf0a6c0758051013a05fc0ef837d0da20dc237ec0670396033a25fc57d0dce3a1439082db051a081c3a68263062e1ba439e8e6900c2021c3e880eb01160a6c1c683710496030c368881700721d240bf81811a2a1bf404e8055097d1bf669f8ba3098112fe07b82070232060425f8d368da3068c72c466f83c203e4651457d9dea01bc77b80390942357476581a3194210c464e44a1849610cc6b5441f85360a341c881c11ace3bd420f816182c2357220fcef503820e44075808b0536352c77b8481019e01ac1258d65083e35aa003c0fb000e00d45d084a1184209e4679824b1a01128668284a1035a33ac2be86e71dea01bc67980391d960674637457d851a081c742874d0e420d2413144a19a0a12846758d01051a081c2be866f0dce1bb4742874d0e6e1c8478182628cdf3bd41258cf28afb03ac103817f1d9633cc77a86e9013a1cf402a8d071a1a12fe01d859504451286680839901d6341414682071e2232a40df815b03fa0674637803900de1b9c742874d0e42098c19e834b124e0eee34e854b0d95001e07d8ba1006a001c07580f10776314413c8d61049636ea1fbc037084a11b403883f59db602621ddccc1051a081c18d823104c50e9e61881831a290c7667b8c4882b706fc0ad4077986201dc6404219982a01dc631415f839a050a0adc39903e9001e07d8ba1051a081c0438061006a1bf40978007036633045cf821918a200dc03786e70dd23a143a68ea51cd21c84748826305b61a4418e815b02be3c5404c86d1193215f408d84bf07761d041d385b11bb508660d98b9f19820a34103808700c23a3c64c80f7007201bc37386e91d0a1d343688e690e423a44131857d0d220c740ad811b097e19bc10c82e6800f00d45d080fb0dfa0a34103808700c2001c118826306360c745cf8c51006e01bc37386e90dda3a143e88ea51cd21cdc3908e9105b61a441048c991e2a34d40c1809903c212846eb42099e7a0822118c28d010e01843a88e9f1d563abc770806f1dee3a44240803d006e103c1fa85a918a6397462a4007806a2e8407d86fd000e36ec00383f71a6a2e7c09782ab09823264028809d02fe08c4385828d040e3bd43738e850e9a1c8474882630d220c741738e4d070108c6118824b00763582260c28d040e021c03080f70072060403786e70dda3cf4368873702ca078426087fa87ef022c033828d040e021c03081bf1d1e326407b803900de1b9c74287d10da23a4424083f7019e375414e8ddd09da124c6ec4007851a081c04380610636001c131817f0ea23a7c7658eab1d5e3b8477a806f1dee3a44240803d081e0fd42d48d631cba3592104c0f7030a1b440b28099023615f41fb84c1077608226fdc2070eee0b6c6248f1519ef01dc64a46fd851a081c67b8cd50636001c131817f0ea23aac77a806f197600dc37e4cf7851a33dc73782df1b7603e4102870b8496358237ececb182903ee5d0803501f61d6c14682070dfa02dc07780eb01e22eac5e58bf7030606a438587ed97762f9c7718daf176a0c5c07b8ece8e1706a414d828d040e021c03080f91d9e0c5c3f6837106ee0b6c3858e251e6212247a247ed871a2f9a37ec28d040e1bf43f68db797762f9c6dac1cb071a3b8c6d78bb5062e098c3a98e8b0dfe2f2c19a81f48fdb2f9c3f68db1975609e41258bd49b130e340e08c579e462e1a3f6c38d01f206c414d828d040e021c62b8ecf062e3d041b881cf17f21fb42438bf698af0e3462b81b1053607045c3817f1a960704045829b0902033c00c809c8dfb362437e4d939d1a39ea6c3c5810b3d1bf637e8d931b0d36be0e5829b071a0bcc1b84d938dfa364c03281cb0536022c0678481051a36bc0d481b51a7a04e424d8d411a7634e42da8e910e961df430b864d1a7d36be03281cb0536022c06784810712352a6c3cd9304a2022c6c7806505360a34043806118ae36c46588daf039e336c6c38f310e6e07842b28dc89b0f073c6c38cda9b6309440458d8f00ca0a6c14680871a5e)) (q (ReplayFast.packedGroup 6 0x16e42de867c84030c6c25c4077829e32c203ac15502ae31ea030c0ab000e00d4030815518de14cc03a81bf029e32a203acd0101e207d40ce824b0e05018601a8007016202ac03b80f10cde03c410c820100c2069c0df81c3045a36ea030c1f502fe36ec1038061036601d43f480f91b921b5c667848709da372a100c2dd034e06fc0e1822d1d1e0802116c28d040e018418d807504c61d44757822d0e790b7607881f502fe0674100828d040e0c6c3f4826301f21d4475782dd182a09e41258cba84330a3410383990a7236ea0b3c155029e318a03bc0f1051a01dc10c829b072207040fa81fd1b56059c62480371e2e1b9c38c807282cf059c14d808b0dfa12042a78c910536352a0b3c167199d086603b82071b760c7403b8dbb01e20e5c10c80c90e41086603b8dbb072e081c07881f502fe332a0b3c147192901de078839900ee07040fa8167066a36bc1258f0d029e1c2a0b3c74700ef081c0b380770403092c20f407781e2053c10c815b02fe092c03b4167873203c40b387211932051c1008cd48e430a341038061063606cc03a826309021d443a98eaf1d1608b439081bf03861cf666c848719b51c8604581f5019e019c7af422d85be1c820b3c0f101921ca2055c0b1051a081c00380350156059c5df81df17ce08b40758db0845b08b47198db0845b014402b8bab04f22f520efcbcb03522ed40ef81450fda08b2399c9a118551c5664a81531a5d059e01a800702ce02c236bcdbb1b92370c242807482cf059c128824d1bd21b5a385c2791975059e077816704a21c5438581a50536022c19b8d2f1d2e06a437e81cb0902352a38ac24d04a23ae436b470b9ea6367a381cc2104f233ca170c69f0d8d02ae01a80f101620a34103806105c21c0c5df8bf701561c2c0fa819d175609e45ea824b17cd1c2e1c88bef0a730c6c29c87328e0700d4126870319e637a413c8c208e0700d4128824d016212fc0ce86d7989209e46ae46d18a9615aa1d3c28d074d12fe128824d01e237a425f8be3083d12fe1468207063612fc131837d0ea2386c7578bf0897f37ec79f877685c300d405880070da22f9c01a800701621b446808035000e093403280b10da203c410382ab0dae05fc38182e100ee0a6c1c881c11b56384432e862d0c42033c25f88888e0700d400380b10da21b5c0bf80f101163a5c0df86ff05360e446d586fd03fa12042a78c911a951bfe6cf80b08daf03c475c8be305c11b4636886d384a22efa368c39902c203c4146820700c209445da80ab03ea05fc1168db502922eea055c1a70382070c5f780ab17f101de3f4807701ee09e4605416197ee09446e440b1800e02c45ed816102ae346a0b0cd7d006a001c0588bdb02aa321c7478c3704f2349a055c48700e902a6043828f1d0101d6043828f063639fa003c00700ea02a45ef80df1b4102a601a80fb00eb001c05580df1a12001c05580d301b602a40688ba1006a058461580750da2314462481c107223b8c62b8c148da3081c18d82630ea23a4c7578cdf05ba305203acc0b01ee1b4462881c107220a6c01c8f170dce3c7403a46d1840e0c6c3f4826302fe1d447498cdf0432056c18e416182c2001c0688f0482c3001c055816101be036c69d80df0e8e37222bec7f707cd058600380ab01be036c69d80070156037c05480d11742058401a42018342056a0b1c207063608043814161840e375c64e831b01ee098c3f4875102fe3a4c66f8cd902b63722055c0350eb6001c0688ba1006a058405581630afa2eac06a8bcb17ce3b8c6c48bba8afb09442be80d10cdf0e441c6c1c10417067c0fa42098986136a0b1c0ab1bd22f9c068838d0412070410540ab840e02a4068816301563cbc5d580d517962e1c6db40ab84a202ac2be460781aa31222becc4901aa34ba055c251053602ac05480d1072207042be8e1b049a36ac35b83351c220dc432582db0e421d2c3be86190c0e316c13c8d6c8c0f188431688390df915f60e0839101a23c8c5c38cce82c7058c64d820882c71b5c0b1438987120b12250ce170ad505860b08007006a058c104cbcb01c62fda0b1c2511a5e038c6e4416182c200d45d0800701520344104816317ce02a412683a7083f314413c8d60874f081c18d82630ea23abc5fe82dd8e420b6c78a4163840e02a41288bef02c60c6c1008f14841304440ce8c4304122f9a0b0cba1006a001c068816105ba367a170cdbb040e0c7216ecba1040e00d400380d102c208c6128822d97de1fcc5da420982b609440b1c20717de2eec18d8cdf1d8a098a0b0c1631ea6058c5f3817f0ef2058470d837d1d7237ec6284161900605820b1c16304a2077e5da81811795058e0bf815b04a205865f78bbb05be2062003c035000e05840ef81631b31081631686c682c733ec0b18c8d1dc6331c07c81b1049608146a7416399f600e403786e71e7a08b461d818502c60824663416381ee0e3414d81cb05e636bc1bc83170dfe058c69081b501e2368c2a581fc845b00e403786e71e7a33ec1048cc70e8e36bc69083170dfd082601c806f0dce3a3407b8b9683bf001c6cc80071742058401a8cfb1b3a077c61d803700de1bb439b86e91cd23a940d98061010a0a4c37387d11d0a3c446638b990496353c101822d1e6a0b6c16e82e10412323407e8f15028634840e6818303c2158c6d141df9b3a) (ReplayFast.packedGroup 6 0x15a6646850b0ad21b660ae88348ad3320441684ff069202541a5833b0a1620fc25dc2c90646164c64080bf0116006c014808d0d3a1b24318823d045230621a4c67f012a142c164868b0692323441c880d0f920b24130857918760c8c2f5833b02ba17fc03b8c6c86932034048808d117209842bc83230db2057425d852d116502562af867f0122022c040808f011a1d3c3e7850b0a0e025444c80d7116e224c64684c311861b8c0ae88a9068f025c60e40958592098461d8cf9198a30e46cc8349068e02540c18e75090612342b4489982fe022c04688cf1132323426188470dc6305c60e4c6b8c3e197a600c1f703ae339a416c31310ea300441648838d423cda416c027003620b419b81230a0a1ca44414c01866e3002633c61b0e0b1e3c3824c1f8cfe1ad2600c3951801305e04b88aa98032104013801b02463204045808d118a319c6008c1f181a305c0a2882898cf057462d885a983f09dc13c818719ca092c6704c0181160234600827704f231ac1258c669833306413c8c8719e130666068c1905be307a620c27904ea3102617cc2f04ee355264cc261118931a6048808d0a8a14aa462c08f18d223140c1818518e52316634808b011e30140c08c24908f23144234c95888e146a646c091011a3232648c8411052045442c45ef8af2098422385ee991b13142964c8799da0b7c6524c81817a009c0a14b8f8e8a1b8432a4323811e02341918b8f0edd31ee13083230bd61dc63eb87708fe31fc43a247cb8e8a1f2c2cb4c698116023c0468c1b19c6061c6344c798fae17aa636c8cd069621ea624c6e50bd523160ae88c49853024404684cb0aaa14ba604cc49181231e40c28c2898c71db43b248219c762082624cc4919d1211633f84ff108a05747794c5b812202347a148c1916613fc46048cf917213fc4674c578a620d2c72a4c558122022c23d4c538cb239143f74c518c42198a624cc6d030e307a604c18103063022621c055014130ee130880d0ed60c7a61bc21b043a19f2618c66f08c530ae044848d0fa130560a7813697fb071c196817697f31a3435e4bf781e207040674bf181e22fbe0e180ce97cf0a642304be3809a01fa59cc5dd0bb22ce259ac5d30bae173c59a4bdf8d4216242e14bdb9bee1aaa1ffc3ff00652ed60338bb48b3715e42cd4bd58566381a5e5c657177f1b844024bbb8d1a3a8a0b3c16707f12ed603584f885d712743634207890a106410383fc85c70b8c33682ea975700dc234809897473c042594921808a24825d0c08f0542033a5cfc4d70a1d2e6621484d7173201c25cdc10b065605f42aa837297333af408d4b97821605f25c3c7810705268602f8e729113016c01947fb892a1fea40cc49f1c15205e18986b2825b03fc0bb4127825a0074093480987a6167a401c4c509b51fee1d8835087df1a0c3a243e587ca00841f747f38e8a1b8432d47ed87560f9a3f4c6790b491de626284dc85ef0bdc23847778cfe1d123adc4c509c11d4e35284fa8ea31a94182474b857e197a3a4c4c309bd1d1e1eb84e28e831d143eb85ee8e7b19dc2d0859f00b60eb41f34733844a00ca394c4c309b91c861ee85a48e3316042fb471587ae167a385c58500651c0e33485968dff048427046f38b0a160c01946d7898a149a369c16f0cdf132c294460b8c5e033a303c1ef03d2033a2dec1d10add14e61dc84768a671cbc35a44bf8b02168225cc6210cb9107e107826c874f12ac237439983b6062a1c7c4bd0a3d0e36150832d1d850d3e04580e9019d0c7602a809e85bb117c23183ab08fd08c67528798840f3c9403942019d1a1bca0efc5870bed059e792807082c7012404f415b8aa603ee26585268163071408281768157148c18c40778d3a1b2203ac67d042600cc2c1822880c3132c2a18526806b03fc0de819102ed001e01a800700c235c407d8bdf00ea055c69040759b3201d40788077198e067c0ad407799f601d41cc80f1036203e40558077071a367203bc29300ed02ae101824b1a9d01de16f860a80eb03ec1c78bde80c3001c058806101a201d406d80d300ee3c24615407780ee02ac7478c4882c306fc1c881fc815701dc0aa8c9480ef01dc6108e8f02aa31ba03bc28d040e01dc747814f182a3b8c78a834f18a101de0b38f33051a1d1c0b18155193101d601a875b00ea01840588007006a01dc0558be700c200d41268de90c0e1cca055c0d104a22f2c06a8f05175501de146820703be094438a407580c201dc03a8bbf1bd2308406c8d0880eb01840688035016201dc03a82dc80ef01d4680807500c200d403b80ab01a20c740df83910e5102ae0308075063a01d45f38eb902fe1bfa03ac0b1051a081c01a86d300ee01d478a8ee304a20b6c1008bee80eb00d403080d101620a341038077037e01d41288db480ef018401a807701c6058203bc0610162001c01a80ab046201dc697423181a208c416ec2dd072207040fa819d063b372406c8c4885bb2f9c12684bf033a0e9c20f423184a22fdc06c8e8f175502ae74b80ab029209445dd40ab84a22ed203bc251179501d60688207073207d40bf823080c3001c055806100ea055c675407580c202ac003807500ee00d400380b1015601840ab828d040e34d418d82631a5e1d447558d3f049610cc68a803b00e508b62c78de480ef01dc77181571a5d01de0ab80768433)))) (q (q (q (ReplayFast.packedGroup 6 0xdda6ccc0251b3136be26680329b4f1a846d1c4f10cee19026d0c68f068a1af26cfc68b0d55367611c85c49b33031c2314d6d876a35b26c7c6770ce213c26c5c3d3097536260e2810502f135c61a289cc9adb0eac2cf4d6b893220d423145338a66063a6b4c5770b9a1f2a6b3c7e10fde19526b2c68d0c0a1aea34ac6950b81358e4f38345137d0c8e25e83229ac300cc16b8d5d899e19f26aac4cf027e1d4a6a7c40719b1352e1e985a488770f4c21d4d418cfe1a0c5154d3f8c0a2fe269ec1bd019d34ee1f0847e9a7339143ff8ec69a6f175c5b548518836214269ac4fd09fe2cda697c6871bf1349e20385c49117106c4454d2183ba236214fc215053e09ca095c0ff025507ee0de81fa9a373b4c35e4d158af21d02686c6870d16274a685c4fd09fe2822684c4ff0a02240a43cc0df10f131060d78db2815306cc054473981be1ce23f5c0df0fd50476022811c9863126461845978b9e165a004c0df001130be6208c2e9a0f036c6c5420781be081a5cdc1cf173504e6045813882c303c40b04b398b9e2ce2377c0d90ddd2fde14d8bf687ef03641fb47e381c61f8a1bac67f06e933162418cc4998307246604d058392328a680c0eb195131b601f8c6c99fb0d14727494f839e253a086c1c9021902ae0e480aa87e70a7c1f9427f8eb209fa67dc3ab09c133e6128866099ef127c15180ce99e715ec3a0416f82de333a678c2cf060533be2a1856a99db0d1c78a4ce98d2a390a673c3570d91338e1ae8522823b135c08e47018e02000c007816699bf19e42e347f58f6219443fa84b299b7127c0e786c50ab9336634e84cb0aaa13c266ac5550cdd166e1df859a91b7237446d850311cd2dfe2ed85d50bbe2dfa59dc57f0b812cd635284ed060d2cce2e685db0bb22cea0becb37166a2cca086c10d02f904e603280e70271058e0738162999f1314294412d839204b2665c67d0fee331e2c58032998b0e842338448986317cc61846eb8a92181a1e1c2150dd5011e02384230b2a0f0a170c37705c20dc2660c4970a4a157265dc58d08a617da43dc021075621ea658c0fd05de050a320c6a10b8118fe31f80cd0c8132a602a809c8eab1084236804301b212141cf887f0f323a6c3aa87b10782140425845978d1215dc2cb86aa90fb16d443e4ca782221ca2652c47b07cd328e2928178994306ac64ec0f50265326e0dc813299171de41f34c8785660e12636c18701aa0262634c67709c1315e03580690d42171a61cc7070f7e14f260ec2611bd5306e19a817898331c7c3df8540981b0e542b6441b8836107420d806b18190a361468e90883701ac032841a982f05340d581e4981b10bc2198de098031e7474d8e251d3a00340994b878046006419b8122919f15fc2d048b98cee19c427b45c98d4222e22e2c5c90ce21712463c6870d75230e1d18448918306c473a46af866e0c5234cc6e70f2e0fe2118c23101310c3e34c830f0d5d22fe0358065087d22e60358067116f130c27b48b3829a2ee2455c1fd066e07da454c3451c9e229e1c088a58f0e208a44cc06b00d2224e2bf85c680131bb43ce841907f2002403845f58be617d42e0487f873e104c1fc487d852a3cd243dc4db025121e62588eb30f6121de02480e700fd211e7108350908b12741a8484388ea20fe1d5845a907303dc0c281648a471a7c364417d8a4605f241ac4cd076a19f2415c01f02451136226815a8e0b1c1430b48278be219f2412ce4503aa2e1a2f8c4990be20ed422e47ed888617a23e7c90f0b9e24322cbc7ff0fa6165a3b4c6270dc71a6c36346d989861ac6352867c8ad30c44358452b8af2165a28dc69f06ba1b2a28cc1c1174112ee2bf859e888b16842cf805b0fd90e3e04b87450f5211ca1a3c6a509e10c8e29a851a85bf18042bd85e884bf0f241ed803282630d141c140a580aa0292092cd6f1afa179c6c24007800e212a00bc4070b8d001e003801710e9045e34d876882270cec364409584f630e2040c091011a14aa00bc82d0d65001e4168c810122025419b8007108621f4092801700c221ea00bc879104a19fc0458081011e02340ae86b5101a1cbc3e0838f18aa21dc04b8445183630340c6818b04be045c089801702610496646887b02ba0244045801b011e023467c8c1d04c209e443f8e6719dd001e640882d066e001c4208125191a216a092c67f0116023c046815d059233e460e8ca704ee09e435a8cfd19de1dcc19082df047e33d2003c82d066e210400382610592022c013801b011e0c8c61c8185024a322a003c09510c620b419b88410122022c046800718aa229404b8c1d02ba22cc63486d8800f001c2828838800f20b419b884118aa0b24345867f0122022c047808d0bf617f42ff86770aea14b425d8007012e3074310880d02ba31b44668df30d79001e164808b011a001c4558847068d001e345867f017e0244045808f0052023406b85fd0aea161c11e80070976025c4098dff183a1f5428c88b3118e230c2ec83bf0b2d12ee4528dff097a229a04ac095066e142c4134349857e199204ac82d09fe025443c8c8d10f605740bf855f017a02cc0468c011055025627f817f0abe19fc4168c810592025435a8773069215a437188c102ba211475f833b097622fa371c091011a30a436cc4cb117e315c29745698cfe142c35a8773059232342b486d90641) (ReplayFast.packedGroup 6 0x16da781c57f1de13bf6316865c802f1a8400b4ef5880e10fa11ac2350b8d3bce2ff8ef1880e1902775c6a3002d3ba60ee838499e30d4c6784ee7803e00c41f34ee5809e095269dc2270b4d1b7e15986de955b1a2c3448a968137026c69d493f918e142c29a893e89fb2ab427e8a8a9dc31a2452b4d0b9a16282452184fd1455342e7708d0b0a0e27ea770c9ff0a06288276fca930a062a02418c41b10613b6e343868b0d122ae2769c50711e13b3e28689fe9d8b15ec30085ea9d87177c2ea8a54940b29642ef8a049d8327fc2ef8a409d7b130c6eb42d585aa0b5c0194eb785660e02759c29904d9168e11385a29d63046c73581e09d53180c4634e9f85aa161433e4e9990361aea74bc81b118d33c63528cf09d2b1a8c11c857f0b85229e45386bc9c8f2f2c763446f8956025c2374cfb9c8e0e120b7c03305aa332a03ac07502de33ea70ac3dd0b3d3666324866099f7366419a8e1508c600c40178021076633ea519c68114651a5e34b865c9cf71a8c736c58b0cf919ce33b86731cd939ce0178021024539b611d85ca9cc70b3c36c4e3380b20fa270cc585044a16826eec3dd09b5376e350867c82df01d46fd816f144f131426d877900b2048a34ac1f50add1a4e3518cca8a3b076c098432380ae138203ac32300ea289a22fc3451c0d01d603a8e7b0646147403a8a230d022fcc2218e1508c60ed422f8ddb0d29117e191851d08be01d470a8a230d021a9c2218a251bba1a4c74a4ddd8d02110c70c8a2c8a3b0ccc28e46df8dbe1aaa6d3c2cf0661345633085c5048e10fa5edc5ff1b4d26265ed852a928b2d3c28589448e671a244c4451d80ea1ccc1918a2b00ea110c28e8769144a345473d8a229a2b15ec719859a8a3b01d41918a1f14422fcc2218a2d0a6a14746b68463093239d47318a248a3b0c8c5108075143e28b429a8a2b0d0e35042218a231d4634546ee874f0676097416787c30a3a0cc2731ce731cc61f02191c07506462fcc736846307661a742784e9588c60eac6cc80910d9a0da41b580cf0cc603ac23f4e6d8d3a081270fc6831c8928ce70f852a8f3f1e3c3cf47c18c1e1a3435d45bd847239b2191c5bd00ea1a0c2218a3314ba20343e08323147e1cce2b78e1508c61ccc16e445f80ea117a748c1151209208e74288228e6700847b845bd8d06110c2de873288bf385422f47338d0601d4221880d0f821ccc73dcd6d1c2a118a399ca2f149e0c8c2b58a3a80eb01d434e8cd5064a1b2a369c5770d123b02349c5ff1cca1a4a2b4ca4d0ba22952228c6891395062e27f8a3c80eb01d42b486d312fd01d673d85690122062c6fd807508a2222c385817f0cca3b2c399847e8e17169c2d083e10e1539ee2b58569088628b473d8a2714461a04732860f045e289273dc4430ad228b45138a23144228ac6a08e650c1e289428389fb099639ea742cedf0cc91a5e77286648ad315a419a869706663a44742856e9d23062c19a80911bf601d44bd84fd130501d619a80748d2f1a5c2b7833302fe3a16742866f02e607d2742c0f10cc93a0635183068d2f062c74080911bf615a40bf80750d06110c7428697148628fc3a287d71ce608bc51e46979a1608bc26586970ff613c2742ca4509fa282a740c091031637ec2b4817f00ea393627f850313fd10ee27f8a4480eb0f4c23f859f1d7219e421d806b00e91cce1f087329c3715fc3518e1a80eb0f4c23f859f0b4e19dc338805300e9385e06481f49bff0b040674a139cde0e122b4c6830ad22974722881f1426273419989f31ae239346d04a138d061ad43c38a131ca6296a509c6650556284c19989f2942713fc51f856f03a20e122b4c5691bfe110c70b8a130d06293c4e483999c8a207c1cc8da09cff0b047954e7b8d42101c2784e17866627ba2b4c443142615a26fcc1db03aa23e22b4c6830886293c3a287d71ce6291c3518df90ad229326fcc6a70ad6293427f8a3a942f1a044c4c5cf1d91062e0c58de919b125f670e8a5a8d27291c526857b0e8a1a4c3eb86c70bfe17a22cdc6891bf1062e0c58a271c2e062c2218a230d0216f20c5c33503161a0c6f48443131e26242cd8d6d08ba126473a8e79130d166e221898912fa2614238c3bf0d061d3c4098d150f561f5423882790b35062e0c584431c2e285a73cc7450fae39ca73ac8cf0b8a08fc330418b8316385e6b68e169ce715ec30785e883170ccc0c58dff8886284e34185bd9cca0e662ff865c83171a0c4f78a13012e1ad43978dff0732062c2de8a3a9cdf0aac3324e6d8d4633c213fc09704fd285e3418a49142e0efc17bc09705ed399e7258a209c9b381c2ff8e3f8556197a71dc1db1c6b0d147244e338ffe1f842f485ff1cc1386e11c85c69c33183c7324e1788ba385624c865c9c2335b422e4dff82b219ba6fdc4d302ea14a26fcc5cf0d5537de34f86ca9ae335c452e4de98762125422e4de5886e013c21f4823893219223fcc7f9104537865488345169514760ac851c9bbb287c4f489c3144228ac5168535068a39526edc5ff1cc937662bc859899db33b427c4dd78d3a19f26eac15d135d372e08f80329b8717642ee8a0699f70244019812319f536ee6db8b290a1a255a6dbc5070a1624b237fc0cb06f1147e71f851e87bf0f7c37f4db5861a0c026d9c67f0d02293244fc41b113d221e20d8886912f106c44b4db1838e)) (q (ReplayFast.packedGroup 6 0xac0384fd788ce011a7eac1b9193921fe247887e9fa7121443f4fd189160e8c1fc4fcf81ee06a40b2421d84de09ac10e85f69f9b158c0d78d069f9704146824b9980722e627e4c39f08263f1e26b83c098bf05440a58c5e9f8b16042fc45b58442095a101c491040616d27e1c5f308b93f063448fbf9c0a1aaa5dfcbbf0d553286164833d05c93006310871890fb0f5c25d4009890a002243dc145194104e60e7813887670ecc43d477b80be30022dac5b50ef621f27dec425007a01c20b3c14b0012106471287dd002600140b348c1810a23023bec04b00fd1876383877d0c393eee34d863d0d9118b62cf8e1904bd182e316860a9f730a745f84adf86c20d7c06748998a8a15ba2d1c2d305a21a8c44c857f0802097c2d18ac8914702e405d8644910317e41f985ca804b0cd419b86650cba0aac2ff8025110e227c20d88a311021a1c428c33f114d009601288510cca0b04742865d18aa2b7c2a484990ade068423d4adf8c0e2b7c0674851804a388470c8d0b07ba223c2cf867709c2047c4288fb78116024423e4fb5827e22e27d9c13f09ee2b8c27a4fb1827e0c1a182c30504820c2a7bccac91ef13ebe33d87509d070ae431586609c430f8469d4d918572336e312866098af039c050488f8b0620de1e7859e8dd705440a28bb6804b009433240c787c634ea012c025018e12ec467857f079e0f8c11286eb0943128439446eb98ae2dd443a857d8afa141c28588328afb20dc286888e843f1614112823305a2087a063c335057e0ae437580c70b4e167c11f824b19b5031e37583350afa3e6415c80251b220f8c1e782b9057e030406380cb15920ddc74180c7079e0f8c0608ac91c421a9409f8751048a0c2a7d4c301047e16847bbc6790ce20c12741c585044a08cc10f485190a200ca375c6eb044a089c2be82b9004a3a0c2cf86770b06138408f8e211b213a0e3758851044a089c2be82b9004a0f3c5ba80c11b23192432e46eb85720b0415f80250b4e16841f18585047a0c5403f82568afb009419a85810b3e16841e783e3044a36444288c8d16e9009601286648943067c2b94025804a0cd422284bb1a160ae432e856b0a921922015ce830dd1009633280251a160cd40158fa8804b006401283e680570ae416082bf0ae607a41bb802b0b4219e4338857d00361282015c227047e092c1f3802b07521bac7bb4fa98582342c7d4822707ce00ac012857303d21282768c8cf0afe08e453e82271da13eb60e783769f57149c296815b0392033a7d4c2bf0572233c2d086790ce216142be823d009e0c5412b4a7d8d46171a27eca7d09f9336e33c867119b53e9e02c8128957b2af45884fa58b0a1682793c6a51e4d06562a18fa3032a15b27d1c5430cdd3e866af8c4d04f2366a7cfc5310d7d3e7652b85d714153e2e30f85f89b232c5c7c38f85041e3e2a6aec6a11ab935361f98f70812b364404a8d4c9f1b02447c64f9b95921ac269cc67f19f505b60b68d389f330a6413746b189961ac27cbc299053a17e2222c445097d3e56130831e9f272c2c32f46ef80861bba7c8c20f04e13e3e0e28105028511162c08445162d3e361d580329f1703341354f89826600343e84f878b0217e42fe86231f0b35b422d4edf8766116a53ecedf0a0e29f27c1c2a90c912b8e24d8350957b2b8c19e8abc9f030cfc1c14b178b021c642fe820f162d3df6269816d1efa3dfe786852c9efb149c294845d02da38820b5c16b0a5129f653e8a8109fe2a2a53cc6a3159219f2536ca6d14f1299619f8a6482130c1c084867c9ef727941308a5a9ef31a946ae4b178bfa18941354ac985a22b22585c0b90176192256fc54d0add2b2616980328d831b04494850b162d1b0628284ff12551aee35d86c10d1a2b7c19f8b0a8e73055c39c4a7995920d2c53c4cdb86060c1c0e5837697f31a9426782d30cf92dd66f78033023e1372252ccdb0aba07342524b658d822fe45b2853516e93dde1a38a9d8d4a19ec18144fd89fa2a72533c4ff14cd3dd619f831e8e03018c3804ac195820d2c5384a6d868a0cfc5364f7382821d4a080c101020619f269cc4d30a512c763408d38928f23d428689fa9263251c28185051261251e58e850d128d3dc635085c29edf13dc0af84f095771a1c3458aba9ed7173c2ec8a529ed302e405b83789ecf15ac2b9854f0c0d3d9652f85db141137fe2bc85e897c709645f18252970b17445c243698ed2189c08b854f0cc20da46ff4f63868a0e027b0c3b90b2d3d7e1b383ba9eb714c42b54f59868a206c69f4f57868a2f521dbc3cb076d3d562ee89e69ea710242e04f518d4219f4663c589198d3d361e88476846b162c11a4f4b8f6e1cea7a4c33b1c91100635182390b1210042e34f47880e10da6eccecd09611b7e2ec86de8f93189c32e46578d0239144068dd90fde1f2432b82751bd93d1616086609e8714c47514471888e11c26cec4071b393ba61598ee89e8339143c08c869e7f0d145594f3b8d1e3a8a79bc6811c8937b62bc85ea8f0b0acc6f68785070131e63a2857918f137c60358df09e671a046ec4f2f89ea13dc24d855c8f0b1b843c24f2b854601da793c4cd0cf93c8e3018e469e4319fc69c4539888614e278ece690f311fc615987f098a70acc6294f1784be167a788c6031b413c3e15986569e1b125c22e4f098a623a5a782c8050f9a) (ReplayFast.packedGroup 6 0xa3c74e48898fee222262dc415184300ec609c0df00e5303e3de85129817039432984b6981312441fe4bc98a4a2fca5b2c78f0f69250616086648d831b04726850d0a0e25025a6c6bd0d0e2d92588c4c309e92b86282850b16992ae646e88df09fe239a53bca7715c20cf455c4a6b94ee0d1419f8a6a957b2f240a78cae94db29b455e4ac194da299e560833f10aa0d145334ac1958213fc561ca7306962b0a57dcafb160e13fc5884c05980a09e413a8c12980b303c13b8cb89807300c6448c0504f631f2601cc7f18052f4e5648750974f050456ac6a509e929a62428567082a12da102c54f0409299602d83ec9253119c46a85e70f5e1e9422548d588ce3fda462c0df085e12dc7808070917b3b34259487d8c3e3f82432c9a10ef6216e00983f890b33a444c74855867e0d14534484d821605da209c4d7082624a2425c34514c9212654f8ad5067a2bea420c0ef107b013c03f45ef8986376a2f6c67f1c0d0dde11c8258834b0b2419e8c3a817b022c046883d0bda417c1bb80bd10b621b483781a51932210205ec377107a418c42d884b191a0cd46488841017a0ccc42643778a2a17bc41e808b011a06942f6905f06ee41cc45e45ef86ee21cc2f69063004e006c2ef85d3025221ac43e88548bdb0ddc83188730bb221921bbc83d0116023446a81a520de418c33f80270036216c0948335066e212c426837710da09843a2880d0fae1dac6f588490bde219444e8857088e17b467985ff1d2a21aa2f7c37710da418c04885dd0bde21547a6885686ef418c047905f1f1621942e7886a817b41bc646885910521a9c33f808f011a0df40ea8c77062a02f44258f491b4d02f60ea837d20de231418b906f017e02f4045808d022a319418d8c0918520dda46acc5b11aa315441e9063004e006c047812310ca22f42e78f8b10d5235662a883d004e006c82f8123117b216c420885710da111c048808b011a3d7445e8ceb030e308245ec091011602347ae8c6e913b0f747db483da0c641c46058cfb107a22f45d3850d113922f68388cfb1816418c048808b11aa177444e907917a622f283cd07119f6418c282883c99f7302c67d9062a0e7418c4398cfb8bb2177c2e9886510aa362c4354c0ba0e2316c0e890630122022c013801b20e621cc42d88570bb2177c432885520be21b42238cfb03e2048c4208747012e32446054cfb909a0acc67d5077856634e283ac6871be941ce05e80b31155386e2038e1aa0e3074483183490cca0aac67dc67f19f62132452c8a519f941be6468027003604a2442c261110941b61dc820898ff09e413b8c7ea0d7048c394506986ba0eea732c6811cc92f4e1e8847c88e7025c2394ba983b633ea5d3c3d31f6d2e965d38bd3174a09d45d44bd384ee09e45e94cdf8cea337a833c08f011a0d9c6d35065830607825eec7a10e0d2f4619980068b8f08e42e38679060520b6186833310592e9e5d38bd104f62f72817c69b0b0e40ba831ce1d10e914be265852ea0c300c401782d898d30f7463487209cdb1a6c736505f811e024406b505d8d1223f282dc5cf12d141667b58a470ba6292a82bc17f046104d607a81348f3f1e7c1fe4f259e4a3f4282ac7970f19414e24290519c1e3f42118c0d91fa211a4118504f836e32727dec0df1f79413623488789a6b15641024b19965234d458c504b8bfe231a824c5051266176449650479632176458f50458a9215aa821c9612083174c4b1503f89fe14144ad503d82862d56016823c8c5f18bc32f4b5396a6173c5aa503b9f7219727e4c0451f9140e6347834b1be940de2c386310bf140d63408ec8a0670e04089c5ff022540c62c38641880e18c4320502f8c621702750c01f1d4140b63188ce28b47168c181502b81da07da7bccf7900653ee624f8fb8a0531a742ad86caa04f0c5412945c38d3618c42e1502589963b7a4efc9df04c22942811c56503c5408602e80dd050a3cc280fc535118d3ac607a81ab1d61315e0248c56a03b1ca402c84daa0370d2c164831e8553127c15450198d0623d27c5c5871f15405e07f81030a5136e630f81de961b36e42d88d76958b1a8411a8feb006529de5868ac5069629da80ac0d300e51c1e0d680e30e0d404e31f8643093e1b2a808c2a304e5403e186900d8472094a452c8a502612efe5df865a85530aa432248b382ae22ca5dbc157029a2eda805c02d024540260808122a00f30dc1355005892e149441f4ccd892e20fa664c2891ced317e62f86ec997b333466482751979317e3ae850e87f70e8c24583fa980f00dc038432185920c82375cc5f0dd62ec2601cc07180609d4602500383a215ca800c28505693ffe3ca86fa9ffb03b40df81fc8e47038c3914ffb80962d124afc04b0251249e07681fc91d323a4583892703ae26aa474c8e9137a07544af48e983ba076c474481d882a20727fcc3ab1e191e7e3cf86169e73016c79c82289fef120c2594ff589860f5c26d4ff380fa10fa7f8c05b04513fbe74183709fdb14c42934feb8b1210242e34fe98d3a1b1c2aa8fe7892e116a7f2c5d31e413f8e79b87fe9fc3161c2e14fdf9bde136a7eec35b0735116622c85269fb7133c27b4d679ace17a27ecc05b1f1903ee2aa80fa98f31a0463c48218d1e20847274cff8e8633fa794c0e51e5139f60e08e7c9e0f0174783402b807203dc0c080db02ca))) (q (q (ReplayFast.packedGroup 6 0xf4c6c347338cfe1cca567c84b159d40560e090288b1f2b24019858f0db13fde1e98e908edf1dbc1464feb8932116a7ebc15d1a893e062a68ba69ecb0cfc724485990b228b2743c603171d22e657188b8981f18d40ef499f933e1cd25e9cc0f0e3d221e035843f110d26ae05f8ac917a526464c98990933f3a4c7004993933e264c4d54bd38d4a3a1c5e949938696264a78bc903131a045451549bd948a142c48249b5937a13fc4da4ebf8cf23dc26a2c76f1d7d34b66e18f64933f0cfc19e899e9a53076c7c04cd599aa34a43278d4499ab194c3268d2c89e7132c2794af58cf20b4c78b498595ea183c57b4527947626140ed89ee89e713cc29342938996155466a869d016213d2147c293051e35ba279c4cb0cde02c42794fd58e3628ea52ed01714b91c6e28588fa851b0c8418f8e010e360a32175c55905d52ec60d48bb0805706a40154b8581fa2e125bfc03d16fd3b360718ecc9ddb06ac7764a6981c629a27e7c0872041037606e8ef69e5312247944dcb805a372a461c48b11853df62338c90984310c461048cb8abe232a2c4c6a10b1131be0488c6e85531b1415445c38b0e170a603c0d3180d3cae01b90149cfb0a6c73e4e7b8d423faa73ac1491fa939460c08fce95fb067457e4aff83222bfa3fac4c32039038607087f48d77231c35d410985a60422252c49f0949372e00e8f7c9ae30d7c79547eb82ae1faa66cc2d11cf5319e074831c988319fc51b4bcb80ae39425d8c0d520c92976091812700b2200a36ac067011e083c07e805700660a8436a81cb083e0ca47eb8e7094b70a8c2f9841e94b305346204a5183761ae46334a498c52101473a4a3f8242047c6634a0587a611da47fc7691762045a2d1c8ff1c3a296c2d1850b147d1b5e2aa8cd91bd21b5a4f9c3731b7d0f7e1ee888f0b3e19dc2c284e107be372a4f0c62719c525f60ed88a4842f085c12a45a38b4625f24e6c2370472190a2d1c56b0b463fda436cbcb0d55168e52e8a590cfe15ac29886b71e4229442ec8a490b4627cc5ea8e451ae2207c8258e948b4715ac2988a5d14b23c845028a510bb229242d1833313c1168e4368e5506760d2c4e686a304720c342d1506f893e19126d1c6a1080e368a1bac60506e9418e11c8db49da3101c35084c309e13a5e76884ba94bb15ac32e85ff1c3a296c33f85310a963a5c52e503b87ba12ea7ffd04b0cc13fde2a58a5c9fc31a8427b4fab8e4e050a7a9cfab08ae033c3acc55702d50a0604b875905013d2631881de9dc7041c16c4c3d8b0220240124c118bfa17dc1518646980b40ec3324bb5987a30146084693898a323439485431f46018480e80ff176a0eac27985711e2a02c467682cf0d261fea762c0f103f939ae27b80fd1edd205674d88149c6f346465f814b17b132c6152823c875f130c39484db00b20fa401783af075213c427b81cd028632c436c4e178d163efa6dcce451caa1e042b183829b5f010c1e08fff0131059e24281669aaf06ac0f04d3b82a62482015c1510055330e33c82d305a23c5a415ce730b2238dc4154cbb95be40a43054cb78d36153c630c63b0d8d31161e985a687ff2b541a3813f07fd30f60498c05196e09ec6614c33812609dc04a4bb1854a355a5d7c0b91c2d2eb64c38a25022a23f25ccc0e901452e16771902902852e065d78bb104ea2eb2574c33d06962ba25bfc42916cf3f347568cb896c7054c3918e6b12412d7607b8b9896b73d242428698969709847624b27820636ba3b8c5eb0ee20c7a591c0ff02f12bfe07f81bd02f12bf60748ad780a2027a552c62100ed05f60be8b7f154a17742eb8b7c954b2dfc5c0859316fe2e12551c03104d609c41518cba821b0cb40864955895619522facdb91f162fd42fa462f857218ba316c62d1c321bcc12f8d3a90171894405477791961ddc3458aa10d122d6c6ce8b23119b143447c48cb91961ddc38e45898b123d4a3bbc77711971a1c4aa86870d122d9c3458aa50472233446586850a1a14145938b4b080e130c80e88b7027e2b123bbcaff0c4e30cc55186a90da22d742ff867f0eee2bf43a286690fae17ac199826115ad1dde3bb86e11e1d2bfe34486d116b52a8e344868b0cfe18c43108b6315462d6c2a583bb0a360cec5ea8afe98671b445af4945945204544c5418b831625125f7c091092e2fba599cb33188a30cc13a8c3c977306f48154bb3976631840aa8bb89767053c0a48bb29faf16347934a5194a2174c52c4abd91662af27dbc4c31bb93e2633887149ebb17fc7e24f4d8e1a046a64fc0f9193d3656130901a9ab319e433883029aa3121c0dd87d0967301945ba4b339666365413c8d58966709ec13b8d508983038c260417d82fa2ce45998b3c982718fc32384990bf915062b28540884b00f42128c129e9310646094df1853a37c2766c4850356053420a8ecd001e2192766c14d082a3b32637c499053a31ba766c1ab0ef53a2624284111d113a462c085a4985706bc6154e4d9ca6342a706c5f308c5253e1be894e9bd73a6c7e84ddb8a52118a63fc1af18fd19ce16886731cf533ee24482971d3933ce258846517ea33ae28a853c9973036c0ab80708ef71dec1fc47a18e3e1e841fe4caf81be3c1a64cc0f11ae9324624183a10895235632988d499130e847eb4c7f890e383263ec7b10f5a3a4c7c44c6f80ca03bc0674c65810e) (ReplayFast.packedGroup 6 0x29f211ac4070d4a02f411c840111b6367411a85871f6a363c019906f00f60a7421ec43d00b60952565c1f3061a0af41cd423b847629f22dec0bd0b7918f631e863b019d16f646d8a3f0e510d4e1a9830d0b792a0e5b785d316d51dc619d8770935b2b2473f48db84723baa2e1c5c307e640da452c4cd1ac1225644a8e171a5a2802410c1451d611dbe2c385ee8c6b0cd431a41898e5204440c4463586422822279c61f0e950c8633f89bf164a13cc31a89d506422a0c4fe4635904225ea279cb25137e20844ea84f316320b241a5868b0cfe1dbc72287650ffe207c17382e50b36393c35e812f045618d458d476f85920d2c345867f09fe39143b287ff103e0b9c172859b1c9e1af4097822b165618d6298863489e7236c4ea88a505920d2c345867f0ede2a0c58a8e450eca1ffc40f82e50b36393c35e822b163614c42ff8bdf09e51dbe33f85051c8a0b241a5868b0cfe1d943ff82e705ca166c3b748a58cfe22946a248db935a141446d4189a00606222b6ce4903a215b2452c1591f462b2a410c3371bfa26fc4ea8f2710962c944f382c90ad614c441088a5029a23c2592cf27141515b67a1856c95d32a042858906864320341a58df30ed6393c298832102b2333a541c67f1fad22567938a8d150622547904acf9642141449a4acb9baa2c9255fd049208d18d62ff8c2a8c6718cc31a80ce9097212c537884b15d22afa425cacf067a212c54647cb8d021f2a161c2c30cc5245e565850b122d0c7e631831e9bdb09846f64f5da0261b227a9c4ab171d0b8636681c105c13d4605d80cb03e93cce2ac80ce9e37145c78d45518aa21b2a630c69d0ab23182793ced91e4d3cb62ec89330a162cb2793ca090da237f64ff850b11e12cde0908a3f14f12ca659b8db716511b3e6fe8e5f0d9d3c6612b8f1904a5210612b884104a53c66077807e985b3bf46164c1f857a307a74fc1f30ae50da63b4855106d135ae07580a29a7b35ac23c4019803234f24d3c019134d219600c886489a300642684e7f80323c9a6ffc0191d3d163e00c858e979700645e549ab803226aa57ac01915e928fe00c8a3e9bdf00647a94c05803230121efc01907bd36b600c8e7e998700646614bef80322fba593c019164d331e00c8cc69ac300647a843ff80320ffa405c019101530b600c8c2c911300644444ccb80323f6253cc01914f11bce00c86f2994300646b04c1f80323cb25fbc0191fbd2b1600c8ac495bf006456f460b8032182a5f8c0191f7118b600c862c976f00647c64bb380323e6a5bac01916e90da600c83689593006456442d580320b520b7c01902dd1c2e00c870a97530064665425f8032097a28cc0190a312e8600c8f18972300645f84b8780322e82545c01917ed0d3e00c834e8c0f006430348d380322e4215dc0190575033e00c80ce8067006401948bf803237ba45dc0191ecd227e1108f328caf195c671489b85662ea244cc1d11131225e272900684e709cc80882a10d9122062c388808b8f1a6c1ae851b061a171c27690628caf17fc32b45398a7237fa146c2c9067a1a2c65082e70a0a0a3244aca890bb22a2a448c2390b85222e3368c3a910f189c3a5485fa05e2fd47a4483b8f0e307a22cc01909a211640194831845a19f216bc2d7024508b600c822c8a8b1514363473384ba3d72371c6210e95172631886e28837155427a422f8796136a05acafd033a048c6d6812680cf0cb40bd40198032019c18986f500cd01ae1cf83c080d30f5c7f84067917e019c3948b870031019e844889e80cb12141fc40238a2a116a00cc0190046006420d88bf113e20c444a85050b92222a011c41b045e22fc44a401980d6019421f80191c3a227a00cc0b508361a2439980191076174c35588070f0e22fc41888910046092c03340238ba601a403284bf04aa008c44b4067910e019c03282b3176e321a011c2ab1765006645f873310621414353841b1122222c42f802300321ca436880250245217e285885e9077106c03580651076226c469843d07ae141445d4bb38d122eca845c6010b452ece300886c8c270ee4401420b8c26301a05ac8bf0169030e0d781e0816b20c403380651766030c05a820b00ce019455e8830a11320c4282888a9e0b15dc782508787ae361a443c065110d35a63408d689ef319f419790069dbf17dc2fe82a3200d3a7e74f8d609a7b040426c8bca99770dbc8144c2d99762b7c03b4b6588ee058a432c08d1a791dee13a8c2c87d71ca446783ea801f2194007877a8a43148424b8ede8f431e8409949938aca264a30dd08316ca122414586510c35038624480e09e4f3c9c7bc508582fe3412268c4d309a200ca841c4890ca212da840c0f107220b127e1c573038615aa607c581181e3042566cacd0a1a247277fc14f1dfd384e326896320b625ca60dcc1b066133de24c8fc291ab039421188d49857384c7b849a7811e33da3efc0850fbd264e24180e318562ffa426c1c7065621324c8c9911326269a45cc8b91c2519be0b885570cdd0fb602783eca0ff25144804927871607040ac8fa3124d389e7138e0080df00e406d815100dd41f604382851d393c6e4618f1b1fa134fe332847b01d641e23fcc7f91a7d41ee34086b4a0f311ec6548476a0e7126441f507189b6138c2648122a0cb377433b8720a09707240bd42eb8d3a0ea41758350a043)) (q (ReplayFast.packedGroup 6 0x26b42e98a15088e28c23a9c4e706151cf609d8ad5123e1b440c585d314310bf612d82f104a90bce05e82f3027e18b2179c69f017a169c1128af506090bae17584c300f22dbc1f180bd079e2b2436c86f315aa2caa175c07915aa04ec34f80bd16de23a41dd854b05d6355417982250b82222426682f90ea50bce6aa88b905e61cf43a942f385e60bf442048e995aa247c4744b71899e2caa48fc91f02752dbe03c859f0b4e02f42c185c115aa19dc59542dd879e0b725a8c3d70fb702f4264413b827601e405e87db1fea082458dc3e3079e2c6c596ce1916e92c6e2618b2b20d5132626d85a7098e13242e04ad58fb601e209dcad500f21f6c09d85d314492b5603c87db0276174c569c50511f904ee09d8a29027629262828900923b24742828ad2943340fc5a8850b129126b650c85a3088e28d21d6c6a5017a160425f8d871a6e38642e08ccb11120eb41678ede91d323a42e985df163523a64748b2d09fe2c7a474c5d70a0e2dca3edc57f047239ec5fc80bd0cbf233c2e0ce19044e00ca1ffc1031f4d0b762bf83e30cbd04ee03c83ff05ba199405e862d19863a1409d84cf1a6e04fc56a85490d2d04ee160862d0d46233c5248239049604ec06744a586c602f470c88bf111e12922dfc3970add11162a3856e86c700741f1844516e10b7603c82dd111e1a9c01280bd1c32031c45f8363094b02f42bf8a78888b223c05e859f0cee19c42524363911e130c39487f5060f2cac09142dd8b8201e4332824b0d4e009416e823f058219741b180bd0d4a0c1c31185bf08890c1e03c8e850cba1a9c01282dd06c61cf4324849d093e0d1a09dc13b060d170603c865d0d4e009416e84bf0d2e127c1b185a71d4e1cf41a343639c3202f432e86651a7e388441182bf058212645b784bf1016092c19c813b06c63ea216ec4bb1d2e0f3446786651d961ac425d805b0d4a15fc2e080bd0fb62ecc16e8d3e8b13047c27043ff8b1201e47fa88e900f216241a48d2d017a18b4017801d1c32318c66186a5027e133c19a89ad1a6e372c1ff84f71e5e100c06481cf0c920c2c12286609a6f16045fc455d839e15724d6c0bd198618b409f8751005e00744d584cf1c323eb41ff48e98d4e162403c80bd0c5a04fc26786a509ee100c27a85310d520d24696802f003a3864661867f024e26b40878581039236b47228781103e23a419d830b046e3662474c6bf15f623a41c14d2d8b12386c03c4cdf817a097c379859e998f188c41f4243886a090c4494c63817a330c1e98809188a19c43168441049e090c7d84c2b813a3b2c7c945898b1201e470c86a7017a342c44780c7117e00cc595c6a51f652c6e59584ff16352f7e1d4859e8fb7167c3ed85a096ef03f4091805716e101d6786807496e302f42d385a107c61bca5b7c0bd00661bcc1e6859e917302f4385c5a7079a1c2a2ddc5831171162603c84bb119e016c2bf80bd0b1212ec467805b017a0f34564805b0afe02f41128e7e8b13162444784c314f1162635183e70e7a39ec2c484090b7613c22a8c69f06de1542570c5d7140123864708097126d08d60528c57088101e611a843d00f1208e32e88231a7d289e2ee8d368fdb17fc3f649358bfe148a03cc23500f2247e05e871b99763bf458a407980f228ec03c871a90572b844ab84ff128501e603c85cf105625b42858b769057173c03c8a3d123e173c03c882b0316142c03c8235126a0cd44714967878e2dd249ac4c302fe076c49a85310a6a2b544a6813f144d247e2e78079147a173c03c891f0a1625b248fc5cf00f219fc415850b12320cfc6dc482b8b9e20ac03c850b123d24be595850b125d24d633f8e451a72207c1558ffe90570d2411a4759905640222fdc4cb0eb1087610e85fa8b8318a420585c08d63187c32e465f917e29e21b2c3d90882012c271436386c60d9406745bf859e0c0c18383630df916ee2df85bb1fc2050417d86b11d7515368018382887b02f414343778a0a140c47842878ad630142b94079846a01e411c82870b8a102c05e8f710cee3e041774287846a153403cc43d046a08e435180bd0d8201e475f85c506ee102c276830b039e0bba03cc43d046a1b0433f85ff0c4e197c78484c3047239ec35180bd09ea13c42dc821914f20a1c03c465f92ce142c49a42ef9b5a197a03cc2ef00f1153631480bd0ad6153458acdad0cc918ae3fa83e904110dde11c85c508163dc433b8e7b0d4602f427a8ba7027e36b466383770e9204845e58ffb04a912965e584e086ef016c77240798c5618a411c80bd060205040678dad00f20dda21ec235047202f42038d9d162a337c313862b087a12947f980ce894b15342ab84a4887b236c33b8239162a101c05e8d551ee62b146d6807b08792cde7aa89ee9663181c2b94b158c5210142e24ae594161774527496796e21774598493592ce177449a44018bfe37d211ac4011ed61a9c2008ae5046a34b2572c4010bba3cb446d86770472101c66f80bd1f6a37946b04abf9d3e033a4d7c51b093e338a200c401149524b62238e7888032c544d7817f0bbe1a9405e8401047239ec4968ae5061a2afc39487f516332b247d88122925b10042ef892d135e075483b49af935e2c562e98a46935f177c20089af125a08e458a8505208d2c5673d80bd09862cdc39444019faa08d611a84070776152c6c784f905fa) (ReplayFast.packedGroup 6 0x206c35d4287817a0a1c1464629817a0a1c31444bd897a3252314c0610adb062c2e7882a80eb018403a86650cba1a5c585849f01960afc34a456396ae14144b6407582b201d45a8828d80c20a342e78fd4851b23f42858a3c82632c2c7a240758876056403086290dae04c40c5867f1c8a207c14680bd0c5a00bc03c8075075a158c267856d15d6261457b892d118e3fb4578456d89fe27b22b1cda10c1e168a1d6c3ad138504c6314807900c2062c2e7867f1c8a15b43c0881f0f8228ec27f8563152a04c457946d780c2208a2b6c56d1e7e2c22314c33305190e9e55484ff152d0a3603c86a70cfe0d2414689b50ed62bec36b86b51c961dcc5bc8c1d15b50a36353834900f2018476d867f158239143b2881f0d7a0a3430785ad074e0b941648ac7123620944d243a78cfe0e9c4cd8e4b155515b63a08b6d11ca2c22146c6a71db62b0433f8e45103e1af435a87730eca15b43ad8e4b15522d3c1468ad88a8f151c23f456d960613fc4c2454780a630aa296c56d1441101627f893e80c3056403080790e7906362a38dac80c301840c68159017a3a0c5988629080a34520c6c06102b201e419a818d0ed20634030852d087710ec516476b955e13fc54f452d8cfe20346f986a9066a056403c86a7158214b472a444583d611123b4c62711fe349a3adc80d0ed639143c0899107063a8c2b18997137236544d1473d8d42130c2038e6b0e51186e072861a8daf0cf442484ff15b515362498a508a5b1af4203853117b50e9e53984ff14e10da602b803280c3056403088cf0cca093477a42eb89fe23e2030c18d05d625e40308627022e0cec71f85ec80c3063403c82eb12f225dc33f8e450d16207c0308369094a263a175c7c9074e01840c682eb0cfe391440f80bd050e0da60ac852d148a27b41b48cfc8a5b19fc285890511ca23ba175c0790cfe270404b874f0e5a0bac2b9891f0e5106362d1852d110e063433f86b50ee615345228d950666276a2a6c8870a162414285867f0d6a1dcc6ca833311d914b60c6807905d50da62988ed0831b0afc05e85731f863a0c33081f30319018603c867f017a01844bf852d0c4e045c19d874b06d2399c4f4452d8b4601e44e1867f145a1ad43c387731b2a275c19989e9068a1534296406180c2141446c406180f202f403086270e960da4349c4ff0adb141447c44718a0a23ea030c079074e168c03084ff0a0a19fc1a48e450f0223e448288ef068a1532030c67f138227241df82f708e2110c4e28061075b13fc4e34369822e1da40e783691fdd0e9e0ac8b8b06921f2433f83a7075a10f4296ca2d13d2239451043ad80f210f4549850b12110e9e28284ff087a23e2175c9c70a1623aa0acc159074e280c2e78a011c320bac063888f017a2dd41d6852d074e0bac4fc81591406173c50085a30cfe1f6c36886931f3a24b44fe452d874e37f21d6c3a702b2280c2e783ad14010e9e2eb85df02b20e9c2868968874f0e9c353852d0ada1b44012456d8bae17740ac850d12c114b617583a7017a1cf4447836316590e9e1758159074e14b42eb867f084e143421688e3071e24e2296c3dd0cca11fc76585a6875b3edc17543a782b2141c21e8a2685d70bac1bb89fa85d705642eb85031449063631480ce82b315b444483ad02b20e9c17586d103190bae03c86a7112a19fc05e852d06760eec474884a82b319fc44483ad074e20343b58159066a01e448b8ae90b463074175452d95122f5453743a7866e05661d386d102b10e9e0ac88890ada01e435383ad112a40ec33f874f0f56168c7608a0713f225ec23786d7088e27f20acc159031b0634444856d00f21a9c1d688950afe02f411388371285063644480790d4e0eb4467889482b315b444480790d4e0eb444a903b0cfe2a1c544899514f639143a7881f0e5a1eac0ac8a81031a1b44546418d9eb63aa20acc09709560e9c1c78443088e0ee453f875b098a14b4088815903190eb635380bd075a1f2401288890ada40ec467822109760f8c44780790cfe24ec4a1c57f0cfe20343b585a31416365435084c31bfe275249dc99514f622e67378280875b01e444488b9075a1aa44df8f270cfe2cdc2528ae492471ca4739862a923f0744088818e917322241d688b911123c9c33f8b3713fe2b94472c80d1be633f41a285631c9122e603c89be875b01e444486a70759222644485df0bba15b405e88b90a1a23a44b148b9927622e444485df0bba15b403c86a7017a14344b188e5159a248c4b7891304c21a8436884c30e521fd4104833d062a0dcc08f83cf1b2e30dc01948e5911215b42ee85df117214344b1903b085a109c03c867f123e1f6c368869312ea25445668fd711c924ee19b88890bbe10b428684270bba15b433f893b2076258a49dc93b071e239248fca8f071e2672474c57f0d42130c3fa8209079e37fa45cc8890bbe1434283895a911322242b684bb111e15fc46780bd0d42130c00c84dc911310f439e44098d42130c394862b081239aa3a0ca751332392c553473d8a0e14342ee89568adb0ddc4fd83770ada177c514457582da17022b6c43d0d8112961a2856c875b0ccc19042f38a1a140c4a142eb93ce177c4fa413b9f8a035c31b845a80f304ec03c867f0e7a12941d6891f05d60f5c5c582f30dae167c2d18367111215d43a089df0ba609844f148898b46))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c32243078e521fd42618e73060d256e1ae8ce312b6404a533c67f20e914e61e7853894a33b4c47c4545996e18c434d8f490a8a20fa524c6211f89247e0f5891e945334347df48ff9482141c503474191fe1d042828b1e8eb31d6456744098e7a1022513c4bf00c127fe7e2871904d6033441f49fb9f82062a170c54b05c10dbe34f80c906de3d72170c2e10ae1254e3188fc48c732e642b9463792a6111c49e44fb89da10e2265c6390c6e033a21dcc3b022631221b0c4471acd09ce61b827286bf0d7c7dd424398c2101c34e84cb0aaa1b2c2e4843b09f60d8412149df9b0e01824ebcd7108c1190e1f085a48b2316446eb42e19ea22ebc32182e093ab08cc11b893293771264363490d8bfa17dc31c8460847b08f4658890c937300cc59380fd09e91bae3758c75178e051c65649b58a623a624d6c4bf0d2926a6351823910f9114e1168453006516de7e08f210ac5166633485988aef15dc2db4823893e30421cfc39f10450e9e344868b074d2696310871c934718c438e48e58cfe2f5242ac67f11c90cf619e88551585267630f899892ef115469f492592ee24940ee89ba92fb2e4c71a45358a6a25f24b1cb290a1a258a492c92512ee26a2226c44d08aa30424cdce1f0f0125e628289789333161c7784997976a051c5d2496f92de239a177c80b05dd26563598d0a932334cc0a68cd28dff033437f436b9c2e0daa4c7c58d08a72a8c229433d95b62c1c19e8aae930b0a74162497996a62d624a1cb3f128525de0eb81d5160925d62e6897288a31764228496b831625aa4b7c95d03b624922ccc6810b3125b67c585870c3e35324b1c9651b6e255a499c26b1265256e15b891688a7114c2fe415b88ae056a4a5cd65170514065ac89730a022dea315c209075218aa411c03d104522966ae88a5006521163fd88450e3125265eb8be504ea2f824a1cb3d162612ac597441988322f6248bc917073524fe0a78cbe927732bc78380d3189516c649d85ad0b62371a49dcd7b0b56361220ccd7b083235fa499cc130bf124a6151826a923f07cc30540d581aa39da48dcd49186a09e46b74917817203240fb491581b60792489c4a7168d1f4e14e864289930f5c26446d98de614e656486d88a571f4c3f085390a551f5634389048e07204c7df87d50e05244676d8fbe921f3a3c2b9490d854e1b22485c061206924260308f208837132c34e841a920f13147bf8cce8d2b1a5435d89110a1a14145438a9904121cf47fa83b9156e165c559469580c21aec4848695075a3c8436889148d2b1aec484806112163efc7908689122a243c36886d7120e0f5c34a490b8d762424030890d1f7e1a24343890f122a1b4436b89070d2a0ee451949098a0a1aec48483ad00c21b447908a9e9213018435d850d0a1624244858ff50da23c84546490b9fea2a02484c0610d761434285890904121b441dc8f2114662ad2484caa715021cf41048f61155123fe3a0893285d70bac47a45ef8afe17ba476c959095624e2474cc690e42048408f86f28ab7156c79948e39e4e2c82466c26d0661208607188208f5737e43d547cf80f21f3a2ddc57f0b752256353889486431a9c19048c781ca420a2a0c4870a811f6e07187da8f83038c3e0416781b6059a1ffc4d907fd019e0e38066911f0a6c8404889890624a21d9c02f0765212602f8c7c906f013c59c4825899637ba411c41916b520761558c32903705545ae44c1835e13022a0c1af0a811f6e242881c8f8306bc81143df913a0f7a3d5cd21130510466e08dc5082237423b4c6a1080e130c7b7475b8d4e385c27e47598a0614344a547418a0614344a44715900e1e1c40286e1056640cc78746fd9c2e2a9a36bc50711991af61598ed68d77018470b4695880e1a842618e6b0e9116260308fbe8ab301dc2ac8ade88a3416c4b14243828600bc22e41598b122a6a030c0610486056482c8b510d2a174c228469580c2090c0ac905916a218a2121c1590486056403c86950bb211c439e8a228d2b056403c873d00c218a65248a288b13141448942439dea1a847a38243119d14be520850b120111465698a248877101c350852f1f1e13ea202c5d910550dae55384ff15290d96261836a86c70f5c2d342b9880e2b12152c55b1cc109c62e78a4e842f1a2c3448ab080eb29ac53b406180ea3bf40ac836300c209c403a82a5058201f405e869d098608241b283c71daa085c5ba42a580c2056403a836304e201e435380bd0d3a130c616828d203a0dac18a8ed505720a94129406186c601d40ac80bd00c21c544a08efd0c5e19dc1b5c28d0d3a1012030c36300ea01841b54405819e1bf42ad84f486d71a742618729203a1d621b1c9410c52056405e862d00ea3bf431784cf0d3a033c2ad813d09e90a36814860b00ed0a1e1b5902881371a2c228407580c204c40ac8075050e09c404d843a84e302f438a83d706c619dc2c486f28137018404d81318cba1a5c24f856a8137026c1438075066a01e40308edb02b21a9c33f80bd031604c43168e19003a00bc6e582710142391440f828d06e60c5453386bd188e365c2d6827704f235dc6d4823f1ab50a363a585ff0d4e19fc722881f080a2d34146834b13b50a3648585051525026e143807500c2056405e880901361bcc62283d3140a0cdc19a86a70cfe110421b824d17e619840b685ff0a62) (ReplayFast.packedGroup 6 0x166419986a997160c822ccc3ad0bb20d2450c415986ca0eb42ee859302b20ccc19083d109c6243c23f415986660eb40ac85d9069229820acc3ad0bb20d2448e8f37103e05642b5834b1f3d0eb62cc83ad1e420d947df868b1716271c2838b24875b16641d644fda06213f2322cd0d20690eb670b83ac8b331b4451443998f122ffa1b2c5930b320df41cc864506ca1c146e146458b320df41cc85d903b2088436986450d523daa322c69503b215f434a85e5130e272c434886703a6191230fc33315b916661cc85cf0bb201842cc89f50d6227c22ccc3990bba01842cc84f31e4e169e8188f6a8b330e642e785d900c2224c1a480611ed6161c2ec89cf1b8619fc2cc833313c5166677990388afb31ac30f8587047e3dc2252cd8d024510067508ff08733076411085988487110c12e85fc83b3090c03081d9046a3f543688f21149d063e653818e8487090c0ec82351fa9090e3688243046a07645278f2100f219fc4e4868b0732416452589a30bbe293c2008a00873326941cc8a4e88030d1420089988817085c7df4243848608d44f781d988160764508850b11e5076620581d90da228720ecc91903b1102e0ec807908120ee410481d9094a1adc03c84090772102c7df86891e8e15f2252c1d90b4e0b3c03c84a51e4219fc20483b9077a2c947df866b0d12295c4018ed10ede28e42988e030b4512960ec807909491c0e2c38a788c8341b420445a784860ce2252cf210b4e10221ccc68b0cfe12920ecc2430d2a179411a86a707321c0c0ec85d90b9e17745a18aed151e26c445788ad112a161c0e98641169107660ec870387321c0c12182350bba2254382c5cf0bb21a542f28f6b139e21bc4c589f510e2161c0e9864114c11c0e1cc823508120ef444a83b91e8e22da1b2c5dd0b9e02f434a864b0bca1bf438187050ed20d943a547698b9e1d2c3e4818a8e97267452b47058c96179438288551306217443081d28e0b26744f84703964a25ec429884f03a6279a37ec695137e26744e543658c4218bc7a2836483b3385c4e041d38cfe38d41a28e0703a607645338e550516124c38246a98bba22542ec8695139e27d44d1899914c217fc1a28a66881319fc381439988121a5435883990b9e1a54322c4b914ad0e6634a86b10b9e090c33f89f10732272a204cf210d2a19743108e1713a5101628386fc8487102420286450d5208d412184090c8a1a9c415873d12c5191620482350486101433f874b00f20c341ae8ce30bfe40a43b48e450fde3f043224769857e0e6c4a088aa8e9708d420484050486085c3a58fbf2086142c541474b842e3efc279c4b900c1090e202840909e6090c354c35d061a08e46ac86d711b63c9a121c409080a13cc44386d71e4e090c03085d90d522862121c4f3080a102436b8f271e8e090c1dc885f1466168a279c40509e601842ec85cf0972294a279c4f3080a19fc45b8ce30bfe1d2c28589011ea623ca3a5c4090d2f3f0451e44f3857e101420488b7061a0d7428d839b038625040fb4405881208d47ea892300c2173c2ec88930812248c2e785dd09e6018403c84050d2e1aa626188830ed2041c3b746978b9e08d482c867f101a37cc35484090e9617fc74c85310d2e28f4285901f129913ce03c8061046a2254279892e92473c8420489bc912729842798a56880b102449182351126101450c4923881208d444980610e96187c2b6437786ee251a204c93108120c3449186a504123f0c3fa8729078e048c016802701fa26e44d58549157d248e4988235124524c62049069081201e4449491980f23c82488c2bf201d224e79088e288130d2411a88931222102482c4911922208d4238491186922444449445192f21142488c5d90c51224e11a889308123c8436888e288e311c451148e3920a141451648b781363efa449c6d1122122260178b70845f131c11748479f121ab21b2cefd06c920de5bb81268a9b0a5c2a6483581c631fa3acc3a1111116f62de873c816b014405a445981021162066c0cd181d1d061e388368d2f29743bc464596d62df44aa8b408b6f3efc3448a468b4f0efc51645998b323efa2beca15077e2892205c3bf077a238a1e1cbdd07f10bd6830883485bb3234262880319b20b7211ac8cf026308d41b181310c8908d617a820905ea04c411a89ac85eb04c436042358afa2c6a098c6d108160d8c4d682350262102c1e186a504121ca43fa83cf023e1d6401480b3017e211c03f82c5116e095417a825a8817289c2db4131897e04c211ac40b046a26b41b186d10b4d102e513840a8a73417c748858107c614e2170c5810bfa331c7e24235897e0f0c4d68a27046a27ec2058f5f05c108d611a8645944e27ea11ac4bf07863e944d68a270c8a168433282350cee3acc7c08fa1128209440fa843f0ae2100c2a586968c8b19fc498840b1f7e0eec7af866d0d120cec61d89190a0a2b422ddc5bb0b41102e7df86871dc10f0e19b89ad097e0f0c5138d6b06663e641868fa0878726b420584bf144e0c3411a825307862cca205c8cf081626b43538d0b0b4f15f458d85a6881726b483483370e8212fc4d6864508160afc3a04759879e1b62205c40b060d191651386448e830cdc3a089ad061a403418347418d4e342c1a484bf0cfe24c43ac87410d0e180c7ad8e988c8b3c843ac440b8d4608e474a82b71126)) (q (ReplayFast.packedGroup 6 0x1a7403b81ed03ce0a3421b414b85920b94617831e828b240c0b482e9028a0c6c0a583d517490c6e0b4844f1a22347c6928279184e0e9c0cb833306363392227c169089e343c13d83d51849113e13b82751846344c1d381970666338418dc31b13c9051609786eb028a052c0a38c7104ea31ca0a2c12f0dd62e040a28bc504ea2f02174c9d114aa1a44115833313ca0b2417487650fc2199452f85a71696293425f85a287ab0cdc1d3c0511df6048c05c8b5485230c4c1c3830d13a2240c0b48245049209044a48b33072a0a441d3815107aa01442278a63066e0ccc5a289e50696335a227cb85197910de2658f5c87ab320c647827519250e9e148814b12910c0e1868313048a0924120822b149a23ec4e4809b074e1aac3fe8763060605a44a4814b072a0a421d3c2450cca41621adc7cf0ed60dda181c2e905920ccc4ee42bd857a0eb45138ae1148d0af61a48a5e8523345c69582751a45091e043829084070fc415e8247049a16c46af8d830406374a15ecbed0b562faa15bc6110895087632684b28283417c351830f0b02417c01483330d4a34dc0a085c1099a3b7c82f862d061e00a40a08d6d0b81050629c8d0a80f70af42278337057e0ccc03d84c31716050460f8403068e206424b821c8283130c199858d0aae2e9a03dc6a51c860afc15582b700f60d6c0a08892856f1da478b885920fe01e4723407b80520af40fb830d024e00a463b86a51c86325c2b382eb148500a603d835906b600a474f870480f72b2c18686a500520c0c15b81eb00f636d47d784f7046e1254067407b827e0c3415b8333066e2b2c0148303072e0f5411b872705a202c47d1856b09da2f8c03d8ccd086d01ee229807b074d0f565f7856a856f0c3401483d5060641a4565839b056e224c0a080cf092e16fa449c30d066636d47bb906313a900a6014830d20be006c11486b3066e31540ec887486071a9419983030cf619e476f4303861a1a9456587510606050411b870490fb37342348c4c90e321c42d045f58e322fd459d42b189260a2c0d782b11e9d17c634485888aeb36541a58d1a89a3018469741ef999a15aa0c6c0911ada0634206845b0176032c322418d8cca0afc26881ef031a17d46608d6d012215d419c84d103de06342fa8cc11ada02442f8428191b20a0447945f19bf61702268c5a10be219720f7c87d0b4235b404881ef09a121f66b686770b023c3429444d39766050a268c52909a617020f7c55703dd0cc616a833083df125c0488dac831b0244332865d1d0a12642f8859f0b4220fc02d818d0a4a07bc2b7418d831a14a411284d08d9b084477146418cfa084c0858cca8c6b110c504897b13f219fc17b45f5897235b422e8f0d09321b322eec0fd0fee2f2a262c5930d4e190405e806100f217747c586a110fa085426281d30be9131631a84c509c1221e311865c910b05340a78bcc90e30cd4107826b17ce336c7c84461841e08a2066c0d7019a1182437c4070d4239aa434c4e709de084a433c46d1c1e3a2242fc48308ce1f9242dc0e51e16119462b485586562e5a247ce8d0f2e123c42d8c9a90a700f40388fbd01b63472427ce731631208e1698e388f9f3114098476ba0ca04c23b4d07f10b218145d6474b910a235a385ccd51a86351c3288d2a8b9b1a942e64053813a0074029870a8e0b411406746fd8d3e15441028b148d530cdc4ad46a39b0e12fc69b83c90b81191e2bd8c4885bb200c16e8b1a8c4b3f142d141098afe3a5411c8a7d093a04243128c1e821308e42bf86a3021229f48068bdf0b810c8e1148ff106451916405865c87e71a8c7c583f310f918ce33d82d105a6407426e82ef024518961ad814106010f5615f83d51596202c331461f82ba28da2e6c2d31f61163606580c90c8e087422d80310b1a24ca270c2ef07b304841ec84e08a370b4c07e851a8b4f297c2e68a548b33250c5bd8913167914d6528850b1d9d146e11c8e8088f7015c114444f8ab6146a035d05500d510e6266803287ab07ac7ee43a787aa10e2177c96717ed07be078886483d307a40f782ee83a7056434a83a703a6315432e86250c462cc20e9c1590b26113c0e985dd066a1aa2228cf011ded113e1d386950d4e164c0e98d0b133a15b2177c1a108f6024422782ee83a70e9c34a84b91fc6074a1d3c451074e12840ac445186ee0e9c34a8c5502b216640f481ef0b4e14d422845a7874e1b4432244518bb21a9c2c984508b3315cc1d345358c66266227ec8230bed0e9e2c983a70bba22542ec8534874f0e9c2c98b8b112a143452843a78c8a1a543538fbf0d1613f41d3445982da116229acb8b14310eb619b815886cb2fbc4dd41d39d8e1aac34581d285d70bac282850b1441074e557876b0a0e2e2c54641598d2a0eb41b285dd0b2622542d3853502b20eb42ec83650b9e074c34a4535875a17742ec85cf0b31074e2f28871131621bc0e98a6082b30eb41b285d902b227d21b2c69509721a541b2899d02b21a541d685cf0bba17642f289e7137e25ec505884f10a6074a1b2c3ad0b9e056434a83650b26187c4bb86fd14ae261c518843d0a6a28f237ec43d1552142c3e7461f8b9e27c22ccc6fd139d05660ac83ad0bb20d242cc8aba82b30eb40ac85998bb201842ee8f270972173c2cc83172062187a2ccc0610972170c7b54159875a17741b2859302b2) (ReplayFast.packedGroup 6 0xc1b187db0f621ebc74d87a51d4a3c7c227c0e7186a03b468c8c6d190a034405b8099089e05fc0c185150aeb2c8c67a456981da34640738c351afe11b43ed87b11d363f4a29cc661140d13366b9827b1a91132e67a8453a00a35f2227c0d1016e31b404c88c3063d10de0738bd91af60d8c068803d00e21b9c6bf84338f2e3f4a10ec489043909c61b18d7f01a2360c79586531745000e001806f9afe36042b28d1901da03c412c40039b02000c6bd806f186a09c468c80ed00ce0e9c6be406781da2f6401b80671afe121c1b1887901e235cc6bf836986d20ade13b8d6e84e3020c0318d7f090e0d8c06881af056e20d474e827117b203bc6b983d58ca6360a15bc0671afe121c1b182b717b203bc6b982851ade0c4c3d88e9b07aa3f446be43d5817217cc13d841f1a910da6232846d19ee0eac6bc42b7835e35fc243836301a202ec13887b10f8e12c4232846908da35f46bc8ceb107d09c601b83631d5632e2033c0631afe121c1b180d11b0a019c6b980f11a3209c46be83a308d212c44c987b10f5e0da43d282b684e336140338d7301e2346403183631afe09c41ea87e30f621eb41b481ff0c2a15021eac0671ae603c468c81af1afe121c1b180d10176182430688671af20da43d887c7096214fc2328515107d0da61b182ff9d363022138cd191b0a020c6bf8363106a09263268d8280cf020c0318d7f090e0d8c06880bb016e0a2c32888c7106a1ec43d787ad1a323aac75287d11aa21f7c0768067037235dc67a8bd9074e32fc01b8d7d020a09c4232846d028635e417f90250426332a037c0eb01ce0962033cbd918b63522001cd7f1b02121c00180671afa0ec40378c3501ce03ac5ec8d7305160a141898d851ade1ec467b8eab08ea0f52037cd811afe121c12486f70df63aac3db83131ae603c4077806f17b109266c0800300ce35f41d880b304922f6407780ed1ae6346414582851b0a35bc67b85f308ca2fcc13d8c6d1a92321480b820f06d109266bf8487086635cc078824888670d8c18987b1070f3aac795424980ce35f40568d7f090e0d8c068806f0dce1bc40ff87b719e503760c18cf480df346401b83631971019e6bf848706c60e1c3d887af1d561e9475280671ae603ac07880ef186a34645ec80371971019e1b18d7f05120a2c1428d771b0a35bc0378c3508d209ec6a4820f00ce35e402d8f2b17b203b406e82491a31019e66286ef0a2a145c0bf806719e9037605d80b3075210d401983511c5a16e4080406f9ade0d8c6bf80e701d22f6468c8d8301ba30840378e371a921b5464243d5884a35e21c3c3631afe03442588469186a03ac1ea8d72800735fc6c0848706c601cc61a80e701d603a46b983d517b234646bf836301a2055c02e87b10f5a3aac260800300e10c4e1b183d51afd01ce6bf8d81090e0d8c068808300e632fc02f81b9062501ce6bf8d81090e0d8c06880bb017202cc1c38d1901da32645ec8d73006e01cc37883ef8f6e0f566058d82874f2f6401b8d7f090e0d8c82643879b0206bc0418d7f090e0d8c068838706271f4461c87ad0a2a12c4232846906250e1e0e8836300ba2f6403e857111190d8e6bf835b885a360a18fcc8506370a9c6be431397ea35f2181c1871b2621ea176c4171b050ba62198d82857b13b46bd42a782fe060c67a80ff19450a4613d82771a92296c6b74271813209dc0bf8bfd1add09266368c84848b34645ec8e3702a239c46424109861a0422087cf51175e21946ba810e84832b24393423d987a3e1a115c68f0ae905d6533864f0bd905166b18a0a826314947f340779c3a09140a28077047a08ac05e8131048227dc52a8a6302d2297c6a0868d097e311430285a3143615ec4968c491eb237d451b825d13a20cec19f89e51b4e05d43164245847a08ac09882411c3a0d8c0b4423d848a1992115c131048a38745048ec30491051676c822b0482051405e813114123b0c52f85a10ce2161411e86fd12061424521422b828a04c41208e1d06c629541208131188a286c122822b0493199452f422b848212fc2d1857b0c0204c403b89f7048212fc2d182b31a8228ac1f787d70d6a314c2f487870956111c1c28a43113228da0f3c9ed056629020a2c131028a38740b4c5a71499051609882450492051472982f105da08cc6fb8569141210fc2208c51075213942c8414580ee3b72098c245048205140988061144e314482c4131828a1a9c03b824104560c5417881690262079c1dd8fd483cf24d40f388fd0a160eec51e41e78d123c142cd41698456090403b81450d4e0c54178835b0b6e05a447e86890b3620143e689350aed05a603b81450d4e0c5417883bb028a1adc0a5c50d05d62e2c5924145828a295c34482411f7e289c13841458d4e01dc7908079062901de120830d00ee0eb41ad830280ef0c340b48313048a0924120822b14aa274443a8691070e0a440a282bd03ce2ed40df903d066602e44f2807702960d2c53141e7866e0904189830d052209241228387028a03a443a8b9900a60c7a03bc0770776405415381e703ed0af61208249048a0c340b48313120604bc1c38291028a0ba418d82bd066e2e64622831f8cca169c181431b932e300a174c9d114aa1a4443a822b1d1e0ba4531833313ca0d2c0a542bd94123b0c15e42e980ee1a74153823d03ce007e00f900a83cf))) (q (q (ReplayFast.packedGroup 6 0xd46c084870006034405b8565035e03bc6bb80b1197e14f43df873b029a0782083c46d1bb21bba077c0351b0235fc06a8c35020e1f041bf8d7301de3f345ec4107806a36040d78d7f0aca020c243836301a21cc439d81ff0f6e14fc3f184b10d6e1ae432584691b0a228c6be85f3051e01cc3e880631af503566bf80351b02121c00180b701d603a46b98d190aca06bc05780b11aee0dfc3e0873103fe14f2058c10705f2050a057cd7f006a36040748d190aca039c0688cbf1c6e355c39a8eab01a900ae0158cf48077000c33c86750cf602e413b81ec806b000c6bf80351af202bc0588bd91f7a1b9c37686f10f2e3a343c487370f6e3f4c6bd84ed197e00ec7008d7719ea413c0db810b190a09c468c82a795fe14542928cc51af909c62b38d0710be05fc6828d7c816302bc01a8d7906c635fc06880ef01ce03b40588d73186a34646bd84ed197e159c0d58303190a012c13886f70df23a4c3dd87371c02143c6ab8cf509aa05fc09542719afe1bbc0bf818304ee33d46b78327025902be05780ed1a3202c42b48d7a83c7053465f40b1806a35e40738c35008635fc2368fd30f321e94752844e815f00d46bc8d7f17b202bc1cf8d7a815f13b449f40359afe00d40578485090635ec6be84ed1b0632fc058830104e22f6449f81e284e335dc1d4800306c635fc05980ef01da013c21a8d730736346416a8ae306fe194c425811715cd078e00186790cea19ec1b180d1017602dc05c80b317b2078c68c834f172230d46b98eff01f209dc67a81ed9ef235ba0f1cbd91afe159c06a86e70dda3a3439b87dd1c02341c079908519e903565ec83631df102c66bf8035090a35ec2768cbf091236146c1836301a203545ec893f03c600ec68c871f1d26159c3de87350a26305c03c894e806b00d400180d517b202c40ab893f02aa346417c8f151909035600186750cf60d8c6bf80b301de03b40278d731a32159c06a84f7075210d416a8ac915c6395c2d486b70d8a186c6c240b1806a000c5ec81ed016232fa0f6c1e31a320d8c01d8e250dda3be201dc1e31a3206ac00183631afe034477687dd1c020b6c0028cf517360df401d41e380060d8c05d80b701720d3c61a8c070dce3a3406a8cbf1c0233d4426832b10aa07b42aa8db081ab000c058c2f9020e057a01ac0030cf219d433d8363017602e40598d7703c630d40588d1901da2e445ec8d73051203540d981b719ea32fc2768d7b006a301c37387971fa235f432084cc806b05547c78c85059e00d206acbd9006e020c1b180d11e0d02c66bb81d101622f64077804f073602c45ec80ef1ae60dfc14481ad03c630d4041800306c635fc05b80b30ace03540a9814d190a32fc2768e711af62b24031839d07850356041882f01a902c60d681e3186a020c00183631afe034402e80370ace055c01d8cb90dce1bb474687d10e6e0a3c1a08bb11a0e305467a817f197e0cbc05841e39afe039c07580e917b235cc68c837f035a1faa01dc56702ae3c4c65c40039afe000c1388c35054e35e401d8489090a120c6c28d7b1afa13942758475104d00ee1388c3503c62f640748d1902ae35fc2b380eb1ae600ec1ea88c480770a9c6bc8271186a03a468c81e317b2000c6bf80b3000a00e401d8c851a920af46bd8167197e13bc27385dc857b09c461a80e91a32078c5ec800306c603442768cbf03563bfa153c1e317b209c461a80e91a32055c6bf856701d635cc0018363086e214c37686f10e6e1edc4638d85062602bc48a837d06fe35dc3628b351ed109c60f18bd9000635fc1388d79054e24fc3aa82bc854f09c46bc831b016602ec00180b9054e34645c88d7303c62f641b18d7f180e1b9c378827b04ee1e243db8d491ade1dd420f8d850bca17cc7be8d7c84e30c6c05980bb000602e41538d19172235cc0f18bd906c635fc1b48c070de209ec13b87b71a9235bc3ba841f1b0a17cc1388399890635f21b4c0b30176000c05c82a71a322e440f18bd9127e055464280fd09de139c3fb831f9796133218dc0b30176000c05c82a71a322e446b981e317b2020c02e853106c635fc0688b9508ca11a42368d7d1af20eac7fc8ccd0262179467a831f1b0a122414586510636301c37387a30fa2186430b81b317750c6e0f18bd9016624fc0aa8c8500b20c6c07e822c863f000c6bf84691afa02cc05d80b9054e34645c883691ae50c6e05b80b300b203f426942a783c62f6401b800306c635fc2b38cb902ae1ba437686f11d4a1cdc3db8bb119ea0a9c6bc831b08ca11a4229431b86c635fc06880b718da02642588c8509060c6a153c1e317b200dc1b18cb90de21edc3748ea51afe159c00180b708da1bbc42f8c6d063d078e00183631afe034405b80e701da30d468c85670a4235e423681e302fe061c0c18c8519ea0a9c5918d7d0a2a120c1cc8cc483c7039c61a8d7f0a4235e423681e31af603b468c856700060d8c06886ef0df21bec39b87b7096202bc3918569829a14e62768cbe8a43078c6bd80ef1ae6000c1b18d7f075210d457184e51b060864329853883c7039c61a808301da34640778d73000635fc06880b30ad235e4027857708ca11a46be83ab0a423fe466681310a2a33d40c181a903c6059407980f9106213bc65f41e3890a018c2b3872b1d163cf43db8f310e6229a415781e28aef35fc24280ed1a32) (ReplayFast.packedGroup 6 0x35ec03180a91afa08c4207807f083102a60018d19037e39c46428f8f19ea06140a180f3005a000406a8d77015235bc14c826b066a0ccc0fa40d5837e050c013829b07222a2c37f869d06c902ce02580031a32360c05e80b3151641140b040b39b0602f461a801b1af2012c05980d502fe321401f85cd000634640df8fab05a203a41d48241009e03ae0aa8bd881d3360c05e80011af6105c1188d7d176e013c5ec82070b62039e14e84991ae9035664286b30e523c5c03c8d8281a32f6401b805907560ea46be8d7b0832415c5a240b3803635e402c85cd009630d40018d190002360c05e8079016200c41d583a91afa35ec5a28fa708d2105c37a82ef07962c4a058c059037e090414d839102c207d445d8daa815f0ecc1d48d7d046235ea056c091063d012e00d8d79000209640278be304a6012c65f8149190a0ffc0568123024e00b41eb8322815b000c68c8149033e3212039ca190d661402025c01b1af209640008be3086a35ec2428d731b06194c05e825300063464027804b186a0134642803f00e608941eb8cdf020a33d40c2806708d235f405680af0d66199450c8500815f0f4c0ca81ee815b19944a24073800634640df801b1af209640008be3086a35ec2428d731b06194c129804f009630d406c807303ee07d42af837d18161ed43b0900108c235ba039c0031a32006c6bc825900022f8c1298d83017a01340bf8c35003635e40258d73000209646c1865317c610d46bd8485190a00fc033846504a608c46be83ab0e522992033c0d9117a0262026c435009e03f45a2812907fe33b44348740809700042078be28037006c023c4231b05006e61a846d0772006c023804b012211e442b404b85562f6402e846d008603640018d19172a021c21288790dd21bc4755855f1d4a1edc37784b302fe192c3cd888f034e35dc63285b504f9011e00d8bd91ae630d41c3846d0f4e1ec413d8f2904ee35246c28d6f041e296c151826d1afa1794648401b986a011c00d804d009635246428d830b2a019c13d8d7280cf11b402180031a32021c033879109ae0f12033c46d01b2000c68c86f70f621bbc258817f030a157c5dc8cf4808f30d4236804301b2360c033824d1a9216540238d850c9a08743d887910fb20f1428285e2808f000c68c8d83017a019c0438c35049a3524039846d17e236040568791008e32241ce8d7d1862246a056c46d01b21ec42b084b0810f12242438d8517e23602039cd83017a000c68c8001037a01cc24084891b5a307c4c28d8480e7360c2ca846d0086036403986ef0dee1cfc3c88047002a088a039c0031a3206f41dc800102fe07dc2af9071096204ac3d88c850f2204541e240679b0630d423683b901b235cc129865300ce33d403984b30f5e3a94377817f20e204ac332907f190901ce2428483090e35ec6be806f9b020ec423f813080cf194c23680d900063464000806711aa3ca42598d7d1b0a121c6c08bef05460ada033c46d00861ec43d787911d4a1bbc0bf818504ee32146b7812708c213542c983c48007000c0f1403b88661e3201ac46d1b5d000e00181531909000e0ab8bd90002012c07e807f12be048c001803502be394c10483c71b0602f403c85bd0482295446985b0806b055c5ec8001009601fc07e895f0246000c0e88d81006a0ffc6bf85710aca0d1c2788e090d3a35dc19a8337067900d607e815717b208244af4003886a0822000c0b3016e000c33a803b1a32000461a80e717b2019c0bf803502a209146428051109d00d60008c3501ce2f640758d73006a360401d8d191afe0d8c068807300de35ba039c05d035e121c83e8eab1df101be0008c3501ce2f6402e80eb1ae600d46c0803b1a3206bc6bf8565090e000c33c86750cf6034405c821b04d63de41948cf51aee02141bf8cc880cf000461a80eb1ae600d46c0803b1a3235fc2b2848706c6019c1f7873a80cf000461a80af01d635cc07380351b0200ec68c81af1afe159400180d1016e1f040f0837f1aee0be41224001806a360401d8d191afe1594243836301a2020c03784b10f5e1eb43d98ea50e6e019c3e080990002010401b84c11a922f6412682ad1ae5019e0398c850076346403380b702fe060c2ba406f9afe11b40378d7880e735fc01a8d81007634642b2848706c6034401f8187020e35e40378dd9013101be0338d7f01761194234883f1af900ee01a8d81000602ec05b80b9069e03c461a8d7300de3214039872504ee00ec6b78cf5036a086c135818501ee3bba039c06f190a02dc05c80bb069e30d40768bd906c63aac0aa8c0680df019c01a8d8115fe33d40da800300de084405b80b901760d3c61a808301da2f6401b80f11ae635fc01a8d81090e0d8c49d8289050a35dc6b7832904d501be05b80b901760d3c61a80f10999019e01a80030cf61454294806702fe35fc01a8d81090e000c05b810b109a05dc6bb832f059e06ec6b7806f186a039c07580e917b235cc68c8fcf0aca0dfc39b8245122901be001806702fe042c05b8177065e35bc043884d1aee0a3c01a8d81037601bc5ec80ed1a32061c642804b05ad01be6bf80351b02121c1b18037195d019e033803500dd019e0588d1901da035461a80351b0203bc0568073074e35ec0338d7c81df35fc1b180351b02121c06a8c35016234640768bd90a7a0e1c3e340b19afe)) (q (ReplayFast.packedGroup 6 0x35e402c8051081e2f6405480d1010a30d2068c0e30006000456b80c588ca11d46be8483018902a65ec8d7f1a3200146c0806b1af20144207817f015a02a461a40ad81c6000c01b8c070dd21bb4752873701322eac5d88465099502a60bf8bd91afe065c67a81a90e7100160048005197e03f40358fa71af10016054817f1afe121c2b08051081e000c0dc80dd17b202b474680d1026634640028b6681bb04bc298806b1af2014421a84f8815b103c00180ac81a306e40018e8d03fe380429e8cf50a2a2bfa056c0df0dce3bda042c009000604ac06e88de80d735fc028840f0012000c0428d810ac2121c0358d1901a232fc0968bd91f7a2dfc378817f0f6e02b43f240d1835e038c2438561000603442a0853d0a2a040c67a80f91c02296438f817f0f6e02b42584103800603fc08180ad02f212c40e387b1109235dc749834d026d040e0bf8197020e30d2068c0e300061d7c3df87b30e7612c40688d5680d7000403580af99ea06440de81f680d702146c08d7f00d632fc2438561077201442078009000606d470080af0e3e35ec3de87bf0a2614f428a85171afa2fcc6c18f471b0e15b2035c009000206fc09681f700d62f62042c3b91afe01440048003020634640e18147197e0214815817f033a064461a8cf50dde08047004085801201441dc81031a32051c65f8d7f00062f647de86e71d1a1e24153808482070ee40288009020632fc0a3c4fb025b03f44af410382062f6408ac1ab1afe0024001812712be05fc07f8723133e33d2081cd7f0ace038c00480031f7a1bb439b8d5702fe049a068c17f015902be7138fd2815b0004232846d15ae30d2054c009024d01ae001817f033a0fdc61a405180122652025c19919e900260018d7f01520d6c49580091af601ac1d484d91afe01445ec80a9009632fc1ad80030002159c2b08d191b02126c0e18ae31c5a02b467a8e011c4a1bb46038c35033a07da056c059011a064407f816f025901ae0288bd91afe012c65f835b09aa000c6bc88031f7a1b9c746806b0ace051a035c00318be3ef2028c0a900021df2025cd7f06b635fc05480091af613b46c08561020500260548d7f09aa000c00084150986002407e81150ace158468c8d811c56070c0288f1509de2f6461a883303ee01ac01b804b02fe35e40578d7d016202b2004c0d11afe02a40008cbf00121df45ec4009800600240b38e25028f34647008aff19e903466bf8415090a0fc40548003000232340688cbf09f2155c2a980cf05063b3468c8e2b17b2037c38088c1036e33d46bb8191025a0d540fd40d19006016464680a91afe000408a85670ac234646c08e2b0386014478a8553186a07f406880cf06b2090208acd7f082a02a4081c003125501ae7e9804308da01aa054cb8b04120f1c1eb84d900b2360c05e840f1afe135400180010dea02a40a38d7b087e12140918ffb01e603fc65f84f91fc233d408181b1022a1e846be85b101d63f9c7fc866f1015051e000831d186a103c001843517b2301c376875d0a2201e40ac88e081531bd45c58209078e0f5c02c8d831afe000c08f80a9087e3bd42018103028e35f42348c3515fa34642b3895712b2173c4ae41478dea360c05e800117ea37a42fd8825045a134c20d8d831afe000c12c8d911c16384c6c240a9823e1bd45c58209078e0f5c02c8d83017a103c6bf84d50006000421a8ac51af6040c08a8d7d028e17ec054845d019e364407588ed12d102a622b84990151051e22d840d1fce032c2c78e7109f104560018fd108d21e7461a875d15fa143c2b38d18820724dc49e85cf127103ae075904112c903ae2e78974816b192c2f280bd1af60004067880b050636142d884910f3d02a66c186b30b8a16c40308a54810b380467a404b883a0e8c2458699180d000e0018d7e8037049c091810309b5000e025855f015202146bd84850036000c68c8eb917b2106406f8b991eda119402a84b11af220543d8404b8152006c75c80031a32000405481f7037e32fc00d8bd9028e012a059c4991af902a600d800303423462042c01b000634640548877016a32140a48cbf010a3ff4276856a810b006c0018d19000202a443b80b5190a052465f86db032633d4042843509c606fc6bc84d71b06103c04581f1080613b46ba8c1f1b020a0c6b98487036a158432988b510b50146028819d168902a600d80031a3203ac025ce8f190901065458258803702a400d893f17b1006e0018d19016607046bb81c31b0206f467a80cb015232fc02f804b003635e461a80d901060004027824d00fe360c6a4840f086a05246bd8151190a0ffc020812707a2333c41f8d7d08d23c6a020c041019605fc0b5823104f235f46b783ab1c1902ce0548cbf0096006c6bc8c350006346400080b3127e05245ec8c851c56360c207843502aa35dc14d839106f207d408a8ec482ab35ec05e808700be036404181b702aa36045f88d850b620bfc67d41559af60364041856102a231bc6be815388d241420a8cd850b6219342a640b380063464000830105360e440fa8ec50166045645d80ef817a360a059c3010002000c68c839103ea0cd473e40a9800634640df801b1af2000405981431ce2007464280a902aa03a65ec80d5886a01fa054cc35000634640df80b31ce2321401f8f8f19ea06140258143004e021c00e80d90002) (ReplayFast.packedGroup 6 0x11a47558d7d07562edc098820f1b0235bc24380dd1a32039c4478d851aee06ec12340f980ce0014642803501ea32fc07b8cf501e6012c6bf8d83000609346b98653038a050c359807912e5019e0028c85006a03d465f80f719ea071404680f30026012c04980011a92095c027891b04f635cc14c82c51082050c15c8cf100f609ba01ac013000a321401f8003006a0eac026806717b2014460384650dd239a408d84d501f2095c02d843f07cd03e60028c85007e000c0098035009a019c5ec8c070dd239a408d84d50dce3cf402884650756024424a8de917ea095c79c859d04b214540028c8500023e5c06781a70b8220e40b88cf4813308d428940679afe004c01a804d009600140278067086a1fec50387291022233c6c1824d0ca635ca039c3ab19162fd2033cd7f002600d40268005190a00fc001806708ca01cc08d87090e263cf43de80991b0202d62b0850e81330eac0028c850262333467a85151ca220e468c81b3124e35da039cd7f009600d400983ab00ce119426a80731b060fb404c864d0ca636146b9849908ba093425f40999afe35ec2428013009a03640028c85007e000c25b87b10e1a0462039c4d50abe12ac03940679afe35ec2428013006a013406c8005190a00fc000809900ce1bdc37d8e9b0f6e12c43ed85611a3236041fe8bef1b06194c2d8829d1ae500d66bf80d9000a321401f80031afa11a404c86f70e1a046c1ad801300060014642803f1afe35f4234803517b2013c26a8093046235ec1d48435194900d62178050802735fc6bc84211afe35e40018005190a1bbc37b870d01b2135c49080130069012e6bf80d9000a321401f8003009635e421084d70dde00d437b80131e99012e3258d7f000a321401f804b1afa11a4241835b00cd012e05a83a90c9635fc0028c85007e000c026804b1b0215842438067118a11945ec8bf5009e10d4645404b816a01346bf800101f234642b3804b17b2035602780d481f302d402683a900022fbc0548bd9086a3a0c3fd40a981220014642803f0006301c028846517ea04c428a80a919e902d66bf864b1af612140028c85007e105403384691afa119406c8d7f1af6105424280f9075602443258003000238746c180b51b02158425b87b11d361eec1fe85130a1e16c403084d5093215ac839880b157240940b540b5892e3c340e680b481f30eac27c8497199a3c342ab80b51b0503be0008475188503a683989fe81bb001464281870aca012a068ce9310f501362078001107a0132041c083000a3214001800101ea06e44d08c9d05061c5c4328ea518da3462054c005190a061407b86e71e7a059400081b5036636046bb84970a322a2c05440c581ea306464d40c390fe3c7449040b1817a000425b8c0b0c9a35cc6f88d8480d700146428003039a070c0e48cbf1a3233d40c08d5680873ef4780885e807b109c6c14037807a32e2002c0b1041235fc01b80b11af610542428043000a157c000806b075608bc6be831d186a03640a9406b89b213546bd8415090a00142af80030a1e1ee43dd87970f623f446be80c30a8601aa061cced0ae101ae24b8fe71086119461a80d9096100de02c800101d235fc0618c35006e01ac002855f000610bc60386f10f6e031423284691afa024424a8bf501a2231432580dd0492361206ec55f0002360c6058d73053a033c222898481a3121c2a18d80818b000c2178c070de21edc376873701a6010c002855f0962121c24484831b0236146be8d0501220a4467a8d731762021c68c40c3800635fc0628bd901be10bc22880c2818b001421a8e2b0ae501ae02c8043000a157c001800101e603f407f8cbf19ea06c40358c3515ae35fc05981330e3e1edc061807f17b1030e0218d7f00022b5c002855f01be10bc05740b38006103c21a8bd901be0312035c0fd197e03fc67a800300d6103c21a820b17b101ae07e8cbf01fe33d40d880f3000a157c00181331d26389439a86ed17623464715806b17b102c609380438086068c61a40af88ca11d41cc84b0815b10c46c1404b81a6000c60380ad0dda360439b80c28087010c02540a99ade09dc6b94043833e34640218bd9000a157c0018bb10e6a3aac035c2e9180d01366bf842f17b1010e0218d7902fe0014001800100d635fc0548d19032238ac67a840f086a360c6bd80bd090a013465f81b101f2003c71487a1050608c42d880b30c0d0136715812d1e2a01341e380b104a502a68018004810b06ac6ab80a90e61010e021806b81b235fa021c3b902fe010c65f808500d62f62042c00307ee35fa035c2090259010e021817f000602143ce86f900d602646bd846508d635f45fa8515033233d40d88c9e810b05fc002855f0006389439b8e011aae33d40c88d1880d73f4c6bf4051980e034c1fa40098506033a002c00900d635e402c80d101de32fc05780511afe01ac6bc80850ace346406e80051b02070c00480030002360c0fb81fd102e06740c883ff186a33d444180d9118225ac14185b1093e033a057cd7f010a159c68c80af01bb122424180871b0a35f46b982911d1e30d2068c0fd025102be0028d81038601ac6bc8d7f00a2000c00084350936360c5ec80bd01be033c14188c1015d02160028d81010a070c00088aa810b002468c8085025a045465f40a98f2e3a341fc8013026502166bf8d1900d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec474d8064802b05fc18e400f807232e47568d06801700246be800b090635fa005c00b05d22f6403380151869002e0058d85001e35dc0d68d81001235f40448005190a00040158bd90072036c65c803d0dda0a3c39b89a700d6159c6bf402b800a32146c0800b1b0a00040078d77006e010401f828f134e072467a818101ee073465f81ad000635fc033856716c630d40428d79005635ea020cd8100c635ec02f8538807f003c6bb800100ce30d40248743035a00246be80890fa21cc400187231afd002e0058067186900f602e803c8017002c174801517b1002e0078d77052e06b40048d7d01120014642800b17b2017401c80db007b396c65c400b801635e40078d77052e00ac6bd80631afe06b40048d7d0112000c00080e30ace1c1c7a787b7007705fc057831c805710d443b400b801235f40028c8509ae00ac02f800b197e00f401d84671afd00ee0048d7d07420014642804500060f043c687930f121c3c224811b0a2a05fc0c08d8919e900ae01e800f1aee00ac01bc0e31afd00ae0048d7d011206b414b802b17b20e840028c8509ae011474e8791078211942358c57186900ae02e842901b6396c01b400f801235f40028c85000600046bf806701c6159c61a800f17b200e4021842f197235e437880550f6e02bc050400f801235f46c08d7f01c6159c0338c35002a003c6bd83a300da000404588d31b0a00ac1018d8307f6193474d87b114d100ae0338c351b0235fc0718567002a003c6bd80490002022c4698d85001235f46b98deb01c1003e000808b11a636140e780091afa126c00780cf170e0a0c14d8d6f1ae6231c32887b50eb21e3c6bc8617075210d43c54015881e21da007c009000204e40e78b87024900360648d7f17b2037c02e8001008235dc0db8259010e2e846328d6e801300140078c350056012400680091af211d421a8072801300ec0bf800919ea00546c08005190a03dc00184d712421c4c3de8d7f084202d201dc00f186a3ae4015400d801e30d40158049000a32140008d7b0076027c23284751afe00346bc403b802a36046bd8005190a002467a80f7001e30d4001817f018603bc6bc402b802a3604221802b1afd00560028c85001e30d400a84751af2135c0228d7f084211940048cf501ee000c0008b95007e02740bf892100761c2438887130e1e346479e87610f2a1bb45f783c51f7a0a0c2c98bd9009609342308d731ade360c0728cff0ca6392415a404b800a003c61a801508ea35e40008c85001233d407b84651afe00fc04e817f00062484022842109ae1c4c3ca83c51a9216546c1403f800a3214001804917b23ef43748e690239005624b8005190a002467a80f7001e30d40018001002a35e405180a118ae05fc0108bd91242206c22d8709014e145429b403b800a32140048cf501ee06a45b18d7e802b003c0778c34801b00ec7e44009801e30d400080091b0200340bf8d05003a0272006cd7f001e30d40048d81092e14944218d790842001464284d7008a07240008091019e000c0068cbf01ea248438487130e9a1e5c3ca8fd31af62fd45e484650782005401f904b032634642b38820807f1794141831704ce098c6b7400d801e30d40048d8103363f2a004cd7f001e30d42218005190a000c2b0802b009601340c98d19035e038c0f087351d2639d465f81c5001235e423a8c568013038c2b08003035e078439d87b70e6a1eec38687310122110c0028c850002108469d87e30016003401f800909810136025800f186a110c6bf802b000a3214001816308ea35e427184d711b9012e6bf800f186a05fc2218eb900572f6406f802a801f0014642800f00a23462007c005190a003c67a81850025003e221804f009636042928bd9009a35ec20e81c3092e034c6bf801302fe0c647e58e23001e32fa026c443009e012c6c081c300022f640488005009a33d4292801302fe0c640bc817b02160ccc087404d8762034c0028c85030a206c054804d1af1013e055804f1af212540498005190a35fc009846d02fe061467a8099197e01bc06c84870105013e1d88091000a321421a804f00261fec3948185102233d432f857f005a042c45240ab9af602ac0028c850006000403f804f1af21d2420940ab881e35ec0028c85000635fc00980d902fe061467a8099197e003c0558d810ac202b2055c525092e02ac711400f890a001464280030002157c0568d810a4a2fbc8258283001e06dc1928d76815b03d424281b9091e1e8406287ad0f7212dc7f2851281333f2c2b587c480cf00146428051830e004a025cbd901a600ae6be8005190a2f6401c805d000635fc2178561090e01c446286e70dda1d7401f802b173e35e201fc1ff0f2e121c2b08d7d0006125424c8d7b1b0a193460485b30c0a019428986090d5614ec1d287df0a3d00ae6bf856117b210bc2438003000a321401c80710de21edc25884650dce3a3473a8cbf0dda1d74048805d000220fc28a87790056033c14187df19ea041401f83e51dce332c04c403f97b235fc2178005190a000c01c80710dce3a3473a8cbf00561bc43db8561090e10fc0588d828057001464281bf038a00ac68c40359e4a01c2009c0f904b203e45ec8d7f015a03e45ec801300ce016c0028c85006a03dc67a808d01ea32fc00580f3009635fc06c803f000600040288c0708ca) (ReplayFast.packedGroup 6 0x12e44824089a0ba3efa043c8f9010e1a9c04140878bb23cdc3ff859b1d8e23f44d18904810b240c04288fd0b2e0ee41df820911e90216481808511ea13fc47c89a30105021604288f7120617643098408810b1b4447c84ab1206176404285ff0c62168c2bc8360810b1a6c48185d911de1b2419d8784810700f4368890480e71c7403085a30cfe23e436e87ff0d5619ac28382eb11e23b445c58d4f0a6223cc70188f680e3240c344890a806b240c48480710bb2173c480803511f901c658e890280df01bc4ef88f311f212ac46c8235044219fc5c7827f0e8a17fc12e87a91f8a11bc2f385a280df23e417583d71da501b67fa86d111e22414035c5df1e41019e1eb874700cb015c00d405f80be3fd447840638bfe181478188fc80bf018c40286e100bd018e2ef840f0a6a1b44763890480bf23cc25485df0cb60acc19b88ee80bb3edc1bb405591e6362c47e868900aa1aac3ff87e107a6281422182df1b0e168a02ac5df0ba6176447888fd1b1623ea026c63712e100de7e0886a801b168c3078a62800315cc70e8037009a15ac6028665011e022c04880bd18aa092c11f824d00021a54458887d1ba1000616d8dd117d631346cd8001085e0032028c5830b4900de467804d0cba15ac6028037077602fc0608648809b199402a80f1009a0e5c2c0905f0b3e388432e81e9079a191469f8339038206f402840558b02013482f856f0cca167c710865d057e0b041e684b91c3a19144698c3d039234fc19c80518be60cc2027c93d012e239a026d05f0cca013438c86231f8636b2026c665009a417c0278fa302e6056c6d6404f910e3e12026c581097e19942cf8cef17ce0b82025c1f303d60d7c65b80ce809317fc12e8624808b153c56f40398c620d7c2e4869b0071010e7fb8234803318a429780450032292c10483b90da2298434380430ede21cc480850d140e18cc39e40438b4601844c44019808a010c43982350afe082439486a1079e0062022ca530d1219fc0228ff5140e175c76440458d4e294c34480151f7d010e022804314c1011679080791f6e0112023c5451b0d010e02186d1148101160e98a4a8087157c5c588fe807700ec480403d9212240a01dc03d1ca600ec331862711fa240c344803d1206010603c8fbe807700f4729803b120500f601e803f9db2240a01ec4b90d2900ee3e488fd0d1201e435587ff100e1e1c15f88ef0972168c01d82ab07020e1419d87ab0a4617fc29588fb07be00aa01dc69f105215441028dac8073254c44b8880806b161c4d4857d0b4223ec0ac84c511ea140c4ce88f0805723d447c8e1d1a11008601880210451005682c81688027053c5e1400f868a229a006ceb51e55002e04780bd11ae22c461488c920ce111c3a58da480131564730400594aa29b45868dbe800737446698d330ace06ac5e98132800335fc6c18005190a004c5ec8039001e002c68c80091afa000c24180df086201c437887b7000232fc0df84ed016215846c040018006004c5ec8d8308620014642803901be01c43738e8d1d5602f4007800b1a32000464e8e01037233d46c0849b001a2192009c001001e03546bf80091afa001464280031af201141d0842108ce135c1e0878d0f261e243ae8f7d0bca360c0308510801f003c0058d1902fe004c0d08c34801f003c6bd800b1a3200246be8005190a000c6bf80150f8a2f6420c803901be00d200acd7f1af600246be855f002a3ae461a80d908d20bb482940159afe00246be8d7b09162f6420c800b1a3200246be8005190a000c01c80df008601c46bc86f10f6e12c4232846918ce30d2007cd7b001235f465f800f002a00ac7e84037893e1b147c1402b882a35fa00ac005190a03d40048d7d0746122c00180010f321e743d28e25089604d464d8e01209e179416d8d8119ea35dc04688d3024a04341c6832d0d8609ca007cd7f08ca00246be800108d2119c61a8c431af1002e0338c35002a35e4000800b08ca310a005c067186a003c005805d10ee2f62005c00b1afe159407180091afa12340d78089000600ac7a7817f0002019c61a8015195235e2015c067186a00546bc8055001e022c0058d7f0aca038c0048d7d091a06bc298800500060004141802b197e00ec01f803d1b0a0a2c6b980371a02192c0bf84b51e96078201fc00f00ce30d46bd803f10ee106201fc0091afa0e8c74d80651afd00f61d48ea7093a1a842dc80cf09d219f45d3813d07d60b5410882d88077019c61a80151af201540058d7f0aca038c0d7800300021cd43a181e08057019c61a80151af2002c6bf856501c606bc001802b1ae600ec749873503c205fc680403b800a21ec64240378506000414b83891aed00ae0028c85001635fc2b280e3001235f4246802b096a03443d8402b800a321407a800b1afe159407181af00060abc0f287351d26326a00ac067186a002c6bf8565001235f424681af0006119c0218bd9008e0ee407184b10f661cdc0f0817f16c9003e0058d7f0aca038c0048d7d091a0014642840f001e35e402283a108ce12c43d887911f8d003e0158d7b081e019c61a800b1afe15940d78005190a000421a8bd9001e02cc00a402b881e019c61a800b1afe159407181af001235f40018001074600ac6bc80650f3a3a6c39b87b100761c8a015c0091afa0e8c0058d7f0aca038c24684670962)) (q (ReplayFast.packedGroup 6 0x9c00e802d0132133c44184f5081e049c1e883d703b2000c729809080070764186881703a204fc16980f3004e1d444598003039e0bf415d808e802701fc09f86a51fb610d4013801d099e220c27a802f024e0f441eb801310460c344d5807b04b5004e09f8027003a1a940168099099e220c0fc8077039e076472982fd14aa36b4215809305e2240c03980130b5a022a049cabd120501de352813f099e220c169830b0ea2394c0fc81d9120601dc0394091924a25ba03fc07f012204fc16986a506090246352802f004e007401689b9027e3f6c24d888900fe049c048809305ba00043e4855c812700b47f84091803a009c01784cf0d4a2224381802d13720aa4048801d005e222474a83e8812300b41ee8ff080ff133c09f82d3003a00b435281271fb60c1c3b7851b0622086404882511d7201fc0768cf9017209b42b9802b012614242868a428127281c385814d176902461698127060e04fc3528fdb005e146c013801d005a26e424d823906160c4412a8a8b0ae6020c03c8a43005614245044083805601ce442809280171c6c005889d006e3932005c65d0c4e002a01bce1d00e621d470d80368017387482f8091001600de05e803680e71c6c041807304110276015850b00a9020e04185810afe387434f809f1a8200ac02a80631c8a1e041758ee913ed020e2cf8073814e0f6c1e4809d010616145d9807281070f6c1e48ac90d3e097c09f84cf061613d411b855a80e701cc34f83db07922b242c2867d013a020c10f829f0ea61b3a039c02d00e60f6c1e48ac9013a028404180a906de306a054c69f04ca3d72053c073013a0284041869f01723d72039c3db07922b24203857f00e62292050c9410519027e18686a8813b0f6c1e48ac906ce027473f821f0106397a04ec36d06ba0cec70e83d71a820f6c1e9869f0cee1bcc2c0859d027e08d427a85310aaa156c03e8e450e9e1e043e182fd05560e0457c8b01161e12f4577409988063f6c21c84f681272ef40ab8cb2811f03ac4b489610bb22952046c60b019e1b2414d86628027004c655408b979e053c65a405b80b63b52044d0870d29021e0668042810b01e43554083a0be1a8a039c58b0475018e00c8a5e80bb1d5c7e2825d1bcd015602e807300aa28f43448fbf00c6015451e85d309722902039c06100aa1a5a038c6ab0ffe20143ab86e100db379c3998f0e80c7015451e868900c6285c51d406380e2361c03940558cfe21744308083147601544e38159075a1a2c0bf89ed00c629141a286df148213145108ea308be37d472485050561018e35b87c9010628ec02a83ad13da074c50886950bca271c34585a910ba218452081e70bb21b7c5df886d06820d0c25184ad0c39015603180550f9201cc031c079112201b202ac0831476168c520807900aa079c7918063029600aa02ac08306a60cdc02a4083810a020c0394085810601c46c34083810a020c318808713323b02043c0871c2e271a01cc6310d36339c01c4087810618c474a4083810e021452080610afe1a9c33f80831c8a0ccc3f789ed1e1e398c2ff8f031a15021e35d89c6810b1f2403884ba8107018433f85a313b6204c40080831b3e271a041c67f04c21a7c7df86690cda10ea02ac07300c219fc2d189db1476056434f86b50e8a3efc3b987d70cda0152038c07100e724245224071877219fc2c08071130601cc5088235044201ba038c071142201ce1e9853480e3119403880731f8a41cc2ff823500b62914343867f044a26d422c4073846a08842c08a450cfe097443886b504fa1dcc0f38141138e0cd480d89da80e308d42c080d70bee089419a892880df09fc12182f680db3c8452240638d0228442bc80631cca2e3c23387ca80c7394c5218063113e0762031c601147a17fc43185350a5a101c339805f8986138202ece1d148501566f681131f29012e30285d31c8d011e19b8333052500f602585728077422c52f40358e4208d2015c03f006a00ec0238903005623ec2328054806b00fc01e803511f500f602e803f007a24043e488fd1c3a3f04481405d9c3a240c01f803d09e62402023ced9007d00f601e804700ba00fc1dd833b1f7e1a2c475906911ca23ba023c05d007e01842e9804711f9017602f82ea807f387402e80711202240c01588fb00da240c528805d105200fc481802b099223ea02fc05f00dd00fe02e8847007d017601f805d11e6406403889010106018c40b8903046a277c1108337077201ca031c08300e2240448288ef010a240c343837700f20acc031800f11d50216477901900e224044828e531eae23aa041c07112024064482808311fa181404287f111dd0216482808311fa1a3440b8fbf1205020e482808311de33a47908902810701c44809019120a1fc415985ff1d2a117c475407391b20a04329838e80bb387423280711202240c01588fb00ab015402e407180e223c401e802b0a0e23ec00088f880e33874481802b11f600047fa82ea807f23ec015803d9c3a240a01ac03f00571a9c043807111fa00d4041803d120a01cc313802b120202144798b8b14a100d604386a70d2a01c447e85a30af200d448089e1120a13441108910806b021c34a80610b461a9c01a86571209021e3538035120a021c1d6902d00f20222043c68111de022c48085d9010e0acc41d87f30ace321a045c6a7006a) (ReplayFast.packedGroup 6 0x1840048a3700aa27ac44d86810d0628bc50f8847006a142401f4061814e394c5b44041814e1adc020809716d1010605380411ca62d82020c0a700820184729808280c31adc03d84af06ce1e043f78c8703b626dc72082b30bfe1962020c0091ca62c02009c08501061ffa004c061146e002451c86870082004a030c30f0027205c0098a368093142401a401380ca012403b881718821d143d4807d006a01ac03089df144e16041dc83d307920884009825d04fa194c4c08473141d01f62ef85031c2e2a42024c0771fea00d44c080650bbe01dc0048a39102e31047db81d9141e0884254827f1d0e01245c7407782b228ba035c0091e4228e2032c817146a28dc0ac8a2f0002027202dcc451012362c1e985810a8d00f6035803480230b6c0ac89ef0142004416d8159149d0056283803480231a2c33f8ec905b61a540ac8015007a00441558c6b148d004632583450bca0b6c0ac868b1152003c7b185ff0f061d9c008829505ca0b1c523805b0ede0bcc01a401189260d1434586170fce3a4c75787d90bc2143403281b9026600441668f351c5d019617182e705963cd201ec67f08be0d1401e801880b714c46d140158b521a2c353805b001e3d8c2ff878310023b1c32e801480b70aac1a280470d4e199403140539de200d2023c5d306e900f63278a66806b387401a40398566214201aca09004e00d45048039014e282201aca09014e282401e80ab004a000468585810cfe00d41108e1512f622e44fc403d807a281c504867f01421ad41be8787028a3ada01eca090cfe203c50489bf0d161aac4ef803d07ba0dda01ec9bf0d161aac513822113be0ee42c0867f007a27e4037897a807b0cdc4f340399402022c1904037844e02a2013c0a70d29005e04a80650ef630fa004c017004e00e400489af06ba338c0479069006e0c344e68a9d1bba1b02004c0090a960eec1c5856e8013005c0138009007a0f4c03e8440807b005c01380470d3a0ccc01c8009017602cc02d4009802e009c1998007008e00e419b869d001200f4029805b9c6201843ad4053893202ca01ec3d3101219e40298d3c8073005c0a08333002e00f45138027007216046a580351f7e1a2c3448aad0a062a1201ec017044a005c013803d131e417c26785c0807b009c4c780170072160434e867d05b21b3440488451fb5009e36880a7002e00f402d857f004d016e34e8017046a0894199822705d6001c45f867d05b20404394403d808e005c11a833313ae1a742c0890d0276050417a40278be2026a00bc337014e005a010cfc3157d005e00b86e3002e008481883ad042e009a00bc061002e00f41d6840a807b005c1a489af19c61f4c34f835d1eba1b441868076802f008400b835d00b6152c20384f9190200f202dc01706ba0eb434d806100420dac5c584c300b6076200bd0290d361b2401080170c7a01f477a40178d361b2431d811717a220b44e68d59002d008619980bf016a0084003871d0a96247c2b740b58cfe1a9c01083ad016a05f410b8ec8817f00841d68dba804326bc03c80b51e4e008406080bf0762397423b40c1816a26bc03c8351017f3c9c1868dc5082a3742010c07903b20084200830d06a2104205ac6d10b8e0eb405f83571e4e170c05a40bf9e4e1a6c2e383ad0d9218c405ac061080902ce17a846281631b241618ade815f21c411e40ad86e6063458b409b81360154283818b210e280a04dc67f00c2204c400808501361aaa046cd350119002e0558fb71dfa384407d80ab0002002c34a8fb71c3a3bf47088ff5015a02f445088c911ae23444588447094e378a028c3cf00a102b634e862f12823bf4146855b019e072c58840ab8b02167c3718c011ada1884524858120be000434e8aa500160a947f482a106e20f841348ca08153190c11a40718d0e0acc0388f230b45029e70280858152029c04e820907721b44042866900f23b1c3e58a4e8153029c04e86d100f23b1c7fa8a0b0a1a027436887d50109029e04980a100f23b1c51640a18da2027202dc21300b611ec26f409f86920ce204bced9147101ee51c807b012e026670e8a36812f28d427987c9012d020e6208e4480f728e470e8a3713fa020c03d40979f8228c2041c0610bb2174c0418a2f1462362c34d85f480f7387451b809700f61dda04bce1d1f7e28da041c0610ba618c4518407391963efa032c095103a09e46a9405787620ed42e5404f9436025c4c6401b824e167400d8057024616bc080868507ae167435088891d7a0c541c983330cca0f5c1ee83b9009e019431a80cc80cb1624504404f80aa0136284802a8037049c0008067009a01941ee859d0035013609385af0bdd006e02b81270036093c09180ff06120c1c3688fa3062a30340f7863909fa049c07f8e73120e10340268061060e0264041404d94aa282403185d5009e0134039830701330e5418a404f98b233745fd814f009d024e282802a811f0004005408b866a056203fc5d900c501ee285802a80ef0d6448b4069862a07e4699809102b2149a017c61f13c900b66b48062804f41647df401d8006048a009c5f91fd617f2001c13f0d4a000c03f812707a2009c2648e1d099e3e0427a854b003a00b404c88830a620ee47f881d914aa2c546d9880d1be6018c6b4894a800701fc016800300d2049a001c01300fe04fc3528fdb086a))) (q (q (ReplayFast.packedGroup 6 0x241868021006200f41a5803e8043205c2988009061a36cc007c0311e7600f2005c3370692205c004830d007a152c40b805906660064018803f1fae02046a04009810a205c1a48337001e00841cd81f3066641e42a58019006200fc0058081005200246a08fd7007900862a58337102e0d24007833b0a62012c01880811a823a8c3478549007a0d64010400f810a003c05c80b703e60e6c199881706921b44043837a801f021419b8817069214c402e833b0096234c02280310146013c5c48c4f1d46003c347807e80bb0cdc02e839b0146074400c804f171214ca043c029001502161cb857280bb205c19b805c802b018c00a80468107373c28b8d0280eb36cc61d803e802701ac0098010806b374401a807517d500d66e8802b107a03b42b88991006a13b46e240819f6e0ccc005803f006200640088db320f61cbc041808102ba0622041d03900ff00a401e405d82221ca402e400b801e002a03ec333007d01ee00c807d00f63d04031407b80f600040088f370f0201fc50940818062018c2ff800f0c0a01ac00481de80ff006403ec1d5005501ee00c805503b639143c0807b190e018a03dc01903b639143c08a12806b105401a4079885a00d203bc4af006901d6217803480e7176c01a400988aa002202cc5430011007602c801c80e3131c1db404d80e201346854071971601be01b8d0900a9013602a8b8b0073013401a400b8062168c01f822b007a014c2d1803f00de00fc03185a3006200e4021805300960424005403980720cfc333888a80df1794007803100c601ac31f868d0c8e2e7401c830d0085009600380248083013c5c6402f877a00d2005cc790021001e00580071ca6002c25c8053005e168c6d987c900d615ec0208c490bfe198a017c00b005d010600580071ca6002c003804b1dfa32ec6d6402f811e001a005c69d0cca0b04356828700960232003ced9000e12e42d14007807e00f416485e500a6002c00387c900d615ec77e869d00de155401f87c900d615ec19b80b1003217fc0178c7a8017002c6d98070801700fc3e4806b0af61794005869d1a8200f4029804080e300f401f81a5008501be36386cb0bfe1dc2008c0111499013e008804e805f0044017403b802200ea036c011012100160088004801b0044006406b80222952033c01114850196008859880bb004478b405b802229b2029c0111ef5012e0088874808f004450d4043802227da01fc01113c900f600889d0806f004451540318022298a00cc0111319004e2e88034801f0044531800f00c50046018803700a6004c00880a71391004e05380190112004a018c013006200f40298fd4807b128400c4037814e00640098bd10992019439487f5066e12940ec40319fea006605080530032288c282803e803300c400c81d90442010c2c080370d0e19fc7df89df0772024c0234019808600dc01880a100b6408401e80188087242401bc0a111c500c605088e300ba006403380310cfe0cdc4f482b300962894467822100e201e422f89c28063019c050805d0062242400c8f210bbe00d419a804280631a4c033805d0142150c484816d0102160401b84590062089432f844d0469019e02e80a1066e014c4f78a4f0032029c4e4834502ea3c8202ec05300ba0004238405d866e014c41580a700b901965c5801280b7016c009405d8d2a1604055801310120172029c053014e0eb2030cccf0011014e029809d0da20192029c0530dba01843ff881f010a1a5404e86b101423b6c250856b0b3614c42b180750d7d01960538a290d4e01fa030c33500a5017625f83350159011e506806f12fd0106164843a804f1fdc7194013806a1434015400f8c06168a004ce1d001228e40508a368013003c51b80090d6e009c34a801300c228ba009c0470012003c51b8041004e1a544e282c913d60cd44b68a310b36004c369404780120cd44ec4027814e28da007c00f004e28da007ca35146e011c790800f008e28dc0208a3900f627ac04e82b311962efc35584a90e2a283c34f81d2801f003c5174047946e003c2ec8a2e801f01044f58a35001e28dc4e2808500f21ffc40287570dc201b47878221119e28c405086051471003e51b800f014228e2007ca35068a28dc3458047056628c475b800f119e1e042ff822100b9010e2c080431012021c6c3822501d101862c080ae80830cdc0044015895200d2004c0090055004e40387870ffe1db476b82751ee9002600980350132002400a8b8b03b2019c51740158132141450f40098132056403c80730011004e70e850d146d002670e800900260274580401380aa28dc00980a700ed004e0098041210e0052020c0410026018427f89b280c302ac62084ff014e3784725401380261a52029c0a702b1010600489eb00aa010451c807b0a0e3b6451b404180aa26040ed804113b2014c6208f6480a7260402089d900aa076c19f86b70012394c1b989c503f225f2020c055130201040308065146a168c04b802b001227ac1a281db0a3a1fe43bf8a311be6161c6d085090bfe014a032c9810082018400489eb146a076c03283830efe37cc76c8f111471019600489eb068a025a020c041138901864c0804100c22da45af850b12a1018600489eb00c201946208e3b00a90196620889b1541018603d86d7146d010605380411ca626da020c0a70082) (ReplayFast.packedGroup 5 0x15403b80628007000c009401b8692006c19a801d1c3a002c0018068803b387400183150039006e0018e1d062a001c00d40139c3a0c540028013003b001401a82088037016c4f9400d8036003400480050025003670e802b000a000c18a801d066a1ca43fa812301fa003200ec0031c3a0c5400e86d11c3a0132009c0130055006e70e80031ba20c5419b80051c3a002c008801b005e377c052804f18b9006e70e804680171ca40028e1d0006130c0058023004a000426d801b069207e40368d3300f2007a011cfb70412008c08f8e1d0016000c1e780270052374418a8bd10b8100a605e85c0804f3874002800300ca38f418a80790069008e70e802b00160014104801b004620dc03c800c8047006c01a80651ba1002e00580050b75007e18a81f900da34c200ec37300b636f2006ccd1029e05345f48e2b1a61002e00583350006002c07e8f8f1c1239c4064801f02460f8c74887e91199002e07e800309863204028800b07ba23a47488f8f1ce2057c72c80cb1bb611f2005c051001a03f40028e1d00063e3c738815f01963f0c03080230016009404f400d8006387435780c7168900167fa8729000a130c001886e800b00140068e1d00221a0400bc07b0085003670e800500221a045c580090056015400c804f03ae1d3c396818e800b0cdc26184dd023e08241e383d91c3a00445c5804b0066003400383350d02000c18a805b000a0aac7038042800b0dcc00b820d000a10d412c4017a04e096c10a8c57002d00363948003098621bc7fa84c309b6387403583b91c3a00b400840039ca600340638729003a047c0018208803b003410483cf00961b62009c04900a9003672987290d4a130c0088029003a047c09080270076012c00982090da20f2c5648ba90019004e014803d0056004c6d98055007e010c01080308077263c025858e8027009c394801d0242047c01486a50986004c4c78c550b1d004e0038b8b1b6600442d185790096011403580130076018c02080530bd501063f087ef00820152022c2390dca048451f8a7900e21fb402b404180ee1952013c01d0e52048408f80290022130c0138209078e0ee4025805f0c66163c02080071cda00b403540418096004411982b9001b01ac2d18053001a31e2013c6a5075e1ca400e81210d4a130c104862b080213dc01382fb1e3100f619b801c80530cd400ec729003a0822010c1dd1ec900563688054801f20346f98e4f1d4600f4336868d00d601d41f985a2801701940418dc8801315ac1a4854b066e205c0258021001600246a08639099200540204009902e0024186803d006214c4007834b00f900862a58333102e)) (q (ReplayFast.packedGroup 2 0x10c0008e450f02002c19a80070062350401f8055004200aa005c055006200640058d29007d00060218d41000e00c4005803f067e001c01880010ad614c4007400d800600542af806e80170cd419980058006350400b40039c3a002c0088005000601cc031843d0072019a001ce1d000a003400d80030012) (ReplayFast.packedGroup 1 0xe1d000601bc0048005001a00c40218335000200fc01b899b0d79000603180071a82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29052 : (runProg 6 (evenMask 217) (s29052,get4 s29052 0) p29052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h22 h26 h28 h30 h44 h46 h54 h61 h64 h76 h84 h90 h94 h104 h107 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s29052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R (R Z5357 u26 26) u90 90),Z811,Z811⟩,⟨Z1794,Z6885,Z1794,Z1794⟩,Z2826⟩,⟨⟨Z194,Z4374,Z194,Z194⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),Z5447,(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨Z1977,Z7089,Z1977,Z1977⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,Z5630,Z1388,Z1388⟩,⟨(R u44 Z2255 44),(R Z7356 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3385⟩,⟨⟨Z653,(R (R Z4944 u26 26) u90 90),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5860,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z7594 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z5375 u26 26) u90 90),Z864,Z864⟩,⟨(R u44 Z1829 44),Z6926,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2853⟩,⟨⟨(R Z296 u86 86),Z4508,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1169 71),Z5481,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2032,(R Z7161 u116 116),Z2032,Z2032⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z484,(R Z4834 u76 76),Z484,Z484⟩,⟨(R (R Z1470 u30 30) u61 61),Z5671,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,Z7428,Z2332,Z2332⟩,Z3441⟩,⟨⟨(R u94 Z692 94),Z4966,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u1 Z1666 1),(R Z6653 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7673 u104 104),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4060 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R (R Z5400 u26 26) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6983,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,Z2873⟩,⟨⟨(R u71 Z326 71),Z4624,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1227 84),Z5511,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2100 57),Z7221,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u107 Z538 107),(R Z4861 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1558,Z5738,Z1558,Z1558⟩,⟨(R Z2426 u43 43),Z7478,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3498⟩,⟨⟨(R u71 Z739 71),(R (R Z5316 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,Z6779,Z1734,Z1734⟩,⟨(R Z2660 u116 116),(R (R Z7746 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4287 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1032 22),(R (R Z5416 u26 26) u90 90),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1922,(R Z7043 u28 28),Z1922,Z1922⟩,(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨⟨(R u7 Z342 7),(R Z4745 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1359,Z5580,Z1359,Z1359⟩,⟨(R (R Z2187 u110 110) u122 122),Z7293,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3335⟩,⟨⟨Z615,(R Z4889 u76 76),Z615,Z615⟩,⟨Z1589,Z5821,Z1589,Z1589⟩,⟨(R u44 Z2459 44),Z7533,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3550⟩,⟨⟨Z780,(R (R Z5336 u26 26) u90 90),Z780,Z780⟩,⟨Z1757,(R Z6827 u116 116),Z1757,Z1757⟩,⟨(R Z2689 u20 20),(R (R Z7825 u104 104) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R (R Z5361 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1805 107),Z6892,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2832⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4456,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5451,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z7107,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),(R Z4803 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z5639,Z1392,Z1392⟩,⟨(R u44 Z2260 44),(R Z7383 u104 104),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3412⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4948 u26 26) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1634 94),(R Z6061 u28 28),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2547 121),(R Z7618 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5379 u26 26) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u44 Z1833 44),Z6937,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2857⟩,⟨⟨(R u7 Z305 7),Z4532,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),Z5489,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,Z7182,Z2042,Z2042⟩,(R u44 Z3079 44)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4839 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1484,Z5687,Z1484,Z1484⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7439 u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R u7 Z707 7),Z4989,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z6720,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z7688 u28 28),Z2613,Z2613⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4256 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R (R Z5404 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,(R Z6995 u28 28),Z1893,Z1893⟩,Z2877⟩,⟨⟨(R u71 Z330 71),Z4644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5519,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z7236 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u44 Z550 44),(R Z4865 u76 76),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1565,Z5751,Z1565,Z1565⟩,⟨(R u107 Z2432 107),(R Z7491 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3505⟩,⟨⟨(R u71 Z746 71),(R (R Z5321 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z6783 u28 28),Z1741,Z1741⟩,⟨(R Z2664 u116 116),(R (R Z7754 u28 28) u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4295 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,Z5424,Z1067,Z1067⟩,⟨Z1928,Z7056,Z1928,Z1928⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z362 71),(R Z4750 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),Z5597,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2230 107),Z7298,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3352⟩,⟨⟨Z625,(R Z4895 u76 76),Z625,Z625⟩,⟨Z1594,Z5835,Z1594,Z1594⟩,⟨(R (R Z2478 u46 46) u64 64),Z7554,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3579⟩,⟨⟨Z788,(R (R Z5342 u26 26) u90 90),Z788,Z788⟩,⟨Z1761,(R (R Z6843 u28 28) u104 104),Z1761,Z1761⟩,(R (R Z2740 u54 54) u61 61),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z5366 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z6905,Z1819,Z1819⟩,Z2838⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4490,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5465,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z7122,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z440,(R Z4809 u76 76),Z440,Z440⟩,⟨(R u84 Z1429 84),Z5652,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 (R Z2266 u43 43) 44),Z7400,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,Z3418⟩,⟨⟨Z679,Z4952,Z679,Z679⟩,⟨Z1640,Z6269,Z1640,Z1640⟩,⟨Z2556,(R Z7633 u28 28),Z2556,Z2556⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4002 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R (R Z5392 u26 26) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,Z6953,Z1837,Z1837⟩,Z2862⟩,⟨⟨(R u7 Z317 7),Z4548,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u22 Z1196 22),Z5494,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2052,Z7196,Z2052,Z2052⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨Z514,(R Z4845 u76 76),Z514,Z514⟩,⟨(R Z1499 u125 125),Z5692,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,(R (R Z7448 u28 28) u104 104),Z2401,Z2401⟩,Z3469⟩,⟨⟨(R u7 Z716 7),Z5009,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6737,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z7718 u104 104),Z2623,Z2623⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4266 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),(R (R Z5408 u26 26) u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1902,Z7003,Z1902,Z1902⟩,Z2888⟩,⟨⟨Z334,Z4668,Z334,Z334⟩,⟨(R u121 Z1276 121),Z5546,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩,⟨⟨Z557,(R Z4880 u76 76),Z557,Z557⟩,⟨Z1577,Z5771,Z1577,Z1577⟩,⟨Z2437,(R Z7510 u116 116),Z2437,Z2437⟩,Z3521⟩,⟨⟨Z758,(R (R Z5325 u26 26) u90 90),Z758,Z758⟩,⟨Z1749,Z6794,Z1749,Z1749⟩,⟨Z2669,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2669,Z2669⟩,Z3763⟩⟩,⟨⟨⟨Z163,(R (R Z4303 u26 26) u90 90),Z163,Z163⟩,⟨(R Z1074 u86 86),Z5433,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7068,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,Z5609,Z1372,Z1372⟩,⟨(R (R u107 Z2236 107) u108 108),Z7311,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3359⟩,⟨⟨Z638,(R Z4899 u76 76),Z638,Z638⟩,⟨Z1600,Z5842,Z1600,Z1600⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z7572,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3594⟩,⟨⟨Z800,(R (R Z5347 u26 26) u90 90),Z800,Z800⟩,⟨Z1765,Z6863,Z1765,Z1765⟩,Z2757,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z5370 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z6919,Z1825,Z1825⟩,Z2849⟩,⟨⟨Z269,Z4500,Z269,Z269⟩,⟨(R u71 Z1158 71),Z5469,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z7139,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z461 u26 26),(R Z4821 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1459,Z5666,Z1459,Z1459⟩,⟨Z2313,(R Z7413 u28 28),Z2313,Z2313⟩,Z3425⟩,⟨⟨(R u94 Z684 94),Z4960,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1649,Z6469,Z1649,Z1649⟩,⟨(R Z2582 u54 54),(R Z7646 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4036 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R (R Z5396 u26 26) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6972 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2866⟩,⟨⟨(R u71 Z321 71),Z4576,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1215 84),Z5502,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2056,Z7204,Z2056,Z2056⟩,Z3231⟩,⟨⟨(R Z519 u43 43),(R Z4854 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5699,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2415,Z7468,Z2415,Z2415⟩,Z3473⟩,⟨⟨(R u7 Z723 7),Z5038,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z6754 u28 28),Z1712,Z1712⟩,⟨Z2651,(R Z7734 u28 28),Z2651,Z2651⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4276 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5412 u26 26) u90 90),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,(R Z7025 u116 116),Z1914,Z1914⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),Z5567,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,(R Z7278 u104 104),Z2171,Z2171⟩,Z3323⟩,⟨⟨Z599,(R Z4884 u76 76),Z599,Z599⟩,⟨Z1584,Z5786,Z1584,Z1584⟩,⟨(R u107 Z2444 107),(R Z7520 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3531⟩,⟨⟨Z772,(R (R Z5332 u26 26) u90 90),Z772,Z772⟩,⟨Z1753,(R Z6808 u28 28),Z1753,Z1753⟩,⟨Z2677,Z7784,Z2677,Z2677⟩,Z3789⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4332,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u22 Z1082 22),Z5441,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7073,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,Z5615,Z1379,Z1379⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7333 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3376⟩,⟨⟨Z647,(R (R Z4939 u26 26) u90 90),Z647,Z647⟩,⟨Z1604,Z5849,Z1604,Z1604⟩,⟨(R u57 Z2512 57),(R Z7589 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3610⟩,⟨⟨(R Z807 u76 76),(R (R Z5352 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1787 u43 43),Z6871,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R Z2767 u118 118) u125 125),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z5358 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1796 107),Z6887,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2827⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4384,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5448,Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z7093 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,Z5633,Z1389,Z1389⟩,⟨(R u44 Z2256 44),(R (R Z7357 u28 28) u104 104),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3386⟩,⟨⟨Z654,(R (R Z4945 u26 26) u90 90),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5862,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5376 u26 26) u90 90),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1830,Z6932,Z1830,Z1830⟩,Z2854⟩,⟨⟨(R Z297 u86 86),Z4510,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u71 Z1171 71),Z5483,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2033,Z7162,Z2033,Z2033⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4835 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5680,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,(R Z7432 u116 116),Z2334,Z2334⟩,Z3443⟩,⟨⟨(R u94 Z695 94),Z4972,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u1 Z1672 1),(R Z6665 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7675,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R (R Z5401 u26 26) u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,Z6986,Z1871,Z1871⟩,Z2874⟩,⟨⟨(R u71 Z327 71),Z4628,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,Z5514,Z1228,Z1228⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7227,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3256⟩,⟨⟨(R Z540 u76 76),(R Z4862 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1559,Z5744,Z1559,Z1559⟩,⟨(R u107 Z2428 107),(R (R Z7481 u104 104) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3500⟩,⟨⟨(R u71 Z740 71),(R (R Z5317 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,Z6780,Z1735,Z1735⟩,⟨(R Z2661 u116 116),(R Z7748 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4288 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R (R Z5417 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1923,Z7047,Z1923,Z1923⟩,(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z4746 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u28 28),Z5586,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7295,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3339⟩,⟨⟨Z620,(R Z4891 u76 76),Z620,Z620⟩,⟨Z1590,Z5829,Z1590,Z1590⟩,⟨(R u44 Z2461 44),Z7540,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3572⟩,⟨⟨Z782,(R (R Z5337 u26 26) u90 90),Z782,Z782⟩,⟨Z1758,Z6833,Z1758,Z1758⟩,⟨(R Z2692 u20 20),(R (R Z7835 u104 104) u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z827 1),(R (R Z5362 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1808 107),Z6895,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2833⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4474,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5452,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z7108 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z430 65),(R Z4806 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5645,Z1393,Z1393⟩,⟨(R u44 Z2261 44),Z7385,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3413⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4949 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1635 94),Z6077,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2548 121),Z7620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3992 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5380 u26 26) u90 90),Z917,Z917⟩,⟨Z1834,Z6940,Z1834,Z1834⟩,Z2858⟩,⟨⟨(R u7 Z306 7),Z4540,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5490,Z1182,Z1182⟩,⟨Z2044,Z7189,Z2044,Z2044⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R Z491 u90 90),(R Z4842 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1485,Z5688,Z1485,Z1485⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7442 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3449⟩,⟨⟨(R u7 Z710 7),Z4990,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z6725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R Z7691 u28 28),Z2619,Z2619⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4260 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R (R Z5405 u26 26) u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1894,(R (R Z6996 u28 28) u104 104),Z1894,Z1894⟩,Z2878⟩,⟨⟨(R u71 Z331 71),Z4646,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),Z5525,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7242,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z551,(R Z4867 u76 76),Z551,Z551⟩,⟨Z1566,Z5767,Z1566,Z1566⟩,⟨(R u107 Z2433 107),Z7495,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3506⟩,⟨⟨(R u71 Z748 71),(R (R Z5322 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z6787,Z1743,Z1743⟩,⟨Z2665,(R Z7756 u28 28),Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4296 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u86 86),Z5426,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1931,Z7057,Z1931,Z1931⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),Z5598,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2232 107),Z7301,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3353⟩,⟨⟨Z629,(R Z4896 u76 76),Z629,Z629⟩,⟨Z1595,Z5838,Z1595,Z1595⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R Z7555 u116 116),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,Z3589⟩,⟨⟨Z794,(R (R Z5344 u26 26) u90 90),Z794,Z794⟩,⟨Z1762,(R (R Z6846 u28 28) u116 116),Z1762,Z1762⟩,(R (R Z2741 u54 54) u61 61),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5367 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1820 44),Z6906,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2842⟩,⟨⟨Z247,Z4492,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5466,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z7126 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3045 121)⟩,⟨⟨Z447,(R Z4810 u76 76),Z447,Z447⟩,⟨(R u84 Z1438 84),Z5661,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 (R Z2267 u43 43) 44),Z7402,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,Z3420⟩,⟨⟨Z680,Z4953,Z680,Z680⟩,⟨(R u94 Z1643 94),Z6313,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2560,Z7637,Z2560,Z2560⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4004 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),(R (R Z5393 u26 26) u90 90),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1838 44),(R Z6957 u116 116),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2863⟩,⟨⟨(R u71 Z318 71),Z4560,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u22 Z1197 22),Z5495,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2053,(R Z7200 u116 116),Z2053,Z2053⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z515 u43 43),(R Z4846 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5693,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2403,(R (R Z7451 u28 28) u116 116),Z2403,Z2403⟩,Z3470⟩,⟨⟨(R u7 Z719 7),Z5013,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z6738 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,Z7720,Z2630,Z2630⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4267 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5409 u26 26) u90 90),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1903,Z7010,Z1903,Z1903⟩,Z2897⟩,⟨⟨(R u7 Z335 7),Z4682,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5548,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨(R u44 Z559 44),(R Z4881 u76 76),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1580,Z5776,Z1580,Z1580⟩,⟨(R u107 Z2438 107),(R Z7512 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3522⟩,⟨⟨Z761,(R (R Z5326 u26 26) u90 90),Z761,Z761⟩,⟨Z1750,Z6795,Z1750,Z1750⟩,⟨Z2671,(R (R Z7768 u28 28) u116 116),Z2671,Z2671⟩,Z3776⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4304 u26 26) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1075,Z5436,Z1075,Z1075⟩,⟨(R (R Z1950 u46 46) u54 54),Z7070,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨Z387,(R (R (R Z4788 u26 26) u76 76) u90 90),Z387,Z387⟩,⟨Z1373,Z5611,Z1373,Z1373⟩,⟨(R (R u107 Z2237 107) u108 108),Z7314,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3372⟩,⟨⟨Z641,(R Z4901 u76 76),Z641,Z641⟩,⟨Z1601,Z5844,Z1601,Z1601⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R Z7578 u28 28),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,Z3596⟩,⟨⟨Z804,(R (R Z5348 u26 26) u90 90),Z804,Z804⟩,⟨Z1768,(R Z6864 u104 104),Z1768,Z1768⟩,Z2761,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5371 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1826 44),Z6920,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2850⟩,⟨⟨Z291,Z4502,Z291,Z291⟩,⟨(R u71 Z1163 71),Z5470,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z7152,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3055 121)⟩,⟨⟨Z462,(R Z4822 u76 76),Z462,Z462⟩,⟨Z1461,Z5667,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z7417,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u94 Z686 94),Z4962,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1657 u128 128),(R Z6545 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2585 u54 54),(R (R Z7650 u28 28) u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R Z5397 u26 26) u90 90),Z958,Z958⟩,⟨(R (R Z1867 u104 104) u116 116),Z6976,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2868⟩,⟨⟨(R u71 Z322 71),Z4578,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1217,Z5507,Z1217,Z1217⟩,⟨Z2083,Z7209,Z2083,Z2083⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z531,(R Z4856 u76 76),Z531,Z531⟩,⟨Z1553,Z5700,Z1553,Z1553⟩,⟨(R Z2422 u43 43),(R Z7474 u104 104),(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3475⟩,⟨⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,Z6758,Z1717,Z1717⟩,⟨Z2652,(R Z7735 u28 28),Z2652,Z2652⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4284 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5413 u26 26) u90 90),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1919,Z7026,Z1919,Z1919⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4739 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z5571,Z1341,Z1341⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7280,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3326⟩,⟨⟨Z602,(R Z4886 u76 76),Z602,Z602⟩,⟨Z1585,Z5818,Z1585,Z1585⟩,⟨(R u107 Z2446 107),(R Z7522 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3545⟩,⟨⟨Z774,(R (R Z5333 u26 26) u90 90),Z774,Z774⟩,⟨Z1754,Z6812,Z1754,Z1754⟩,⟨Z2678,(R Z7785 u116 116),Z2678,Z2678⟩,Z3795⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4340,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u22 Z1088 22),Z5443,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7076,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1381,Z5616,Z1381,Z1381⟩,⟨(R u107 Z2241 107),Z7337,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3380⟩,⟨⟨Z649,(R (R Z4940 u26 26) u90 90),Z649,Z649⟩,⟨Z1605,Z5850,Z1605,Z1605⟩,⟨(R u57 Z2518 57),(R Z7590 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩,⟨⟨Z808,(R (R Z5353 u26 26) u90 90),Z808,Z808⟩,⟨Z1788,(R Z6872 u116 116),Z1788,Z1788⟩,(R (R Z2769 u118 118) u125 125),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5359 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,Z6889,Z1797,Z1797⟩,Z2830⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4416,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5449,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z7097 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3018⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5636,Z1390,Z1390⟩,⟨(R u44 Z2258 44),Z7364,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3388⟩,⟨⟨Z657,(R (R Z4946 u26 26) u90 90),Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5866,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7596 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R (R Z5377 u26 26) u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,Z6934,Z1831,Z1831⟩,Z2855⟩,⟨⟨(R Z298 u86 86),Z4516,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u71 Z1172 71),Z5487,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2038,Z7174,Z2038,Z2038⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z488 u76 76),(R Z4836 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u94 Z1476 94),Z5681,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2336,Z7435,Z2336,Z2336⟩,Z3445⟩,⟨⟨(R Z700 u110 110),Z4975,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1674 1),Z6717,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7676 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R (R Z5402 u26 26) u90 90),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1876,(R Z6990 u116 116),Z1876,Z1876⟩,Z2875⟩,⟨⟨(R u71 Z328 71),Z4636,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u86 86),Z5516,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u121 Z2115 121),(R Z7228 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3257⟩,⟨⟨Z547,(R Z4863 u76 76),Z547,Z547⟩,⟨Z1560,Z5745,Z1560,Z1560⟩,⟨Z2430,(R Z7482 u104 104),Z2430,Z2430⟩,Z3501⟩,⟨⟨(R u71 Z742 71),(R (R Z5319 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1738,Z6781,Z1738,Z1738⟩,⟨(R Z2662 u116 116),(R (R Z7752 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4292 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,Z5419,Z1060,Z1060⟩,⟨Z1924,Z7053,Z1924,Z1924⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z4748 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5592,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2226 107),Z7296,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3341⟩,⟨⟨Z621,(R Z4892 u76 76),Z621,Z621⟩,⟨Z1591,Z5830,Z1591,Z1591⟩,⟨Z2463,Z7546,Z2463,Z2463⟩,Z3574⟩,⟨⟨Z783,(R (R Z5338 u26 26) u90 90),Z783,Z783⟩,⟨Z1759,(R Z6837 u116 116),Z1759,Z1759⟩,⟨Z2719,Z7841,Z2719,Z2719⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z5363 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6901,Z1814,Z1814⟩,Z2834⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4485,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5453,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z7112,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z431 65),(R Z4807 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1425 84),Z5646,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2262 44),(R Z7386 u116 116),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3415⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4950 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1637,(R Z6081 u104 104),Z1637,Z1637⟩,⟨(R u121 Z2550 121),(R Z7621 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3996 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z5381 u26 26) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1835 44),(R Z6949 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2859⟩,⟨⟨(R u7 Z314 7),Z4541,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u22 Z1184 22),Z5492,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2046,Z7191,Z2046,Z2046⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4843 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1487,Z5690,Z1487,Z1487⟩,⟨(R (R Z2346 u110 110) u125 125),Z7443,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3456⟩,⟨⟨(R u7 Z713 7),Z4992,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z6734,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z7699,Z2620,Z2620⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4264 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R (R Z5406 u26 26) u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1899,(R (R Z6999 u28 28) u116 116),Z1899,Z1899⟩,Z2884⟩,⟨⟨(R u71 Z332 71),Z4648,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),Z5529,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7246 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u44 Z553 44),(R Z4878 u76 76),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1571,Z5768,Z1571,Z1571⟩,⟨(R u107 Z2434 107),(R Z7502 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3517⟩,⟨⟨(R u71 Z749 71),(R (R Z5323 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z6791 u116 116),Z1744,Z1744⟩,⟨Z2667,(R (R Z7757 u28 28) u116 116),Z2667,Z2667⟩,Z3757⟩⟩,⟨⟨⟨Z141,(R (R Z4300 u26 26) u90 90),Z141,Z141⟩,⟨(R Z1072 u86 86),Z5429,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1937,Z7059,Z1937,Z1937⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,Z5605,Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z7307,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3355⟩,⟨⟨Z632,(R Z4897 u76 76),Z632,Z632⟩,⟨Z1597,Z5839,Z1597,Z1597⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7556,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3591⟩,⟨⟨Z798,(R (R Z5345 u26 26) u90 90),Z798,Z798⟩,⟨Z1763,(R Z6847 u28 28),Z1763,Z1763⟩,(R (R Z2743 u54 54) u61 61),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5368 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1823 44),Z6911,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2843⟩,⟨⟨(R u22 Z261 22),Z4494,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u7 Z1148 7),Z5467,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R Z7131 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z453,(R Z4812 u76 76),Z453,Z453⟩,⟨(R (R Z1443 u76 76) u90 90),Z5664,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2295,Z7405,Z2295,Z2295⟩,Z3422⟩,⟨⟨(R u94 Z681 94),Z4954,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1644 94),(R Z6409 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2576,(R Z7641 u116 116),Z2576,Z2576⟩,Z3641⟩⟩,⟨⟨⟨Z35,(R Z4020 u76 76),Z35,Z35⟩,⟨(R u84 Z947 84),(R (R Z5394 u26 26) u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,(R Z6961 u28 28),Z1848,Z1848⟩,Z2864⟩,⟨⟨(R u71 Z319 71),Z4561,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u20 20),Z5498,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,Z7201,Z2054,Z2054⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R Z517 u43 43),(R Z4848 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5695,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2404,Z7455,Z2404,Z2404⟩,Z3471⟩,⟨⟨(R u7 Z720 7),Z5020,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6742,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z7721 u116 116),Z2632,Z2632⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4268 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5410 u26 26) u90 90),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1905,Z7016,Z1905,Z1905⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4684,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5550,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z7259,Z2136,Z2136⟩,Z3321⟩,⟨⟨(R u44 Z561 44),(R Z4882 u76 76),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1581,Z5780,Z1581,Z1581⟩,⟨(R u107 Z2439 107),Z7513,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3524⟩,⟨⟨Z770,(R (R Z5328 u26 26) u90 90),Z770,Z770⟩,⟨Z1751,Z6800,Z1751,Z1751⟩,⟨Z2672,Z7776,Z2672,Z2672⟩,Z3778⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4308 u26 26) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u22 Z1077 22),Z5437,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1957,Z7071,Z1957,Z1957⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5612,Z1375,Z1375⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7322 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3373⟩,⟨⟨Z644,(R Z4902 u76 76),Z644,Z644⟩,⟨Z1602,Z5845,Z1602,Z1602⟩,⟨Z2507,Z7582,Z2507,Z2507⟩,Z3608⟩,⟨⟨(R Z805 u76 76),(R (R Z5349 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1771,(R Z6867 u116 116),Z1771,Z1771⟩,Z2764,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5372 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1827 44),(R Z6922 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2851⟩,⟨⟨(R Z294 u86 86),Z4504,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1165 71),Z5471,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z7158 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z464 u26 26),(R Z4823 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1464,Z5668,Z1464,Z1464⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7418 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z689,Z4963,Z689,Z689⟩,⟨Z1659,(R Z6565 u28 28),Z1659,Z1659⟩,⟨Z2596,Z7654,Z2596,Z2596⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4040 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R (R Z5398 u26 26) u90 90),Z969,Z969⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6980 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2869⟩,⟨⟨(R u71 Z324 71),Z4580,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),Z5508,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2089 57),(R Z7213 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u107 Z532 107),(R Z4857 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1554,Z5705,Z1554,Z1554⟩,⟨(R Z2423 u43 43),Z7476,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3489⟩,⟨⟨(R u71 Z733 71),Z5041,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z6762 u116 116),Z1724,Z1724⟩,⟨Z2656,(R (R Z7736 u28 28) u104 104),Z2656,Z2656⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4285 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5414 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1920,(R (R Z7029 u104 104) u116 116),Z1920,Z1920⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z4741 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,Z5578,Z1352,Z1352⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7281 u116 116),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3331⟩,⟨⟨Z609,(R Z4887 u76 76),Z609,Z609⟩,⟨Z1586,Z5819,Z1586,Z1586⟩,⟨Z2451,(R Z7525 u28 28),Z2451,Z2451⟩,Z3546⟩,⟨⟨Z777,(R (R Z5334 u26 26) u90 90),Z777,Z777⟩,⟨Z1755,Z6818,Z1755,Z1755⟩,⟨Z2680,Z7786,Z2680,Z2680⟩,Z3799⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4344,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z5444,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7083,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5625,Z1384,Z1384⟩,⟨(R u44 Z2253 44),(R Z7343 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3382⟩,⟨⟨Z651,(R (R Z4941 u26 26) u90 90),Z651,Z651⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,⟨(R u57 Z2521 57),(R Z7591 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3613⟩,⟨⟨(R Z809 u76 76),(R (R Z5355 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1790 u43 43),Z6873,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2770 u118 118) u125 125),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5360 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1799 107),Z6890,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2831⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4422,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5450,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z7101,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z427 65),(R Z4801 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5637,Z1391,Z1391⟩,⟨(R u44 Z2259 44),Z7371,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3390⟩,⟨⟨Z663,(R (R Z4947 u26 26) u90 90),Z663,Z663⟩,⟨(R u94 Z1633 94),Z6005,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u121 Z2544 121),Z7599,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z906 84),(R (R Z5378 u26 26) u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u44 Z1832 44),Z6935,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2856⟩,⟨⟨(R u7 Z304 7),Z4524,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z5488,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R Z7178 u28 28),Z2041,Z2041⟩,Z3071⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4837 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u94 Z1481 94),Z5686,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7438,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3446⟩,⟨⟨Z705,Z4978,Z705,Z705⟩,⟨Z1680,Z6719,Z1680,Z1680⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7677,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4108,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R (R Z5403 u26 26) u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1879,(R Z6992 u28 28),Z1879,Z1879⟩,Z2876⟩,⟨⟨(R u71 Z329 71),Z4640,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5517,Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z7232,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z548,(R Z4864 u76 76),Z548,Z548⟩,⟨Z1564,Z5750,Z1564,Z1564⟩,⟨Z2431,(R Z7488 u116 116),Z2431,Z2431⟩,Z3503⟩,⟨⟨(R u71 Z745 71),(R (R Z5320 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z6782,Z1740,Z1740⟩,⟨(R Z2663 u116 116),(R Z7753 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4293 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,Z5421,Z1064,Z1064⟩,⟨Z1925,Z7054,Z1925,Z1925⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z361 71),(R Z4749 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),Z5595,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2228 107),(R Z7297 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3351⟩,⟨⟨Z623,(R Z4893 u76 76),Z623,Z623⟩,⟨Z1592,Z5831,Z1592,Z1592⟩,⟨(R u44 Z2472 44),(R Z7552 u104 104),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3575⟩,⟨⟨Z787,(R (R Z5340 u26 26) u90 90),Z787,Z787⟩,⟨Z1760,(R Z6842 u28 28),Z1760,Z1760⟩,Z2735,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5365 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6903,Z1818,Z1818⟩,Z2836⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4488,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z5461,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z7116 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z436,(R Z4808 u76 76),Z436,Z436⟩,⟨Z1427,Z5648,Z1427,Z1427⟩,⟨(R u44 (R Z2264 u43 43) 44),Z7399,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,Z3417⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4951 u26 26) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1638,Z6245,Z1638,Z1638⟩,⟨(R u121 Z2551 121),Z7622,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3997 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z5391 u26 26) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z1836 44),Z6950,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2860⟩,⟨⟨(R u7 Z315 7),Z4543,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1191,Z5493,Z1191,Z1191⟩,⟨Z2047,(R Z7192 u28 28),Z2047,Z2047⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z493,(R Z4844 u76 76),Z493,Z493⟩,⟨Z1490,Z5691,Z1490,Z1490⟩,⟨(R Z2347 u125 125),(R Z7447 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3458⟩,⟨⟨(R u7 Z714 7),Z4996,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z6736,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2622,Z7712,Z2622,Z2622⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4265 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R (R Z5407 u26 26) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1900,(R Z7000 u28 28),Z1900,Z1900⟩,Z2885⟩,⟨⟨(R u71 Z333 71),Z4660,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),Z5531,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7251 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u44 Z555 44),(R Z4879 u76 76),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1574,Z5769,Z1574,Z1574⟩,⟨Z2435,Z7506,Z2435,Z2435⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R (R Z5324 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z6792,Z1746,Z1746⟩,⟨Z2668,(R (R Z7760 u28 28) u104 104),Z2668,Z2668⟩,Z3762⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4301 u26 26) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1073 u86 86),Z5431,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7062,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,Z5606,Z1370,Z1370⟩,⟨(R u107 Z2234 107),(R Z7310 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3357⟩,⟨⟨Z635,(R Z4898 u76 76),Z635,Z635⟩,⟨Z1598,Z5840,Z1598,Z1598⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7568 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3593⟩,⟨⟨Z799,(R (R Z5346 u26 26) u90 90),Z799,Z799⟩,⟨Z1764,Z6850,Z1764,Z1764⟩,(R (R Z2744 u54 54) u61 61),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5369 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,Z6917,Z1824,Z1824⟩,Z2848⟩,⟨⟨(R u22 Z267 22),Z4498,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u7 Z1149 7),Z5468,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R (R Z7132 u28 28) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z458,(R Z4814 u76 76),Z458,Z458⟩,⟨Z1447,Z5665,Z1447,Z1447⟩,⟨Z2310,(R Z7409 u116 116),Z2310,Z2310⟩,Z3424⟩,⟨⟨Z683,Z4959,Z683,Z683⟩,⟨(R u94 Z1646 94),Z6425,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2581 u54 54),(R Z7643 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R (R Z5395 u26 26) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6965,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,Z2865⟩,⟨⟨(R u71 Z320 71),Z4568,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1213 84),Z5499,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2055,Z7203,Z2055,Z2055⟩,Z3211⟩,⟨⟨(R Z518 u43 43),(R Z4853 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5696,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2409,Z7462,Z2409,Z2409⟩,Z3472⟩,⟨⟨(R u7 Z722 7),Z5034,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z6753,Z1706,Z1706⟩,⟨Z2635,Z7722,Z2635,Z2635⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4272 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5411 u26 26) u90 90),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1911,(R Z7022 u104 104),Z1911,Z1911⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5559,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2151 44),(R Z7263 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3322⟩,⟨⟨(R u44 Z564 44),(R Z4883 u76 76),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1583,Z5782,Z1583,Z1583⟩,⟨(R u107 Z2440 107),Z7516,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3528⟩,⟨⟨Z771,(R (R Z5330 u26 26) u90 90),Z771,Z771⟩,⟨Z1752,(R Z6804 u116 116),Z1752,Z1752⟩,⟨Z2674,(R Z7782 u104 104),Z2674,Z2674⟩,Z3780⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4328,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u22 Z1079 22),Z5438,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z7072 u28 28),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,Z5613,Z1377,Z1377⟩,⟨(R (R u107 Z2239 107) u108 108),Z7326,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3375⟩,⟨⟨Z646,(R (R Z4937 u26 26) u90 90),Z646,Z646⟩,⟨Z1603,Z5846,Z1603,Z1603⟩,⟨(R u57 Z2509 57),(R Z7588 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩,⟨⟨(R Z806 u76 76),(R (R Z5350 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1777,(R Z6869 u104 104),Z1777,Z1777⟩,(R (R Z2766 u118 118) u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R Z5374 u26 26) u90 90),Z859,Z859⟩,⟨Z1828,Z6923,Z1828,Z1828⟩,Z2852⟩,⟨⟨Z295,Z4506,Z295,Z295⟩,⟨(R u71 Z1167 71),Z5472,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z7160,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3057 121)⟩,⟨⟨Z473,(R Z4833 u76 76),Z473,Z473⟩,⟨(R (R Z1469 u30 30) u61 61),Z5669,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7423,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R u94 Z690 94),Z4965,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u1 Z1663 1),Z6577,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7661,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4048 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R (R Z5399 u26 26) u90 90),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6982 u28 28),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z2872⟩,⟨⟨(R u71 Z325 71),Z4588,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1226 84),Z5509,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2091 57),(R Z7217 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u107 Z535 107),(R Z4860 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1557,Z5736,Z1557,Z1557⟩,⟨Z2425,(R Z7477 u116 116),Z2425,Z2425⟩,Z3491⟩,⟨⟨(R u71 Z736 71),(R (R Z5315 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,Z6773,Z1729,Z1729⟩,⟨Z2658,(R (R Z7739 u28 28) u116 116),Z2658,Z2658⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4286 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1028 22),(R (R Z5415 u26 26) u90 90),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1921,Z7042,Z1921,Z1921⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z4744 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5579,Z1358,Z1358⟩,⟨(R (R Z2186 u108 108) u122 122),Z7282,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3333⟩,⟨⟨Z611,(R Z4888 u76 76),Z611,Z611⟩,⟨Z1588,Z5820,Z1588,Z1588⟩,⟨Z2454,(R (R Z7529 u28 28) u116 116),Z2454,Z2454⟩,Z3547⟩,⟨⟨Z779,(R (R Z5335 u26 26) u90 90),Z779,Z779⟩,⟨Z1756,Z6823,Z1756,Z1756⟩,⟨Z2683,(R (R Z7810 u104 104) u116 116),Z2683,Z2683⟩,Z3801⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4356,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),Z5446,(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7084,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,Z5627,Z1386,Z1386⟩,⟨(R u44 Z2254 44),Z7347,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3384⟩,⟨⟨Z652,(R (R Z4942 u26 26) u90 90),Z652,Z652⟩,⟨Z1614,Z5855,Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3614⟩,⟨⟨(R Z810 u76 76),(R (R Z5356 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u107 Z1793 107),(R (R Z6876 u104 104) u116 116),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2825,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29052 ok29052)
