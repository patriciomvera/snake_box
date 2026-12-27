import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s20388 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080976068271767604) (lf 155653) (lf 155653)) (node (lf 101166882259080) (lf 8781415865796572561416) (lf 101166882259080) (lf 101166882259080)) (lf 8855446076609906966728) (lf 3195157)) (node (node (lf 1663115) (lf 8855446061760190873654) (lf 1663115) (lf 1663115)) (node (lf 531458844581576726) (lf 891794097059708948) (lf 531458844581576726) (lf 531458844581576726)) (lf 15101321435) (lf 116557561364524)) (node (node (lf 1220629) (lf 1117018059967332416) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 909828290536620064) (lf 55530505183301) (lf 55530505183301)) (lf 8121032805) (lf 109960491499584)) (node (node (lf 4228112407) (lf 9372026973210245202010) (lf 4228112407) (lf 4228112407)) (node (lf 8634004080183119200394) (lf 909820589123387434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 679987) (lf 1144050653854679160))) (node (node (node (lf 1597587) (lf 1117015860944044084) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 891787498916200456) (lf 26941055082509) (lf 26941055082509)) (lf 1728707) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 136347495432250) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2039993) (lf 7453250300183650320406) (lf 2039993) (lf 2039993)) (lf 9371954918371161129118) (lf 123154362794036)) (node (node (lf 1237139) (lf 8855392028460266979400) (lf 1237139) (lf 1237139)) (node (lf 7822338331541218279556) (lf 7010528450110397169700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 58830449360938) (lf 918844280247222283)) (node (node (lf 10625756967207516225552) (lf 9372063010803357253738) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112713499443340) (lf 891817192172601406) (lf 112713499443340) (lf 112713499443340)) (lf 17114800375) (lf 1008916274136809516))) (node (node (node (lf 10000375941) (lf 1026920777309962294) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 7453178237092054122508) (lf 16040452267) (lf 16040452267)) (lf 117112082825364) (lf 3260721)) (node (node (lf 1187857) (lf 1117012562409111610) (lf 1187857) (lf 1187857)) (node (lf 96111964126363120197550110) (lf 7674755344256643710998) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101198496) (lf 100059853537291)) (node (node (lf 101165808402580) (lf 9150639012831959007304) (lf 101165808402580) (lf 101165808402580)) (node (lf 48933703852103) (lf 7305676356389798494246) (lf 48933703852103) (lf 48933703852103)) (lf 110621361578709332567638062) (lf 1080976069815566412)) (node (node (lf 12013887651) (lf 7305586267904576503816) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 7453376422963449479230) (lf 14966972619) (lf 14966972619)) (lf 69826908110910) (lf 900819985864507444))) (node (node (node (lf 1188959098322862084) (lf 8855337975369133785142) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3959873587) (lf 891789697939456012) (lf 3959873587) (lf 3959873587)) (lf 52232909840411) (lf 3342697)) (node (node (lf 11879587985) (lf 1080976068271767616) (lf 11879587985) (lf 11879587985)) (node (lf 1597507) (lf 7453376403172240179226) (lf 1597507) (lf 1597507)) (lf 55531914428452) (lf 116557292929082)) (node (node (lf 10805797005) (lf 8634103163766457532500) (lf 10805797005) (lf 10805797005)) (node (lf 114912455598217) (lf 91266445148198) (lf 114912455598217) (lf 114912455598217)) (lf 62129454063665) (lf 1117012563684425818)) (node (node (lf 12282355879) (lf 7305649318299359805448) (lf 12282355879) (lf 12282355879)) (node (lf 101553901350691461298454544) (lf 108858631192646) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178761) (lf 119852807749684)))) (node (node (node (node (lf 1106053) (lf 1026937269984591924) (lf 1106053) (lf 1106053)) (node (lf 58826892337187) (lf 792708308187611144) (lf 58826892337187) (lf 58826892337187)) (lf 8855446076609906933904) (lf 3211543)) (node (node (lf 9887797105876965343236) (lf 8855464076158700388406) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091735) (lf 909808495569223700) (lf 105015777091735) (lf 105015777091735)) (lf 15101321423) (lf 131950724382764)) (node (node (lf 1243039678052057092) (lf 1117024657037197376) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 97926681115943860034904068) (lf 7453376406470775062560) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 8121032777) (lf 123154362794048)) (node (node (lf 14966595743) (lf 9150612004428334268512) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921925) (lf 909828291610361904) (lf 44535388921925) (lf 44535388921925)) (lf 2023603) (lf 119852807651372))) (node (node (node (lf 872488965) (lf 1117018059967332404) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 7674755336560062316552) (lf 3288719403) (lf 3288719403)) (lf 1744981) (lf 3211559)) (node (node (lf 1433745) (lf 1008916274136809530) (lf 1433745) (lf 1433745)) (node (lf 34088820293658) (lf 909828289865531414) (lf 34088820293658) (lf 34088820293658)) (lf 53332689952801) (lf 128652189450292)) (node (node (lf 10805764245) (lf 8634058121173113978952) (lf 10805764245) (lf 10805764245)) (node (lf 43435608825923) (lf 7453277329477995986980) (lf 43435608825923) (lf 43435608825923)) (lf 130857655943338) (lf 1008916276754251848)) (node (node (lf 15100813471) (lf 6124949611188743929864) (lf 15100813471) (lf 15100813471)) (node (lf 7449747535) (lf 909835988728627270) (lf 7449747535) (lf 7449747535)) (lf 17114783927) (lf 1008922871206674476))) (node (node (node (lf 13221666949) (lf 954863182198341686) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622125) (lf 7453223273088327909388) (lf 35737416622125) (lf 35737416622125)) (lf 14966907031) (lf 3211583)) (node (node (lf 2214731785) (lf 1080989262411497530) (lf 2214731785) (lf 2214731785)) (node (lf 140200551833759) (lf 8781559988681230073878) (lf 140200551833759) (lf 140200551833759)) (lf 876643) (lf 954863185889493046)) (node (node (lf 1269787) (lf 8855392030659290234956) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 855785095410728998) (lf 48933166964745) (lf 48933166964745)) (lf 140203907735759) (lf 981901276328181844)) (node (node (lf 29140078338083) (lf 6125012661583527231496) (lf 29140078338083) (lf 29140078338083)) (node (lf 16040845519) (lf 7674755366246876266558) (lf 16040845519) (lf 16040845519)) (lf 140204243271902) (lf 1026920777309929524))) (node (node (node (lf 1188989885118226438) (lf 9150503894947532996662) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12282388643) (lf 7453160227091591118868) (lf 12282388643) (lf 12282388643)) (lf 50033282596890) (lf 3252619)) (node (node (lf 1543675923) (lf 1053958868151468096) (lf 1543675923) (lf 1543675923)) (node (lf 13356277955) (lf 909811793030365210) (lf 13356277955) (lf 13356277955)) (lf 125909249589412) (lf 123154631229498)) (node (node (lf 10805747853) (lf 8855491114249139077204) (lf 10805747853) (lf 10805747853)) (node (lf 114362699792520) (lf 8781442906086034505770) (lf 114362699792520) (lf 114362699792520)) (lf 62129386946608) (lf 1080987064931844192)) (node (node (lf 11208532105) (lf 7010510420318724866056) (lf 11208532105) (lf 11208532105)) (node (lf 123709085573321) (lf 936859780147445834) (lf 123709085573321) (lf 123709085573321)) (lf 3293449) (lf 131948912050228)))) (node (node (node (node (lf 1138823) (lf 1144030862041055284) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 7453340364479616499720) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 5704933443) (lf 3326231)) (node (node (lf 13758505101) (lf 9150639002936354357302) (lf 13758505101) (lf 13758505101)) (node (lf 135802505322647) (lf 7453178242589612261398) (lf 135802505322647) (lf 135802505322647)) (lf 140202833862815) (lf 9328607284)) (node (node (lf 1220741) (lf 8043699260418551283784) (lf 1220741) (lf 1220741)) (node (lf 117111747322053) (lf 7674755349754201849888) (lf 117111747322053) (lf 117111747322053)) (lf 66528037642313) (lf 125353654517824)) (node (node (lf 12819095703) (lf 9150666047623862812768) (lf 12819095703) (lf 12819095703)) (node (lf 43985633050636) (lf 891809489148756016) (lf 43985633050636) (lf 43985633050636)) (lf 135255098540210) (lf 900819985864507436))) (node (node (node (lf 1409392645) (lf 1144042956669141044) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 8781559980984648679432) (lf 4228243499) (lf 4228243499)) (lf 48933972254741) (lf 3162411)) (node (node (lf 1695883) (lf 1117002666804314170) (lf 1695883) (lf 1695883)) (node (lf 35738356244535) (lf 7305793441184017317910) (lf 35738356244535) (lf 35738356244535)) (lf 53332622835744) (lf 131950724382772)) (node (node (lf 12416458903) (lf 8634085142770878251080) (lf 12416458903) (lf 12416458903)) (node (lf 12027628456416746422278) (lf 7453367401470543560740) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 69826572574827) (lf 1053952273296474184)) (node (node (lf 15100813457) (lf 7453115184498247565320) (lf 15100813457) (lf 15100813457)) (node (lf 6375989319) (lf 111063023157322) (lf 6375989319) (lf 6375989319)) (lf 8121139304) (lf 1144034160575987756))) (node (node (node (lf 188423) (lf 1053942375476887606) (lf 188423) (lf 188423)) (node (lf 11216124826914795126800) (lf 7453250294686092181516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 135254024700054) (lf 3342661)) (node (node (lf 5436088337) (lf 1117024657037197370) (lf 5436088337) (lf 5436088337)) (node (lf 139650795946142) (lf 7453232287984164061210) (lf 139650795946142) (lf 139650795946142)) (lf 15369789603) (lf 1080963975187660854)) (node (node (lf 10404368998033136959498) (lf 9150611993433217990732) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57729259970569) (lf 7453376409769309945894) (lf 57729259970569) (lf 57729259970569)) (lf 1144046262788374734) (lf 1080980467862077524)) (node (node (lf 55528894341157) (lf 693629115311538184) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192783) (lf 891820485338775620) (lf 62128917192783) (lf 62128917192783)) (lf 1148553160883421374) (lf 1144014369366392884))) (node (node (node (lf 1138699) (lf 9150539923744552026166) (lf 1138699) (lf 1138699)) (node (lf 3557179412) (lf 7453232284685629177876) (lf 3557179412) (lf 3557179412)) (lf 122060489179290) (lf 9328558124)) (node (node (lf 5570256915) (lf 1026940568519524416) (lf 5570256915) (lf 5570256915)) (node (lf 13624729795) (lf 7305649331493499338784) (lf 13624729795) (lf 13624729795)) (lf 7449944103) (lf 131948912001035)) (node (node (lf 1302559) (lf 9372062998708729348180) (lf 1302559) (lf 1302559)) (node (lf 58829979623499) (lf 101166478983210) (lf 58829979623499) (lf 58829979623499)) (lf 132507124760752) (lf 1080989264223535204)) (node (node (lf 12416589989) (lf 747672311913824264) (lf 12416589989) (lf 12416589989)) (node (lf 132505178579145) (lf 114356189331536) (lf 132505178579145) (lf 132505178579145)) (lf 3244301) (lf 981894675969933364)))) (node (node (node (node (lf 1204363) (lf 1144034160575987764) (lf 1204363) (lf 1204363)) (node (lf 128654337392778) (lf 882780299661443080) (lf 128654337392778) (lf 128654337392778)) (lf 14698586323) (lf 3277083)) (node (node (lf 253969) (lf 109955995140154) (lf 253969) (lf 253969)) (node (lf 9076626847213796245654) (lf 7453223278585886048278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 140202699612367) (lf 112159514787892)) (node (node (lf 10256632915856606773254) (lf 9150503904843137646664) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377247941) (lf 8781559994178788212768) (lf 125908377247941) (lf 125908377247941)) (lf 58830516477995) (lf 136348770959424)) (node (node (lf 53330676293663) (lf 9372026978707803340900) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912724033677) (lf 8191264192615101841456) (lf 114912724033677) (lf 114912724033677)) (lf 8121147447) (lf 136347495383084))) (node (node (node (lf 4630683653) (lf 900819985864540214) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 1071931485487562760) (lf 12819243183) (lf 12819243183)) (lf 48384216432660) (lf 3309867)) (node (node (lf 1433759) (lf 1026937269984591930) (lf 1433759) (lf 1433759)) (node (lf 35738356211743) (lf 891795195497594902) (lf 35738356211743) (lf 35738356211743)) (lf 15101313232) (lf 136348770959412)) (node (node (lf 12416360585) (lf 8855464086054305038408) (lf 12416360585) (lf 12416360585)) (node (lf 1646665) (lf 909817291662245924) (lf 1646665) (lf 1646665)) (lf 69826572574799) (lf 1144024265575612488)) (node (node (lf 11476967587) (lf 7453151213295266594824) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 114361558040656) (lf 14027448519) (lf 14027448519)) (lf 16712122552) (lf 1144039658134208556))) (node (node (node (lf 1237127) (lf 8043681236124437119030) (lf 1237127) (lf 1237127)) (node (lf 131953275027600) (lf 909828289194442764) (lf 131953275027600) (lf 131953275027600)) (lf 66526963769429) (lf 3178833)) (node (node (lf 11879456909) (lf 1026930672914726976) (lf 11879456909) (lf 11879456909)) (node (lf 4362584112) (lf 101165405241370) (lf 4362584112) (lf 4362584112)) (lf 57731139264549) (lf 1144014370239397942)) (node (node (lf 14698143899) (lf 9150566961834990714964) (lf 14698143899) (lf 14698143899)) (node (lf 57730333745161) (lf 7674755353052736733222) (lf 57730333745161) (lf 57730333745161)) (lf 1144045712696787118) (lf 1144030862645379156)) (node (node (lf 125355399856260) (lf 720650714149552136) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843418129) (lf 8781560015069509140550) (lf 62127843418129) (lf 62127843418129)) (lf 3252619) (lf 131948912001076))) (node (node (node (lf 614411) (lf 9150566945342316298294) (lf 614411) (lf 614411)) (node (lf 30239992635415) (lf 7453340371076686266388) (lf 30239992635415) (lf 30239992635415)) (lf 53332690034767) (lf 9328656428)) (node (node (lf 12013723795) (lf 1053965465221333056) (lf 12013723795) (lf 12013723795)) (node (lf 46734412128323) (lf 7453250305681208459296) (lf 46734412128323) (lf 46734412128323)) (lf 531485236149370950) (lf 136348770959418)) (node (node (lf 6375612447) (lf 9150612001129799385178) (lf 6375612447) (lf 6375612447)) (node (lf 129206509478091) (lf 7674737340853250474026) (lf 129206509478091) (lf 129206509478091)) (lf 974931) (lf 1080992562489983082)) (node (node (lf 101166882275492) (lf 7305676339897124077576) (lf 101166882275492) (lf 101166882275492)) (lf 132506252353737) (lf 3244303) (lf 1080973869248479284))))) (node (node (node (node (node (lf 286725) (lf 1117004865827602484) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 7305703361494888349704) (lf 1400875) (lf 1400875)) (lf 8265082710607389065360) (lf 3227925)) (node (node (lf 1155085) (lf 9150593966940080570422) (lf 1155085) (lf 1155085)) (node (lf 531454995955236886) (lf 7674755343157132083220) (lf 531454995955236886) (lf 531454995955236886)) (lf 123710025195727) (lf 123154362794028)) (node (node (lf 46732801122323) (lf 1144039658134208576) (lf 46732801122323) (lf 46732801122323)) (node (lf 55531042054213) (lf 7453340377673756033056) (lf 55531042054213) (lf 55531042054213)) (lf 7047258185) (lf 112159514787904)) (node (node (lf 6375596055) (lf 9372063002007264231514) (lf 6375596055) (lf 6375596055)) (node (lf 8634058123378647646346) (lf 8191264189316566958122) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 64877763379250) (lf 1144050654123114616))) (node (node (node (lf 1597603) (lf 1144037459110920244) (lf 1597603) (lf 1597603)) (node (lf 26391299309604) (lf 8191246156226359771144) (lf 26391299309604) (lf 26391299309604)) (lf 1728659) (lf 3277089)) (node (node (lf 1187979) (lf 918844280247222330) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 7305703369191469744150) (lf 34638576050203) (lf 34638576050203)) (lf 1843297) (lf 125351036878859)) (node (node (lf 1499287) (lf 9150539933640156676168) (lf 1499287) (lf 1499287)) (node (lf 8412670172895966150788) (lf 7305676355290286866468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411962059) (lf 918844284475113544)) (node (node (lf 10625756967207516225552) (lf 9372063014101892137072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114362968211596) (lf 909831590682116158) (lf 114362968211596) (lf 114362968211596)) (lf 2040055) (lf 1080973869248479276))) (node (node (node (lf 11074117765) (lf 1116992771199549494) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 7305631306099873546252) (lf 12819226791) (lf 12819226791)) (lf 117112082825364) (lf 3309873)) (node (node (lf 1140957193) (lf 1026943867054456890) (lf 1140957193) (lf 1140957193)) (node (lf 96114251527134608856825886) (lf 909809594007109654) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1859683) (lf 100064886784054)) (node (node (lf 101165137297544) (lf 9150666034429723279432) (lf 101165137297544) (lf 101165137297544)) (node (lf 57729796874311) (lf 7453250308979743342630) (lf 57729796874311) (lf 57729796874311)) (lf 140203907735787) (lf 1080976070084001868)) (node (node (lf 15235113123) (lf 7453160220494521352200) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 7674737351848366751806) (lf 16040714443) (lf 16040714443)) (lf 69826907979838) (lf 954863182198259764))) (node (node (node (lf 9740205138888510980100) (lf 9150485880549023481910) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959840803) (lf 891789699013197836) (lf 3959840803) (lf 3959840803)) (lf 50033349713947) (lf 3244399)) (node (node (lf 14027071633) (lf 1117004865827602496) (lf 14027071633) (lf 14027071633)) (node (lf 5033730115) (lf 7674737332057157451802) (lf 5033730115) (lf 5033730115)) (lf 125909316706469) (lf 116553870163979)) (node (node (lf 1319067) (lf 8855464092651374805076) (lf 1319067) (lf 1319067)) (node (lf 114362699792580) (lf 828759099868315690) (lf 114362699792580) (lf 114362699792580)) (lf 62129789796432) (lf 1026943869403299936)) (node (node (lf 819750800901554310) (lf 7453223270889304653832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553901350691461164236816) (lf 1071965570348023878) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3211529) (lf 123151745286196)))) (node (node (node (node (lf 1138821) (lf 1053958868151468084) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 891813890416492552) (lf 58827831877675) (lf 58827831877675)) (lf 8855446076609772716176) (lf 3227927)) (node (node (lf 81000834017446539126980612) (lf 9150611981338590085174) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642841255) (lf 8781559987581718446100) (lf 105015642841255) (lf 105015642841255)) (lf 17114603743) (lf 136347495268359)) (node (node (lf 1220755) (lf 1144046255204073536) (lf 1220755) (lf 1220755)) (node (lf 125907571876035) (lf 7674737335355692335136) (lf 125907571876035) (lf 125907571876035)) (lf 66528037642341) (lf 123154631229504)) (node (node (lf 10671579287) (lf 9371972933313251541088) (lf 10671579287) (lf 10671579287)) (node (lf 42336231399437) (lf 7453340386469849055280) (lf 42336231399437) (lf 42336231399437)) (lf 1859795) (lf 123151745187884))) (node (node (node (lf 1409359877) (lf 1144039658134208564) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 909801897425715208) (lf 3288719399) (lf 3288719399)) (lf 48933972369477) (lf 3227943)) (node (node (lf 1695889) (lf 1026930672914726970) (lf 1695889) (lf 1695889)) (node (lf 34088820228122) (lf 101165136936982) (lf 34088820228122) (lf 34088820228122)) (lf 53332287299617) (lf 131948911951879)) (node (node (lf 10134659209) (lf 8855419050058031251528) (lf 10134659209) (lf 10134659209)) (node (lf 4899528771) (lf 855785095276511268) (lf 4899528771) (lf 4899528771)) (lf 129207784521898) (lf 1008916277022687304)) (node (node (lf 1319057) (lf 6272523563778688778248) (lf 1319057) (lf 1319057)) (node (lf 5302214727) (lf 108863999901766) (lf 5302214727) (lf 5302214727)) (lf 2023607) (lf 1026937269984591916))) (node (node (node (lf 13221798021) (lf 981884780365217846) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 7453232280287582666764) (lf 62126769446959) (lf 62126769446959)) (lf 135254830104774) (lf 3244351)) (node (node (lf 3288473609) (lf 1117018059967332410) (lf 3288473609) (lf 3288473609)) (node (lf 105015575691422) (lf 82470352125974) (lf 105015575691422) (lf 105015575691422)) (lf 811075) (lf 1008906381149601846)) (node (node (lf 50031738740763) (lf 9150539935839179931724) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259986953) (lf 909828290939273254) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735727) (lf 1008922873824018516)) (node (node (lf 55528357404707) (lf 6272586614173472079880) (lf 55528357404707) (lf 55528357404707)) (node (lf 1712209) (lf 909831584239665214) (lf 1712209) (lf 1712209)) (lf 140204243271870) (lf 1053942375476805684))) (node (node (node (lf 1187977) (lf 8265096208204882935862) (lf 1187977) (lf 1187977)) (node (lf 12282388627) (lf 7453178241490100633620) (lf 12282388627) (lf 12282388627)) (lf 122610245001371) (lf 3187075)) (node (node (lf 1812111379) (lf 1080980466318344256) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 8191264180520473935898) (lf 13624713411) (lf 13624713411)) (lf 15369535652) (lf 125351036928011)) (node (node (lf 1319053) (lf 9150639019429028773972) (lf 1319053) (lf 1319053)) (node (lf 114362699776136) (lf 855785095679164458) (lf 114362699776136) (lf 114362699776136)) (lf 132507191877809) (lf 1117015861950873696)) (node (node (lf 12416589991) (lf 7305658325498614562824) (lf 12416589991) (lf 12416589991)) (node (lf 132505178595529) (lf 999910174259609674) (lf 132505178595529) (lf 132505178595529)) (lf 3326217) (lf 136347495432244)))) (node (node (node (node (lf 1204359) (lf 1008926169741606964) (lf 1204359) (lf 1204359)) (node (lf 95668988559498) (lf 855758701897170952) (lf 95668988559498) (lf 95668988559498)) (lf 5704933395) (lf 3162395)) (node (node (lf 13758472325) (lf 9150666024534118629430) (lf 13758472325) (lf 13758472325)) (node (lf 7010591510958326464662) (lf 7305631311597431685142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967070927) (lf 4295393291)) (node (node (lf 1745045) (lf 8265060189303468556360) (lf 1745045) (lf 1745045)) (node (lf 125907840344261) (lf 909815091565248544) (lf 125907840344261) (lf 125907840344261)) (lf 13282196226605860028488) (lf 128652189450304)) (node (node (lf 14966579351) (lf 9372063005305799114848) (lf 14966579351) (lf 14966579351)) (node (lf 114912724082885) (lf 891809490222497840) (lf 114912724082885) (lf 114912724082885)) (lf 2023543) (lf 1116992771199516716))) (node (node (node (lf 2483134469) (lf 1117024657037197364) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 936823495189987336) (lf 7449468971) (lf 7449468971)) (lf 48384216547396) (lf 3195179)) (node (node (lf 1302663) (lf 1144024264971190330) (lf 1302663) (lf 1302663)) (node (lf 35738356244527) (lf 7453367393773962166294) (lf 35738356244527) (lf 35738356244527)) (lf 436900846807679008) (lf 136347495333895)) (node (node (lf 12416376969) (lf 8855446071655795523656) (lf 12416376969) (lf 12416376969)) (node (lf 13490512067) (lf 7674755351953225105444) (lf 13490512067) (lf 13490512067)) (lf 8523751535) (lf 1080973871060746312)) (node (node (lf 2617548835) (lf 630578720528236552) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 999910180299456586) (lf 7449731143) (lf 7449731143)) (lf 8121139288) (lf 1026943867054456876))) (node (node (node (lf 319495) (lf 1116992771199598646) (lf 319495) (lf 319495)) (node (lf 11216124835161333678096) (lf 7010555458514021908492) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 135254830006422) (lf 3260743)) (node (node (lf 5436219409) (lf 1144050653250650170) (lf 5436219409) (lf 5436219409)) (node (lf 1144019320927797406) (lf 7453250302382673575962) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15772442819) (lf 1116992772206690358)) (node (node (lf 10404369013426501148682) (lf 9150639015030982262860) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 57730333810761) (lf 7674737338654227218470) (lf 57730333810761) (lf 57730333810761)) (lf 1144046262788374702) (lf 1080980466318344203)) (node (node (lf 10773348923200854310916) (lf 693629116385280008) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750395977) (lf 936856481612562500) (lf 53331750395977) (lf 53331750395977)) (lf 3162371) (lf 109955995090996))) (node (node (node (lf 106507) (lf 9371900852629469298742) (lf 106507) (lf 106507)) (node (lf 29140413874196) (lf 7453250299084138692628) (lf 29140413874196) (lf 29140413874196)) (lf 120410617757850) (lf 100064886702124)) (node (node (lf 12013707411) (lf 1080983764853276736) (lf 12013707411) (lf 12013707411)) (node (lf 15235375299) (lf 7453223284083444187168) (lf 15235375299) (lf 15235375299)) (lf 7047012391) (lf 131950724382778)) (node (node (lf 2214846491) (lf 8412724223781565628506) (lf 2214846491) (lf 2214846491)) (node (lf 58829979639883) (lf 101166479114282) (lf 58829979639883) (lf 58829979639883)) (lf 132507124760752) (lf 1117018059967332359)) (node (node (lf 11879620745) (lf 6494019600652427411464) (lf 11879620745) (lf 11879620745)) (node (lf 132506252353741) (lf 130849266532440) (lf 132506252353741) (lf 132506252353741)) (lf 3293453) (lf 1008916274136809524)))) (node (node (node (node (lf 1335435) (lf 1026943867054456884) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 882780300735184904) (lf 26941055131685) (lf 26941055131685)) (lf 14295916739) (lf 3293467)) (node (node (lf 385041) (lf 116553870213178) (lf 385041) (lf 385041)) (node (lf 9076653869361651826838) (lf 7305658333195195957270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 140202699612319) (lf 116557292929076)) (node (node (lf 1252017190627065862) (lf 8043735289215570313288) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 125907840311429) (lf 87967910264864) (lf 125907840311429) (lf 125907840311429)) (lf 60480320979018) (lf 139647037456448)) (node (node (lf 53330676293649) (lf 9372063007504822370404) (lf 53330676293649) (lf 53330676293649)) (node (lf 114362968260804) (lf 909823888732012592) (lf 114362968260804) (lf 114362968260804)) (lf 1040503) (lf 116553870213164))) (node (node (node (lf 4630814725) (lf 954863182198292534) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 7453151215494289850380) (lf 16040468655) (lf 16040468655)) (lf 117112149942421) (lf 3178801)) (node (node (lf 1695903) (lf 1117009263874179130) (lf 1695903) (lf 1695903)) (node (lf 69823350956087) (lf 8191246163922941165590) (lf 69823350956087) (lf 69823350956087)) (lf 15101313184) (lf 139647305891892)) (node (node (lf 12416458889) (lf 9150611991234194735176) (lf 12416458889) (lf 12416458889)) (node (lf 48933166964805) (lf 8781559996377811468324) (lf 48933166964805) (lf 48933166964805)) (lf 8523735147) (lf 1144024265844047944)) (node (node (lf 12013838499) (lf 666607518621007880) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 122058139484248) (lf 14966989007) (lf 14966989007)) (lf 2039992) (lf 1117021358502264876))) (node (node (node (lf 1368199) (lf 8265042165009354391606) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 7453340366678639755276) (lf 1466419) (lf 1466419)) (lf 66526426865737) (lf 3244369)) (node (node (lf 14026940557) (lf 1080973869248479296) (lf 14026940557) (lf 14026940557)) (node (lf 4362584096) (lf 101165405372442) (lf 4362584096) (lf 4362584096)) (lf 57731139018789) (lf 9328656442)) (node (node (lf 14698111123) (lf 8412724220483030745172) (lf 14698111123) (lf 14698111123)) (node (lf 114912455614661) (lf 8191264187117543702566) (lf 114912455614661) (lf 114912455614661)) (lf 1974385) (lf 1008926172627337306)) (node (node (lf 1368103) (lf 6125057697579801018376) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 936857580050448454) (lf 62128917192777) (lf 62128917192777)) (lf 3293443) (lf 136347495383092))) (node (node (node (lf 1155211) (lf 9371927874227233570870) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 7453367392674450538516) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701915) (lf 109960223064108)) (node (node (lf 14161207443) (lf 1117015860944044096) (lf 14161207443) (lf 14161207443)) (node (lf 55530505150531) (lf 7305703374689027883040) (lf 55530505150531) (lf 55530505150531)) (lf 531485236149370918) (lf 139646432919563)) (node (node (lf 2080595991) (lf 9371972930014716657754) (lf 2080595991) (lf 2080595991)) (node (lf 129207314784459) (lf 891806191687614506) (lf 129207314784459) (lf 129207314784459)) (lf 974899) (lf 1080992562758418538)) (node (node (lf 96768164659336) (lf 7453250292487068925960) (lf 96768164659336) (lf 96768164659336)) (lf 123709085524113) (lf 3260687) (lf 1117002666804314164))))) (node (node (node (node (node (lf 286739) (lf 1144026463994478644) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 7453277314084833198088) (lf 32438747504683) (lf 32438747504683)) (lf 8855378520966094717072) (lf 3326229)) (node (node (lf 42334217707533) (lf 9371954895824997842998) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015777091763) (lf 909808494495481876) (lf 105015777091763) (lf 105015777091763)) (lf 140202833862875) (lf 123154631229484)) (node (node (lf 46732801122309) (lf 1080992560946430016) (lf 46732801122309) (lf 46732801122309)) (node (lf 55531042086981) (lf 7305793446681575456800) (lf 55531042086981) (lf 55531042086981)) (lf 8121098345) (lf 116557292929088)) (node (node (lf 10805829787) (lf 8634103170363527299168) (lf 10805829787) (lf 10805829787)) (node (lf 8634058124478159274122) (lf 909820590197129258) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023651) (lf 109955995041836))) (node (node (node (lf 7158066364012550996100) (lf 1053967664244621364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26391299309580) (lf 891787499989942280) (lf 26391299309580) (lf 26391299309580)) (lf 14698569923) (lf 3227941)) (node (node (lf 1187975) (lf 954873077803057210) (lf 1187975) (lf 1187975)) (node (lf 32439015923739) (lf 7453277321781414592534) (lf 32439015923739) (lf 32439015923739)) (lf 53332690018385) (lf 125353654517812)) (node (node (lf 10671546515) (lf 8265123239698251857992) (lf 10671546515) (lf 10671546515)) (node (lf 8412670172896167501956) (lf 7453250307880231714852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 130857656139978) (lf 954873081225707592)) (node (node (lf 1319071) (lf 5903588682303826657288) (lf 1319071) (lf 1319071)) (node (lf 1695823) (lf 104465953390654) (lf 1695823) (lf 1695823)) (lf 16712130743) (lf 1117002666804314156))) (node (node (node (lf 13221601413) (lf 1144014369366425654) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 7453205258689818394636) (lf 16040583343) (lf 16040583343)) (lf 14295793812) (lf 3195187)) (node (node (lf 2214731789) (lf 1117015860944044090) (lf 2214731789) (lf 2214731789)) (node (lf 96114251522628260181950494) (lf 8191264178321450680342) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 827491) (lf 900819990092513334)) (node (node (lf 101165808402568) (lf 9372026963314640552008) (lf 101165808402568) (lf 101165808402568)) (node (lf 44535120453641) (lf 8781415882289246978086) (lf 44535120453641) (lf 44535120453641)) (lf 132507192090831) (lf 1117004865827602439)) (node (node (lf 8338730055520019054755) (lf 675614716802023432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 891817185730150462) (lf 14966972615) (lf 14966972615)) (lf 69826371108926) (lf 981884780365135924))) (node (node (node (lf 9740205138888510980100) (lf 9371846809433940754486) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959840787) (lf 909804096448970764) (lf 3959840787) (lf 3959840787)) (lf 51683154083914) (lf 3285391)) (node (node (lf 14027202705) (lf 1008922871206674496) (lf 14027202705) (lf 14027202705)) (node (lf 5033746499) (lf 891797395594592282) (lf 5033746499) (lf 5033746499)) (lf 15369781444) (lf 116557561364538)) (node (node (lf 1269909) (lf 9150611997831264501844) (lf 1269909) (lf 1269909)) (node (lf 936859236700815496) (lf 7010555475006696325162) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129789796400) (lf 1026943869671735392)) (node (node (lf 11879637157) (lf 6272640657369000624136) (lf 11879637157) (lf 11879637157)) (node (lf 123709085573325) (lf 999907975907491910) (lf 123709085573325) (lf 123709085573325)) (lf 3227913) (lf 125351036977204)))) (node (node (node (node (lf 1204357) (lf 1080980466318344244) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 909828288926007304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728595) (lf 3277079)) (node (node (lf 9887797121270329483274) (lf 9371972910223507357750) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015642841239) (lf 81370840498196) (lf 105015642841239) (lf 105015642841239)) (lf 15101321375) (lf 136348770959404)) (node (node (lf 14295408787) (lf 1144050653250650176) (lf 14295408787) (lf 14295408787)) (node (lf 125907840311491) (lf 891800693055733792) (lf 125907840311491) (lf 125907840311491)) (lf 62129454227529) (lf 125353386082368)) (node (node (lf 12819095707) (lf 8855491120846208843872) (lf 12819095707) (lf 12819095707)) (node (lf 43985633099844) (lf 7453367408067613327408) (lf 43985633099844) (lf 43985633099844)) (lf 1859763) (lf 131948911951916))) (node (node (node (lf 2483101701) (lf 1080992560946430004) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 8191264170624869285896) (lf 4228259887) (lf 4228259887)) (lf 48933972369429) (lf 3260711)) (node (node (lf 1302667) (lf 1053952271081603130) (lf 1302667) (lf 1302667)) (node (lf 32438948806682) (lf 7305766419586253045782) (lf 32438948806682) (lf 32438948806682)) (lf 53332622901328) (lf 131950455947316)) (node (node (lf 12416376981) (lf 9150566955237920948296) (lf 12416376981) (lf 12416376981)) (node (lf 5302198343) (lf 909828290805055524) (lf 5302198343) (lf 5302198343)) (lf 1957999) (lf 1026930675263766600)) (node (node (lf 1843361) (lf 6493884492663606050824) (lf 1843361) (lf 1843361)) (node (lf 6375989323) (lf 108864000032838) (lf 6375989323) (lf 6375989323)) (lf 2039929) (lf 1117009263874179116))) (node (node (node (lf 1105927) (lf 1008906378532094006) (lf 1105927) (lf 1105927)) (node (lf 62126769446957) (lf 828755799320117260) (lf 62126769446957) (lf 62126769446957)) (lf 122059885166742) (lf 3309887)) (node (node (lf 5435957257) (lf 1144039658134208570) (lf 5435957257) (lf 5435957257)) (node (lf 139650796011694) (lf 7453205266386399789082) (lf 139650796011694) (lf 139650796011694)) (lf 15772459235) (lf 1008906381418037302)) (node (node (lf 50031738707987) (lf 9150566957436944203852) (lf 50031738707987) (lf 50031738707987)) (node (lf 57730333745221) (lf 7453340380972290916390) (lf 57730333745221) (lf 57730333745221)) (lf 140203773485263) (lf 1053958870097805396)) (node (node (lf 55528894275619) (lf 7305604282303086018568) (lf 55528894275619) (lf 55528894275619)) (node (lf 53331750412365) (lf 104460584681534) (lf 53331750412365) (lf 53331750412365)) (lf 140204243140798) (lf 1080963973643681844))) (node (node (node (lf 13490069641) (lf 8412670160794827784246) (lf 13490069641) (lf 13490069641)) (node (lf 100067571941522) (lf 7453205263087864905748) (lf 100067571941522) (lf 100067571941522)) (lf 122060489244874) (lf 3219847)) (node (node (lf 5570207763) (lf 1117009263874179136) (lf 5570207763) (lf 5570207763)) (node (lf 14161584323) (lf 909811794104107034) (lf 14161584323) (lf 14161584323)) (lf 7986864233) (lf 125353654517818)) (node (node (lf 1220749) (lf 9150666041026793046100) (lf 1220749) (lf 1220749)) (node (lf 1663051) (lf 891813892698193962) (lf 1663051) (lf 1663051)) (lf 16175186128) (lf 1117015862219309152)) (node (node (lf 11879637129) (lf 7453232278088559411208) (lf 11879637129) (lf 11879637129)) (node (lf 132506252353743) (lf 111057654448202) (lf 132506252353743) (lf 132506252353743)) (lf 3178765) (lf 918844280247222324)))) (node (node (node (node (lf 1335431) (lf 1080983764853276724) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 7305793433487435923464) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 6107586627) (lf 3195163)) (node (node (lf 918813498284261508) (lf 9372026953419035902006) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925158) (lf 7453205264187376533526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114587355) (lf 9328656436)) (node (node (lf 14295408773) (lf 8412634141893413404744) (lf 14295408773) (lf 14295408773)) (node (lf 125908377215173) (lf 8191264183819008819232) (lf 125908377215173) (lf 125908377215173)) (lf 1925227) (lf 131950455947328)) (node (node (lf 14966841503) (lf 9150639028225121796196) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082829) (lf 7674755358550294872112) (lf 114912724082829) (lf 114912724082829)) (lf 8523817079) (lf 123151745237036))) (node (node (node (lf 4630618117) (lf 1144046255204073524) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 936823496263729160) (lf 4228243495) (lf 4228243495)) (lf 48384216547348) (lf 3244331)) (node (node (lf 1433735) (lf 1117004865827602490) (lf 1433735) (lf 1433735)) (node (lf 69823350956091) (lf 7453376400973216923670) (lf 69823350956091) (lf 69823350956091)) (lf 53332220182560) (lf 136348502523956)) (node (node (lf 10805747849) (lf 9150593976835685220424) (lf 10805747849) (lf 10805747849)) (node (lf 13893181639) (lf 909817290588504100) (lf 13893181639) (lf 13893181639)) (lf 7584211023) (lf 1117002667811340360)) (node (node (lf 2885984291) (lf 6124985639985762959368) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 111063023288394) (lf 7449862223) (lf 7449862223)) (lf 8121024600) (lf 1117015860944044076))) (node (node (node (lf 581639) (lf 7527172402059630149686) (lf 581639) (lf 581639)) (node (lf 16174686383) (lf 7453277316283856453644) (lf 16174686383) (lf 16174686383)) (lf 1108007568218308758) (lf 3342663)) (node (node (lf 9731940489) (lf 954873077803057216) (lf 9731940489) (lf 9731940489)) (node (lf 1144019320927797406) (lf 7453277323980437848090) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15772442787) (lf 1116992772475125814)) (node (node (lf 85232590957989897410068490) (lf 9150666036628746534988) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852041) (lf 891803991590617126) (lf 48933703852041) (lf 48933703852041)) (lf 1080995317913600174) (lf 1117009264881107028)) (node (node (lf 15369281699) (lf 7305631303900850290696) (lf 15369281699) (lf 15369281699)) (node (lf 62127843418185) (lf 909835982286176326) (lf 62127843418185) (lf 62127843418185)) (lf 3195139) (lf 116553870164020))) (node (node (node (lf 221195) (lf 8412697182392592056374) (lf 221195) (lf 221195)) (node (lf 3557064724) (lf 7453277320681902964756) (lf 3557064724) (lf 3557064724)) (lf 999919527894007962) (lf 9328607276)) (node (node (lf 14161191059) (lf 1117012562409111616) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 7305658338692754096160) (lf 1613893) (lf 1613893)) (lf 7449894951) (lf 136347495383047)) (node (node (lf 2214846487) (lf 9150593986731289870426) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 7453340383171314171946) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16174940336) (lf 1117018060974129252)) (node (node (lf 12416491657) (lf 828755799051681800) (lf 12416491657) (lf 12416491657)) (lf 123709085556881) (lf 3162383) (lf 1026930672914726964)))) (node (node (node (node (lf 1597579) (lf 1053965465221333044) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 7453376393276635529224) (lf 26941055131661) (lf 26941055131661)) (lf 14295916691) (lf 3178785)) (node (node (lf 647185) (lf 123151745286202) (lf 647185) (lf 647185)) (node (lf 9076653868811560468630) (lf 7453232285785140805654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114587343) (lf 116557561364532)) (node (node (lf 10256632915856606773254) (lf 8412670170690432434248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182341) (lf 7453232293481722200100) (lf 125908377182341) (lf 125908377182341)) (lf 60480320978986) (lf 139647305891904)) (node (node (lf 1297071879269629968) (lf 9150666053121420951658) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 936861435992506508) (lf 8781560002974881234992) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800631) (lf 136347495432236))) (node (node (node (lf 9463472261) (lf 981884780365168694) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 7305586270103599759372) (lf 11745452199) (lf 11745452199)) (lf 14295908548) (lf 3211569)) (node (node (lf 1695919) (lf 1144030862041055290) (lf 1695919) (lf 1695919)) (node (lf 34638576148511) (lf 891795196571336726) (lf 34638576148511) (lf 34638576148511)) (lf 123709957996704) (lf 100059450884107)) (node (node (lf 828750302433935496) (lf 9371972920119112007752) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 57729259987013) (lf 90166933520420) (lf 57729259987013) (lf 57729259987013)) (lf 7449960527) (lf 954875280517398604)) (node (node (lf 15235063971) (lf 6124994647185017716744) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 12348883032) (lf 16040730831) (lf 16040730831)) (lf 2089087) (lf 1117024657037197356))) (node (node (node (lf 1630343) (lf 8412616117599299239990) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 7453367388276404027404) (lf 3691421747) (lf 3691421747)) (lf 66526963769417) (lf 3318163)) (node (node (lf 11879456905) (lf 1117002666804314176) (lf 11879456905) (lf 11879456905)) (node (lf 35738289045536) (lf 7453340374375221149722) (lf 35738289045536) (lf 35738289045536)) (lf 57181383442500) (lf 109960223064122)) (node (node (lf 981871590588432522) (lf 8634085149367948017748) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 110514274869385) (lf 909818391173873702) (lf 110514274869385) (lf 110514274869385)) (lf 62129856913457) (lf 1080983766396960858)) (node (node (lf 10846928735012479320070) (lf 6272631650169745866760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843385361) (lf 936857581124190278) (lf 62127843385361) (lf 62127843385361)) (lf 3318163) (lf 109955995140148))) (node (node (node (lf 1269899) (lf 8412724203990356328502) (lf 1269899) (lf 1269899)) (node (lf 65425170161703) (lf 7453376399873705295892) (lf 65425170161703) (lf 65425170161703)) (lf 69825498701903) (lf 109960491499564)) (node (node (lf 12013756563) (lf 1144037459110920256) (lf 12013756563) (lf 12013756563)) (node (lf 55531042021443) (lf 7453277327278972731424) (lf 55531042021443) (lf 55531042021443)) (lf 531485235746488358) (lf 139647305891898)) (node (node (lf 4228112411) (lf 9150639022727563657306) (lf 4228112411) (lf 4228112411)) (node (lf 129207314768067) (lf 8781541985277836836906) (lf 129207314768067) (lf 129207314768067)) (lf 811091) (lf 1117021359777448042)) (node (node (lf 101166211170440) (lf 765686709349597192) (lf 101166211170440) (lf 101166211170440)) (lf 132505178546321) (lf 3293455) (lf 1144024264971190324))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008922871206674484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 792708307113869320) (lf 58827026571307) (lf 58827026571307)) (lf 8855446076609906966672) (lf 3162391)) (node (node (lf 9887652990688889487364) (lf 8634103147273783115830) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091751) (lf 8191264177221939052564) (lf 105015777091751) (lf 105015777091751)) (lf 123710025195679) (lf 125353654517804)) (node (node (lf 1243022085866012676) (lf 1117021358502264896) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 55530505150469) (lf 7453367399271520305184) (lf 55530505150469) (lf 55530505150469)) (lf 7584161865) (lf 116557561364544)) (node (node (lf 12819112095) (lf 8855464099248444571744) (lf 12819112095) (lf 12819112095)) (node (lf 1679437) (lf 8781559999676346351658) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 116553870114860))) (node (node (node (lf 1089541) (lf 1080989262411497524) (lf 1089541) (lf 1089541)) (node (lf 26391299260428) (lf 8781541966586139164680) (lf 26391299260428) (lf 26391299260428)) (lf 14698569875) (lf 3162407)) (node (node (lf 1302673) (lf 981894675969933370) (lf 1302673) (lf 1302673)) (node (lf 34088820293674) (lf 891813891356016662) (lf 34088820293674) (lf 34088820293674)) (lf 53332690018337) (lf 128651921014836)) (node (node (lf 12282159251) (lf 8412697192288196706376) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 7010555471708161441828) (lf 1630279) (lf 1630279)) (lf 130857656139946) (lf 954873081494143048)) (node (node (lf 15100813471) (lf 6051162634893771505672) (lf 15100813471) (lf 15100813471)) (node (lf 6376005711) (lf 909834889216999492) (lf 6376005711) (lf 6376005711)) (lf 2089207) (lf 1117004865827602476))) (node (node (node (lf 11074183301) (lf 900819985864589366) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 7010501415318493364236) (lf 1450033) (lf 1450033)) (lf 14967005335) (lf 3162431)) (node (node (lf 3288473613) (lf 1144037459110920250) (lf 3288473613) (lf 3288473613)) (node (lf 140200551833775) (lf 909809595080851478) (lf 140200551833775) (lf 140200551833775)) (lf 7181475939) (lf 954863185621057590)) (node (node (lf 101165808386184) (lf 9372062992111659581512) (lf 101165808386184) (lf 101165808386184)) (node (lf 57730333745223) (lf 7453277330577507614758) (lf 57730333745223) (lf 57730333745223)) (lf 132507192090799) (lf 1117004867103031372)) (node (node (lf 1351717) (lf 675614717875765256) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 891817186803892286) (lf 16040714439) (lf 16040714439)) (lf 140203773386943) (lf 1008906378532012084))) (node (node (node (lf 1188989884648439812) (lf 8855355989767643299894) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 92484965266054652776169490) (lf 909804097522712588) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 51683154083866) (lf 3309935)) (node (node (lf 7674638256168252833928) (lf 1026937269984591936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3615931174303144902723) (lf 7674755346455666966554) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 15369781412) (lf 119856096297018)) (node (node (lf 1269901) (lf 9371972926716181774420) (lf 1269901) (lf 1269901)) (node (lf 110514207752328) (lf 7453277332776530870314) (lf 110514207752328) (lf 110514207752328)) (lf 62129789599792) (lf 1053965467436007520)) (node (node (lf 12416508069) (lf 828753600028393480) (lf 12416508069) (lf 12416508069)) (node (lf 132505178595533) (lf 936859779073704010) (lf 132505178595533) (lf 132505178595533)) (lf 3260681) (lf 128649974513716)))) (node (node (node (node (lf 1597573) (lf 1117009263874179124) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 7305766411889671651336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 6107603027) (lf 3293463)) (node (node (lf 9887797121270128132100) (lf 8855491097756464660534) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015642742935) (lf 7305604289999667413014) (lf 105015642742935) (lf 105015642742935)) (lf 140202833862863) (lf 100059182432267)) (node (node (lf 14295408787) (lf 7822338331533634011208) (lf 14295408787) (lf 14295408787)) (node (lf 125908377182403) (lf 891800694129475616) (lf 125908377182403) (lf 125908377182403)) (lf 66527500738633) (lf 125351036977163)) (node (node (lf 14966579355) (lf 9150639026026098540640) (lf 14966579355) (lf 14966579355)) (node (lf 43985633099788) (lf 7453376415266868084784) (lf 43985633099788) (lf 43985633099788)) (lf 1728691) (lf 136347495333932))) (node (node (node (lf 4630585349) (lf 1117021358502264884) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 909801898499457032) (lf 3154468903) (lf 3154468903)) (lf 46734814781461) (lf 3309863)) (node (node (lf 1433739) (lf 1080973869248479290) (lf 1433739) (lf 1433739)) (node (lf 1564735) (lf 7453340372176197894166) (lf 1564735) (lf 1564735)) (lf 53332622901280) (lf 131948911951883)) (node (node (lf 10805764233) (lf 8412724213885960978504) (lf 10805764233) (lf 10805764233)) (node (lf 5302181955) (lf 7453340379872779288612) (lf 5302181955) (lf 5302181955)) (lf 7584211051) (lf 1026930675532202056)) (node (node (lf 15100813457) (lf 7305541231908302716936) (lf 15100813457) (lf 15100813457)) (node (lf 7449731147) (lf 936859785516154954) (lf 7449731147) (lf 7449731147)) (lf 66528373178456) (lf 1117012562409111596))) (node (node (node (lf 73735) (lf 1026920777310011446) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 7010528436916257636364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 135254830104726) (lf 3350935)) (node (node (lf 3288604689) (lf 1117021358502264890) (lf 3288604689) (lf 3288604689)) (node (lf 139650796011678) (lf 7453223280784909303834) (lf 139650796011678) (lf 139650796011678)) (lf 15369789635) (lf 1026920779927552054)) (node (node (lf 10404224882845061103626) (lf 9150593979034708475980) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 48933166948361) (lf 7453367402570055188518) (lf 48933166948361) (lf 48933166948361)) (lf 140203773485231) (lf 1053958870366240852)) (node (node (lf 29140078338053) (lf 7453178234893030866952) (lf 29140078338053) (lf 29140078338053)) (node (lf 62127843434569) (lf 891820484265033796) (lf 62127843434569) (lf 62127843434569)) (lf 140203706269886) (lf 1116992771199516724))) (node (node (node (lf 1646729) (lf 8855392018564662329398) (lf 1646729) (lf 1646729)) (node (lf 3557179428) (lf 7453223277486374420500) (lf 3557179428) (lf 3557179428)) (lf 122060489244826) (lf 9328558087)) (node (node (lf 1812127763) (lf 1144030862041055296) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 8781559990880253329434) (lf 15235326147) (lf 15235326147)) (lf 7449944135) (lf 128652189450298)) (node (node (lf 87971266199692) (lf 9372026969911710318676) (lf 87971266199692) (lf 87971266199692)) (node (lf 58829040083011) (lf 909828291207708714) (lf 58829040083011) (lf 58829040083011)) (lf 16175186096) (lf 1144037459715145824)) (node (node (lf 12416508041) (lf 747672310840082440) (lf 12416508041) (lf 12416508041)) (node (lf 123709085556937) (lf 1071967769371410506) (lf 123709085556937) (lf 123709085556937)) (lf 3195149) (lf 954873077803057204)))) (node (node (node (node (lf 1597575) (lf 1117012562409111604) (lf 1597575) (lf 1597575)) (node (lf 128654538793098) (lf 7453367386077380771848) (lf 128654538793098) (lf 128654538793098)) (lf 1745107) (lf 3244315)) (node (node (lf 139275) (lf 9372062982216054931510) (lf 139275) (lf 139275)) (node (lf 9076653869361651925142) (lf 7305649325995941199894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967070879) (lf 109960223064116)) (node (node (lf 1237015) (lf 8633995070778330677320) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 909815092638990368) (lf 125907571875973) (lf 125907571875973)) (lf 61030076604459) (lf 136348502523968)) (node (node (lf 1318945) (lf 9150666049822886068324) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 909823887658270768) (lf 112713566560397) (lf 112713566560397)) (lf 991351) (lf 131948912001068))) (node (node (node (lf 2483200005) (lf 1144050653250650164) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 74773770731528) (lf 11879702699) (lf 11879702699)) (lf 46734747664404) (lf 3260715)) (node (node (lf 1695879) (lf 1008922871206674490) (lf 1695879) (lf 1695879)) (node (lf 35738356211759) (lf 7674737329858134196246) (lf 35738356211759) (lf 35738356211759)) (lf 123710025113761) (lf 136347495333899)) (node (node (lf 12416458901) (lf 8634103157169387765832) (lf 12416458901) (lf 12416458901)) (node (lf 927851487757353094) (lf 8191264186018032074788) (lf 927851487757353094) (lf 927851487757353094)) (lf 7584210991) (lf 1117002668079775816)) (node (node (lf 2886000675) (lf 7305577260705321746440) (lf 2886000675) (lf 2886000675)) (node (lf 14027448523) (lf 1071967774337515594) (lf 14027448523) (lf 14027448523)) (lf 2040054) (lf 1117018059967332396))) (node (node (node (lf 1122439) (lf 7822320307239519846454) (lf 1122439) (lf 1122439)) (node (lf 16174686353) (lf 855785093665898508) (lf 16174686353) (lf 16174686353)) (lf 53332287332425) (lf 3195211)) (node (node (lf 10805715085) (lf 1008916274136809536) (lf 10805715085) (lf 10805715085)) (node (lf 35738356162593) (lf 909828290133966874) (lf 35738356162593) (lf 35738356162593)) (lf 1876069) (lf 1144014369970962486)) (node (node (lf 10671579283) (lf 9372062994310682837068) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874249) (lf 891803992664358950) (lf 57729796874249) (lf 57729796874249)) (lf 1144046262788145326) (lf 1117009265149542484)) (node (node (lf 15369281669) (lf 7453205256490795139080) (lf 15369281669) (lf 15369281669)) (node (lf 62128917192781) (lf 909835983359918150) (lf 62128917192781) (lf 62128917192781)) (lf 3227907) (lf 123151745237044))) (node (node (node (lf 352267) (lf 8855419040162426601526) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 909828289731313684) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 4295327755)) (node (node (lf 10403111059) (lf 1026943867054456896) (lf 10403111059) (lf 10403111059)) (node (lf 42336097181763) (lf 7453232291282698944544) (lf 42336097181763) (lf 42336097181763)) (lf 7449665575) (lf 136347495383051)) (node (node (lf 4228128799) (lf 8855464095949909688410) (lf 4228128799) (lf 4228128799)) (node (lf 120410416455883) (lf 7453376411968333201450) (lf 120410416455883) (lf 120410416455883)) (lf 974947) (lf 1117018061242564708)) (node (node (lf 12416589961) (lf 7010528434717234380808) (lf 12416589961) (lf 12416589961)) (lf 132505178579089) (lf 3211535) (lf 1053952271081603124)))) (node (node (node (node (lf 1335443) (lf 1080987063388209204) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 7674737322161552801800) (lf 24741897609229) (lf 24741897609229)) (lf 1794259) (lf 3211553)) (node (node (lf 385055) (lf 125351036977210) (lf 385055) (lf 385055)) (node (lf 1515703) (lf 7305676347593705472022) (lf 1515703) (lf 1515703)) (lf 17114587295) (lf 119856096297012)) (node (node (lf 12282159251) (lf 8634031099575349706824) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172896167502018) (lf 828755800930730020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 60480320782378) (lf 918844280247222279)) (node (node (lf 1297089471455674384) (lf 9372026982006338224234) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 114362968260748) (lf 96764003287088) (lf 114362968260748) (lf 114362968260748)) (lf 974903) (lf 954873077803057196))) (node (node (node (lf 13221568645) (lf 1008906378532044854) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 7453160222693544607756) (lf 12819226795) (lf 12819226795)) (lf 14295908500) (lf 3244337)) (node (node (lf 7600842271574581133446) (lf 1080983764853276730) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 69823216705591) (lf 8781541974282720559126) (lf 69823216705591) (lf 69823216705591)) (lf 123709957996704) (lf 100064886734902)) (node (node (lf 87970997764232) (lf 8855491107652069310536) (lf 87970997764232) (lf 87970997764232)) (node (lf 40136939708425) (lf 828755801064947750) (lf 40136939708425) (lf 40136939708425)) (lf 8523735087) (lf 1008918476045942860)) (node (node (lf 11476983971) (lf 6272568599774962565128) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 7453367415764194721854) (lf 13893198023) (lf 13893198023)) (lf 69826908110942) (lf 1144050653250650156))) (node (node (node (lf 1122313) (lf 8633977046484216512566) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 7453376395475658784780) (lf 3959857203) (lf 3959857203)) (lf 1794139) (lf 3342687)) (node (node (lf 14026940553) (lf 1144024264971190336) (lf 14026940553) (lf 14026940553)) (node (lf 4362469408) (lf 7453367395972985421850) (lf 4362469408) (lf 4362469408)) (lf 57181383442468) (lf 109960491499578)) (node (node (lf 10805797013) (lf 9150593983432754987092) (lf 10805797013) (lf 10805797013)) (node (lf 114912455614601) (lf 8781559997477323096102) (lf 114912455614601) (lf 114912455614601)) (lf 62129856716849) (lf 1117012563415990362)) (node (node (lf 12282290339) (lf 6493992579054663139336) (lf 12282290339) (lf 12282290339)) (node (lf 101553901350691461298487312) (lf 999907975236354118) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326211) (lf 116553870213172))) (node (node (node (lf 1400971) (lf 8634085132875273601078) (lf 1400971) (lf 1400971)) (node (lf 531458844581576742) (lf 891794095985967124) (lf 531458844581576742) (lf 531458844581576742)) (lf 12913288357382577569822) (lf 116557292929068)) (node (node (lf 7748434236364146507923) (lf 1080989262411497536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 891813892027105312) (lf 46734412161093) (lf 46734412161093)) (lf 7584161893) (lf 109960223064128)) (node (node (lf 6375596059) (lf 9150666044325327929434) (lf 6375596059) (lf 6375596059)) (node (lf 8043708269824413548682) (lf 7674755355251759988778) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811059) (lf 1117024658312331376)) (node (node (lf 101166882275464) (lf 8191120055436793167880) (lf 101166882275464) (lf 101166882275464)) (lf 132506252353681) (lf 3178773) (lf 1008918473160097844))))))
set_option maxRecDepth 524288 in
private def p20388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f02045c22d0116093c5698aa102fa09ec5b780ef00a6047402981f5194e2c92127c22d049e2a4413d81b700ee014c61c862b0cd218d4106821b159e07d456b424f836e01dc029822d0546084431a86330cd219b4315863d049e033c6508aa902762a52127c053045a30e465f827b027607d454a8a9905ae093a2fac17d00a609ec63e408b81162b422ecc0511885022e5a18a9d01de01440be82a300ee08b40a786170c3219a4332860b0c6e31f41088cbf036a01a60fa8b1c80cb022c0328b4d17162b745088aaf0a7229e402080cb00a6181c03485f501b61762303c0ef02f617843358607192517d60658061005e2efc034807b012a0e642eccbc906aa2f2a29cc0ef07bf05ec0658053191a3172194ccaf074e12a42fa866b0c3a19640d1824d07bd0556621820c80cb01945a38b4313da2b4454e8077054605f4077814f0196013c1518077045a185c30c86690cca179431b81548343013c0304155993e0842032c053046a0ca465f827b15222a944e18aa100ea05f406582a3036e084431a86330c7219a4336865d0bca17dc30f863d0c92186c05083a502aa117c0328ac50bb22a5416b82530586156c29c85bd1592155c05c81a109411766065813718ba29a2032c0cb014232bc1d88ac1156a301c559802f00ca0d445634155819601d40aa800100c10ca611a8329139e2b5454880cb030217a2107c5850a55022e04585d90c522d1c5a189ed15a2292c11680770546032c014821d18e6083a325c13714e118a613d864b152117660458629011601d40be8329168e2d0c4f68a9d149608b4151804f01de08742ec820e865305f403a8053046a0ca45b38aa5054606dc0778bc1842217662ec8634865308d4029807506520a8c0db82110c6a19a43158c38865308d40be8cc71541022e5a68b8b15ba2dd45088aaf14b6014c1158075036e032c0bd80ef0052087410686350c6618e4334866d0cba175c2f285f70c7a17cc00380650142094404582f706520f3c5df8bc1180e2f22314cad115aa29045698053046a01cc10e8628999331d41084cc793f6032c2f44cc58942330e20f84729983150c2e74c7598ea1862325c07500a608d413d8aa513862a8451f80cb054606dc01482110c6a19a42f28060858308d4029817d058230e431586690c9532fe5a58cbd84f62aa265dc66b0c2532e6334866d0c4a18f465bc1d309fe094265ac0e9023132ce01183229963047c07f4c0180fe3002231c4630b0532be06983a7014117ee2fd80a09913014c6444cad81ca0ee405f4cab81ca32a61dd80be994f06cc0ee4ca584aa02fa651c3f90ae9328613d8c38993f000c0304c9d845e30e232bc66d0cad326e03f8237017d0e160408384993309ec2f44c97842200140a74c9598be18d2649c04f02353246158819c87c312a41f0465b98be196a127c21b049d323e15285828c5f17d4050411d8c5e1974307811c98af013c62b42c185460b02621cc430c6932362f0866b0c0e046a645c04f00d1315e01680609883032411585e884a70b5c12945e9809e17a432e862f03ba00140018c408bd3013c2f4860f18ad3226077817b00ee0a8c13d814f18fa321e32186169897001c0508c4b0ba9321632e8638990708ec2ac46558c9e1952326c64d0cba186a605c5f701410f8605083e1181617d2640c23b0ad93186630819c98ff013c061808700c6317c2f84c7d81de046263dc23905a131e615a82d898ef190c3104c758cca18da639c08718e318e432e85f298df190c31a45fd8bfa028231dc25f04e118c6318863b049d18a60db8629187131b628085b098d7097c1544c69877a02fa633c25f04dd3196335863098c719a43154c618c42317e33485e498bb014c62e41a1894606822ecc5d90c16047262ac63318aa094262ec02b00c117be33685ee8c5308343148c5b8cda18ca62cc173014202242fa866b0bd917e62fc80a098af0184000811898ab19b431e46438cd2182a2eec5dd0c85314e3358606988f01446234c518cca1862627c17b0231090e1218298989b19ac3134c4b8cda17da624c61d033d311e0778c45814217e4621c5d90c16046a306c60d0cca18b2620c11900c2181c33585e08c0319b43004c3b80fe30ea60ac081182930fe2ee862e987b131c28d4c3b847e085a61cc1b703b930de2ca85c0986b166c2e0415d80fa0572167c5950b610b3616780b905990c46188843c9867048c14c409181220e8a618c5950b8530be2d285b6985b06f40124c2b8b3a170a614c417022610fa613c10104e130961e5856c984701bc1b44c21847e084a205c37b0735100620080ab0815307e0068021064130760dc821288a70bc42294c1b81020efc17883849467306c51983431441306e1a98a35068e287a31dc66b0c75191e335864686a70d4c1a08a24866f017419b4c198cca183260bc0b1016e00920dec1bb037a164260ac3c10709304e2d185b698230f2405f4c0f8b0a162c2274c0d81c20962605c66b0cb1114e04083bf06fd1136229858708993026603844c980b02041758c04980f0ee402e835b05d20cda1afc05707720d7c19b4c0587260edc1bf4c0386e21192600c241042d2ffe1b8851e87f70dc423443e987d20fec05f441d8b3216ca20dc41b083a00925fec5b317f715ec1374bf9849a15a25fbc26105620a9a5fac24d0445253e1ea83db129d) (ReplayFast.packedGroup 6 0x6840148a58992b06dc6268b8b83ba29f613b82ca8a73327c16180cb00d206dc1148539026e296410e8029171514e664f82c300d232540988a7d043a28ec29c8a3e94fb06dc114820d0c6a317c53e4c95836e08a452c8a77043a196464a820c993f05ac1618c9f16022efc5798043019604b454a8b13198e036c65c8b10998f04b454a809501de05ec65c8b1107322c1c0178660997303bc0bd83550cbe322a65ac14f18ea084264fc16b05862efc03481b70452327c5364caf837a0762656c2e9066d329e1cc8a8294fb032c32c8c8b19422a141aa83491506301c53e4ca1819619640d0802f14f52efe065822904362efa0d1c1b70452068c10d8a6f193f03ac32c802b193b17842f18c650c02084464bcc67020d068e06581b704522efc10681a314dd324e2e382d098c309142e44c5d976a13cc5d442c38586031c62e8a451362031c09d8a5898bb0b0c04c806902d6275c62e81b70452086c10686351602190c09c813314da318454a4c8d8a8228c2639c5a70b913186075811a858701a40db807700ca0abc63082c30ca3291410e8650858706dc11482c3136208741068635190a190c2f98c730252270c63fc17b18fb03bc08d4c73936231cc4dc42c3855e0b0c0fa8a59043a06dc03b86508cd709141e380be85870abc0db82db00ee19ac161821d149131ce018808698c3318463989d702722c02639c135026e2832630c06902d631844eb4c7187e215d262ac22918aa0832630ca6d01d6176c62ecaf303ea2c022edc1b70452086c2ed820c98b310c44b44c4f9832046a621c5c7048a0b4a2edc1b7045218d43128603190a014c03b80370c56176a325c0570c9531062fb860d0bc92d3e12280be8c97192c5da45db806e176c0e9810909960bf426e464b8ac215745d7808b176d01a63258af7019e01a44f68b4f14960874014808716b617c25a7cb4f16952d6e62f81a0969f2d6c538812d153a010406786070342322c0178b4f183a2d6461cc0db18430e6404a4c1d86ae2d725e5c0ef03422f062f08c530c5d2efe0da802d1717083464a81a096b7013c0678173045201dc075802b034217842f185e71976188c30085df02a204240cf840f156b11e423240698c9601a2559c033036a29e60438c71041901a657b8b4b02e604cc54e80ef00d208a410d81b50bb20832336c643023519ae03b821b036a0b0a334c2770512179454e465185b60b0a177c2ef05da1642325cb4b0ca227b4065864b0262199454e46678b4e122c2e44665805603ac0bd86618342197e2f0865d98a6046a328c13b1695193e31286348c93038c201462d8c5a306408c429b81d6182a149c2930b120a6a194c0d3065119160bf8c46858708a4161463d818a3162305c2310c1518e60398c7e8c6705d465a463180ba32b2317c17519250dd60ba8c4086a70d541a94067809e019a031c04f00c5053e03a814e83bb014c0ee408f80e6023a106c0770419054603a8150810f01cc043433180f20dd202ac0550661054e03a81528237014408d411980a20462044c07301110236039808c8c4f0f5c1c6421180ee08422ebc6690bad189633486248c0719a430146238cd618ba2e9c66b0ba5187e32786608c3b193c32f461b8c9e1942309c65d0ccd177e332862284cf19b413345d58cda1752133c64504cd001e2ef80068bb7176c00345d78bae001a2eac5d5000d174e2e9800680c3032402780608bef014c64e45e581de014462740a182e602821c1c07f18410e0603f8c1c86ff02041bf409580f60252160c081070109f6040838283c7016c0f1421380fe084a10ac07f0429085e03f8216843301fc10c408b848a31a2032c06501162d345c5827d16062b745ba82c11422094c53c812d17450b0e318820c84a7033c0b981b700ea08ac02980eb005631742f0866b0ba6184c313800704a60282160c133174509f60988ba284a7054461c84cb082a0a94116c59f0b0501866308060834718d433485e50cb1022e032808b15aa2d1c5b3807502fa0a8c11a81b7042218e432e861b171202840968a74814301d4075814e8117022c03280a115a62d0c4fd817d033a2be416b8ab514e604b45b7419d82622dba050c08b00ca18740ce80a1139e2b345ad8a6b025a2b5a050c1b700a601dc116817d05462acc10886330cda17dc30f863d0c922efc0968bb11602283406482d70346094c16080a10586129c13e85350b7d2efe151817d00a601dc11689b914da032c16b81a304a6028416082c304fa14d423e85be833b08b44f68ad115ee032c0be82a305ae06725adc2d702ee2ad60658c6118b92ace11681b701d6182a0cec1550339187603b822d0116019430e81b7026204a455986690c6a08441518ad6956717945068a770cb3032c62e461d80ca04c45a5408b80ca022c0998b8881170194045861d02662dba315c635197218ca314c1f51491187630e813315ad18760db822d0c1603ac0998619825629da30ac4791765182e03b817d054633240a7408b96862b440978af705ae033c151822d01162d2a127c4a916b5055603b86230c3e199433686370c2a325a045c07703ea2c740da821b0c620842032c06501162d345c58b75155e2e8c56e80ef02f601d40aa821b03ea2cba0aac1b70456014c0aa411d965e07d45d1408b81162b545a38b67154a01d40be82a301de014c11a81b704f6)) (q (ReplayFast.packedGroup 6 0x10e0778075019e26c410e804304190ec610d8ab3006e28ea1aec1b7019e08ac18489b10c5206dc115821b041a18ac5334309819e087453c405f808208ac01c805f15a6290456681b7043a031c106863518be04ec06bc9cf00d300a40d0405f80720b0c5288af9027627ec063805f02622a8202fc029034217846298c7e80832b440348b428073019401c8041168e2b545b38a0501ae2bf402f8b95019205cc11781b7055e0c240d085e1189a31942fb821104c2167c140832981de1982184c0db004e00bc6108b8c80bf03240b9807b06122a940c8812d14ea00ac064817300ea08bc0d085e100be02a464a430981de19742f08c8b06ae2e6a06bcb67026e29d40158b9b01ae061c117807b0612019c2f08c95016a0ca2184c359172d09e61dc840280bf033411780530342178464a8623016a14e2020c03900ca01045a18ad313f6017c539812d154205ec0778b85025a2a84065865f19160d645c041078cbe315a02fcad3055e03ac015805f15f219642f085e319761804050c0a1020e068e12f82a680bf2b4c075813107be2a82021c6350ca2190c13b85e48083017c06d85db036e08a401c8065055e0d740678043139e0c245358041025a2a441ba8279012a0e6456f802f0342178463282a90421010e02f835d0bb601941d8816d0346010c06d81b704520abc04a8399194217846298c4d18ca0774108859f054a1764140405f80be176c01c806507c6273c573861b15d90f8e02f80d707c603042ed822900ca0ec426d812d0c06030405380a90c0e1852301c603158118161ac8bc11915136e30280c1014e02a411484db150a0d5430a4605814e02a411486050cb1192e17483208c37030405380a904520d5c30acc8b0c0b32542f043e385862b3202fc5db00720194157835d019e017c4e78ae7061229ac0968a9115d205d41aa84ab1916034e2f385df033d017e1ae85db0762017c02080430345017e069812d012a0e1c067805f15822b1c56186070ac212ac645865b07c5017e067860500be181e1ab835517d91816067860397d22f9c303835919151766077862e81a7068c26a8053036e033c0b984db01a615d430182531509136e1298a8286bb176c0db822900720b0c4e78acd177e04dc0988a6b152200ac32c80e919390c260db82290cb217846268c6503ba0844099c2610551034e1148077041a315431a8c5b18be302c1e78c8a80bf181c645403981a6017c5cd8ad5027229d40758b97007a035404a838707322e341a68039086207d40848b290c0a136c30d830880bf034c06a805700f6019402f8b4315a604ec57c8173019e04e40998a7317022a840758b8506ba2e0c0ca83bb017e09142788b8686bb129c0cf8c770235017e11485db036e017c09d8acd027204cc535835d152203a410681750bb1176e0348ad081a7035402b807b00ca034c5a38ad516ce2e54029822f00ea14e409d8afd172e05cc06885da8a730e9c29c8195173114e61d283a9017e09145ce432989e213cc5ce866b171d034e06a805700f601941948b4315a62dfc029822b00ea034c29c813b15f22e040b985db8956157e3118c488a730e9c29c8195170514e61d283a9017e09145c3432980be2b4457381b706510d7610d81f5159d0ca606981f515da2b3c2b0853880bf017c1d84141807a0b0c067817300d206dc029822900ee0194194835d043602541cc8b2d09aa05042fc8c5d14ee2e9c1af80eb0072157a0a0c03d012a0e6403d83a51762015c0cb8141032202fc122856f088a29dc5d3864b18b10d760678173036e014c1148077041a315431a863718b6318c62885df181629dc0ee853501d609dc5db819f02a20b342e38614865306dc01e817300a608a403b85db012a0e1c1cd8baf06522ecc62e83c506ba32b2301c197095613044c6824d11f1176e0678173045201dc1068c5b1816033c114820d18aa18dc2ef8baf07a2067a1d8c06500d20b0c0b683b08abf0b842eb4539843631521d8c3b101aa332a1d8c07b019e05cc0db8053045201dc29c89b9193e03ac65a85db13c6010c2af8a29012a0e6450b803909aa0ec430185f88763327c11481b7137203ac0b98cb5059a285c01c807700a6033c328820d0bb60e944748a2d076a0ec45188a1d048a017405f819113862cc40cf86210c07180c64b4b3188f228ae08d8c8702a123a650b89b90b8e28ac222843111d209342b789688ca305cc31a863718b6190c62885df181605440cf8479145a0b342e38a310766046c50e84491385157e067822900ee19441068095070e0ca451682cd0b7a171c51883a90abe17f430985408ca3316c60583a70752194229cc07b02e606dc114803d02662d3c106821b012a07d45378a99166a03ac6208277059a14e45998399166200e42188109167719742ff4539812a0e1c10d80cf00a608a403b83290a722cdc2e38b3a969f033c0b98053045201dc31a863718b6190c62885df18160e945a780eb033e054423c85db18fa06540fa8b3698fb015c05f824502362b242788ac6969f31f45344a87874a2a0c1d383a9150e2a2c0ca8b4e9997029c0548c9f059533261d38a310b8e28b264fc277051231044e14c6198c20b2a26ac52b099a13540ec4651945a28c42e382cc8a73014c114807707523112161c069036e01dc03282af0586032c64f85390ca1331e09b8a589973) (q (ReplayFast.packedGroup 6 0x5a60b48a6a857b08bc0db8c4d18ca17dc15e821085f32b7417c8acd15ae08bc0db83090bc2179c6268c650bbe17dc64882108613315c0f88ace85f32b5c56e822f193204c454842e78b4e122c2e64289853629a206bccbb0511017e117807700a618d462d8c5f1816068464583a5005e00a419c832d14ba32b452f4003806600d4000805f00062e8c001811701ae08bc0db8c570bc2313463285f70422167c1528280827308bc0db807700a603ac01581a10bc2179c65d85d30bbe05440cf841502710a2607585d302a2022408484cb065e105417c82e680bf017c0018aae80bf08bc02f85e904f62e8c077810701af07c45974001806a00cc00080d7013d04761da83a715de15ac57340d781ae029c06e80e101ca275c514828902e608e4117807700a60b2c16882770bca30642fd83a91991035e06b811d0513270c0a98a0c823b283411c822f00ee096464f82cb032a28b432283b5074e28c42b58a2881af047406b4253899a139206bc08701ae094a0a9c19104720a2416540d7810e054c06b42c38a8614a20a9c057032208e403d80bf02a605cc0bf8b15008301041e28b1909ee2c220a9c057032208e403d815284a7035c0fb807b025e015c11c822f00ee014c1618a9502a6065456282530bf217f42fd8c630c26177c2fb819f04ee12a41668259175e16f42ad856b0a822b22129c195158a08e41da83a704a62b22161c1f700f604bc02b8239045e01dc0a98195176619141da83a7176e094e5d781558ad609620a9c0bf074a054a097c17302f62a52043c12f010d054e11781b700ee014c2fc8c631715021e161804f830e001611c82cb04ee3102000c035045e06dc03b80530066021c06e80d901c203944e78a1113ae26c40278a290546055465a8211000a067c0008c5b0bda302c1e68088810f00cc043809f813e273a078c0530c66183c61f85f6813f07dc56b4087806a08bc0db807700a600cc043809f009e047450889d70546182c0aa821101e2067c31b8c5b18a2302c55a8152823b08bc05081f303ee2cb204fc1b704a608bc050811d045e06dc15182110c6a318c09781f7197e17da043c035045e06dc03b80530066021c027809f142226c44eb82a3191201ec0aa82111386067c31b8c5b00b231446058153074a11e45168193089202fc50e823b076628c204fc0350066027c0db860b191203ac16181f70c310b0e0fb8aa8810f00d40db808704a728443058c8901d6270c09489b8810f00d41298a5b1912021a129c035006607dc0b4824f974606dc102c60b01d629da06bc1f714b1027e0fb8ba2810f04bc51f405f82fa05ec557404f82fa05cc581403580662b445a1803513da013c52580290186017c11c809f15ee05cc06b808701ca2d6460e80630c7217842f382051976177c0a78153033e03c4127408784662d7c0b980c3005206842f085e30bce32ec2f785df010e067c1028259029e054c2b580f116b2093e254846482830e1c044409f80662b445a1803513da013c52580c30052050406b809f034217842f18cbb0bde021c102814f01de04a454e40d780662d0c01a804f01ae292a0a0cad113da030c0148a7101d6035c04f81410341035e06b89ec83a7131427041418bc2178c65d85ef029e081404340d78186028458e81f11695017e01a89ed009e292c0618b4315a2000c5a6404f8066036403d803513da2b445a180d715ee03240018b4d0472013c015816d14e1013e0648173009e01d40d085e10bce317c62985df033e017c2ec8a9c82770654165405f80b2064405f83a50bf208cc5af805f0082093c5ac4139809e2ad43114003800a17840d080010006182a002c2a3046232ec63280d5000a084206bcb4b00f600d44f68b4315a200cc0b48a7101d600ac06b85e10342019c0668b590272182c5a68239030e18c45a8834b16b904e60da81f11639035e56880eb1686314c65d80d5169a08e40c3866905950356151817d029d00d601a8b4a811b08e40ca8caa811706d4106864f03a5019620b831080c3151405f403583ee00ce01980351711017e0c88059011500d6019803516dd010e0148060808309146084039899a14aa01ac03315ae01040db822b007208741068c850be618dc2ef80c700ee014c01982c302e60c240cf85fd00be023401a84a3074a0e1c1e68ba7141a2ebc06f8361080500e60198ad7006629641618041006600e4506816d04a629da01cc16d01aa0504019c03900662d1c56a8b6714aa019457e8173018a035c5028029008629d409683291549035e52a8b47045e2bf406280a103ea2ca2050c21f156501965b38ad514aa04ec5028043026e29d202fc029018629e2021c0eb0052030c0db822f034217842f18c650c020834108821f192d00ce01c8065008208ac02f80cf00862b4c52081b7043a083431a8c5f01ae033c56981b70456290410e820d03ea2b3c019862b15d9010e021813914a200a40b980cf055e01840d085e10bc632ec30080a114e604b455080ef06ea2fdc0a740a181d6028209cc22b036e04e401483088273094c51d812d14ca033c51f80ef0c0a299a021c0cf008629444fd81f5027200cc5924139845607d45c28b250366088404385f10be618942ee8cb68087033c021835d027226c44e18031025a26e2021c1b7019e08ac029835d008604e609c822b076218a401881f514dd) (ReplayFast.packedGroup 6 0x1b9435f807b00fa05bc09881ad0dd216ec37c854188b2107229cc08100f60e7a28bc48b0975136e0228094899714ec61a44a984160a9a0e0c1c103861642029c0530366174a1d6c079075a188a252c0c7019e269223cc47917d612a45894479894a12ac58a4441830e02fa20ac0e1031202fa1f1c23707010e965868bc51722061c1d243df8a0a14242808938879b0ccc01243b380b20eca1dcc24d05b10ed62cd85c28767017422643b1878e17221d4cabd157e13c454d43a584720b2a1cbc40f180505060618029096e0504201420d8a2e1502028c051188906d611481b50436083218fc3bf063d0d860c6835f847e0b2a1aec5770b7d0cfe26284de865f0c4c272432584820e0218fc2f1066d003e18f800f0649036e06d8094865b01141cb832b85d60c82194c25d04dd0c4620c843e86130dec01742ab856a0aaa17cc52d0b7d0b8618c8442857b048c14dc5ab08a90a462d58296851b105c2204289862a111213dc3f90981093e23b85be8423097415d8280840b162c27384e500960bb419041dd882e10fa0d7c4771861069e2d58123052d0676266852482e30dec236416d899e13920b4c5ab0246113a0aac31509c9054e2688024827301bc1b541358b2a16ca097c4350af216ca095c4d1099e009208ec41908d9041e20f846e81e3152c05f40d9835e069c05f40d7849a0892066c5a70b99030615782da813f1334273409d892a173204dc5430ad9026612f82ac812f0eec1ff80be810f0a8c16240698312038c65440678926013e20f846c807b169c2e540358b2206f401284cf03b100ce0c0827b023100be20f848108d900162d485c88007122c25c4001806600d4000809b000a000c4fd80c9019a030c57c8b7f14a22b4c0178b2503e22dba017c07b005e08e40c3863116ee13cc5c2402f83662dd4017819d154100be13d85f50c1a0772001c033000600160008099013600d4019800501920334061802f159a2b9c520816900f600ac01e8239030e18c464a8ae10bc2019c1a58aec807b2b7401e8a9102622b5a01ec27b01d218b42fb402f8002001406180c9013600d4019802f148a331c51d803d14b6061c11c802b192a17840338a6706b2299201ec1b70546084431a86430bea0a240988204805f05b40008005006a00cc01780cd0192026401e8a6d16222c0401580eb162e054c54a865d0bc217fc033810906720d441a58429160e2c2402283990c9500f6066803d14ee2ebc11c818700f618c404d8c950bc200ac033833901d617fc027810915522ea421482cb067e0a441468ba7008a0e64021c2ef064100f60c38239053e0b2a017c001000a03340648035036e025c04d805302d62c0c5368b11054603ac01582110c6a317c2eb82e100ce0ce41958b09004f0ee419b40058066027c00080350066009c002802f007a26c406289d7141a04b402789c2807b07dc09a803c8083105c21e402f82da001601780411362031400289d6808307dc043803d94b20314580402f805e26e45068099000a275c0688a2901d608e40a989c301e209dc16685bd0cda027404d80c10cc609642ad856b191900165068187026200144e1402f818205ac0fb807b047201040178b0101a22ebc01e8239012a0f9c12c4041812e027404d80c1160203445d781f3165a2aa411c80ef188229dc13b80370082198c16682590b7a156c2b58541176d01060db80530bae0b841af8c5c804f010401a8001013600cc0218a0d025a009a021c1f7174606dc04d82a3042218d463185f7025632f2020c035049e00d40db803303ee284414d89b8804f06dc50889c3054617d46378210800300cc00080270082010c5b7405f8a921722021cad3008629cc0968aa101de05ec0f881071649010e569866502a62a82020c00116de000401a802700662b4c5ba804114a200a40d085e30c0217bc0be805300ea08d42f0862319322a840f88b250366035c0968a7280832dd456980d900f608d40be8c991542016403a805303e22c945c28c570bc2188c1d284f1170e08ec05f819317060e9c0aa8b7e804f000401989fb000707dc5b74001806a00cc0008003004e01045208029045e06dc0d085e118ca0c42020c02715ae036411c822f03e22b3c62b80410bc205c464a4041847208bc03b805318ae178412c8623192a04740ca8aea804f0104021802702e208e411781388083009c0b580d900f605fc0b98171047204bc58a8059008200ba021c02702e208e41178c950bc2315c0348c8a804f009c15e805f055e091c52c8b0105b2010a15ec02700be08e41178187027332542f08cb880bf08e40a9813903e206dc117805f041a0c2403b805305f217842f38623192a177c0ca8af315320af459b4309805a087c51f8bcb14890be662b81a10052292209cc153047208bc0c38c95059607c42f0827718ae310454c402782d6009c580816d027229da017c059032202fa013c0270bc231342fb8277045e014c03b862318a6036403d823902a6096416580b302da00bc075813902362a5215ec19f01de2cc2017ca89150e13c42b58a8a804f06846458027005e00ac06c809502da2a2453d8357194d01a60f88b3906b22cd2001c001006a00cc0018add06120be403482bd0bc101a60348a4085f30004001803305f200d2188c20d043e2b3c0f88ad686132b7417c8177159a0af42f081a10056)))) (q (q (ReplayFast.packedGroup 6 0x1644e080e9002627340bd8b3b0949004e059801302b9187602e8059062211342408c130c231d2c22e8754894b00c4084403380ae017402c89c102ea03a402d89eb016a02cc026819f0c42190c319803304ee0b2c507440589ca162c221434f843e280c0f889e0869b1874308434184162fda19dc05d00b2162c2c28454805b00b4169c4770765059602e80570682059203cc079179e0d645e84079869e294a016ca4d136a1d8c03c833b068a0d2c1a482d317e20d241a5805d069a28fc02c81f1167a2c6c565802d06eb0324069c17501a60682169c07906760d241a289b50ec60b4c5dc813709810b4e4da876300f20cec1a4834d09760d2c02d805916362d845658b9f019205d41ba822b193209dc5e682d30b8e13dc5f9434d896e04dc5dd434186920d2c1a28bf0867701e402e83550ec601e419d80b300ba016c02c84b706822ae45aa8b0d019205d45f08405172208ac1ba8c9904ee2f14621834c880b017402d8b55016a029412c856b069b13c45f1434180f2017451f807906b21d8c19d84b700ba2c3c14f834d06822f1a1a6c05900ba2af40ba80c900b608d45ab4341816a02cc165433b80ba2f7c1ac8be480f3017402b80791466289402e805702cb28cc51b805d00ae28cc1a08a3480f31d8c1d9805900ae12dc0a28763136a0ecc5268339016e029402e805b00ae01e420284a506760d1c4f5834d135e05942b584f1144d059602b805d096e27542b789d902ca27324ecc0c500ae017402c89c102ea016c4f580b50166067c31086430bea324c50749bb80b6292219dc4a506760ce400b800902260c8219dc05d00ae289419d8a1a894b015c51b805b00ae27bc02e84f314410d3600480da80f3017402b8079069a0cf4510434d80f2017402b84a5142a0d3451244a580ae0cec1a38a1a80f31d8c4da83b3096e0e4c1cc89f103e226ec05a801502ca084c02b84a5016a02cc02d8059053e0b2c4ec8079138a27bc4e889fd1912284a4f8c76307e602d405289d304b226ea4ecc05d00b6016402b89c113d627344fc8c89141d26ee02e80571375274e02d8057141901e602d805900ae0d1c4e389f113b228bc4e9822b02ea01e41d58c46937728245018347140d1d8e3b18a4d18261dac28489ba867b286419e8a368ec72934609876b0e96116c52a876300b6015c4f784f3146d29565268c130ed61d2c22d8763136f0d2c2da4763949a304c3b5805d00ae1d8c4db874b08b628845e78a5386a22f824dbc0410ec72934609876b0ec61d2c22d8c130ed601742848be08ec72934609876b136e0c643b1850f137528e62bd827093772934609876b14720b3c3b749b7867202dc052805d00ae100c4dd89b706aa287a4ddc339016e0294201805d00ae0d5451049b780ba015c1a94355936e0d541ab8be0936f2f6c1ac8bdc936b26d402b805d136e2a041ac8a7e936b26d41a58349151926d602b805b136a13cc4dd4a4d868612b42518c13016e02cc02e805908ba115c3aa844d147212841888c13149a117422b81130ea929361a184ac9497162c2c284509493015c0fd463d80ea18f211ac2351931291e31586d2947f28fc1ac8349175928fe5d5834b17790d0e02e8057068628fc505835717590b8620b82e0948b16542df4a4186f6149251fca3f06ae0d541a1805d17c128fe1a18c1300ba015c51f845d08ae12ac3aa89d5026e077251fc34300ae0174510434386860d1402b8341146d28ee207843285a702d405982d29473169c5154a31898a1372516c05d00ae28e427b8a20942f02dc059805d00b2285c2504a2b80ba016420b84509453166c29985be942f107c2284a11857630aa506c24703f528162d085b893c7305c19b43c7878e0cda4ebc2eb06fd273e2d485ca93871084179859093730ddc03349b182f603bc51549a589720ecc1f445238786148c17982c08c8b077428b81290c8923e606c84bc91d316842db475b8b2e16ba3a4c4170e7b16ac2c8471d898e1372385c5ab089d1c1e26f85770b611b362ca85ae8d9315f421784e0864b133401c83250a490cae27384e500960caa361c52f0992146a348c30b062e0092336c2bb05b519ae2cc86698a0a16c2332c31506cd083e040807f041d198e2cf84c90b05198615785ca8cbf0884526465d855e12a232dc4c50b0519462c584548c9f020403e84708c970bfc2194645882e122c2d3844e8c7301bc0a24637860a137231ac1d118cd18c629685c08c5b11642d9462b84ba09c2314c21f0436294a312ca47043a2c9a311c08100f60fcc1cf461b898e137a30cc08100fa1214238461588b204ba306c3710a35182e040807d083211ca303c3cb0ac5181610582ac8c0713242fec20b0a3917ee040807d083e125423a45f9810201fc16145d38b320a0226ac409073d119e23d84668263020403e8cc2825b174c08b812d026213542fbc0ad015e0b2a2f9c73f08b21cf22f3c74908b21d6a26ac4d51852179c2f9870708b21c2c0d682e709761c7423b82bf186117ce2cc826105620a022f3cc290d861b2422c86cd035a0b9c25d86d908ee177615a8c3089ab01fc03e8ad916e20a8c5d24131815a04b42e980af05961352096c07b00fa04c4096816e89ab020403d800b00fe16ec36a87190d1a0ac45b58a570416087c3be84d51655176e15882da8ba7174c34886bf0bb3097461345d39852) (ReplayFast.packedGroup 6 0x1012509c597141314242d849fd84e627f42704a0789a207542734a038b2616ca4fec2f50202110a4f8c62b13b3040421f49d58832012c023844293a30aec16c49c78a06186a4e2c5970b65270629d859b0b7d26de22b8a3a936b116443e4343844e0e3c1a1851a8183065c06049b38b2a31b20a9c4eb09ce0c6c0a94931990215d22bec57d0d2d1f462b68c830ae91f2e22d85090d991a5e34b856c8ec704bc22c862b10f91d6e0cb82de8e97095c652473587e215b2310c62105b11c962cf8c6c83a707440e946ff885a09c22fac38d0bea146a34bc52d0a350d0e29683428d07165c316465983a20ca2319c4c90a76146a317c3f90ad90d0e12383428c530404097462584ba178a310c2470add1876280875a8c23071c2754601826a20c22fac52d184917c620e87d08bdf0f2c25c45e9855e0b622f1c1c704dd17861ba82c0869f0edc1a743bf8b5217320d9c1b3086d0e8e22c8134872b0e5441842f185e20efc1604385870a0edc1d1415f82be12ea2eac0130e69174e00986fe831b063416845a188b61ff22a9c4590b6915462108024896f0fcc25c44b382461132252c59d05761702218c5990b610eb60d280be85e70bcc1c2437585e60dd21d4c1c30372139a1d2c45908b624c21cac2bb0f950dd617584e486b328e42d84355898a13fc26e422d898a09741164353884616421a8c12108a90a6e211812705350d3e1e185728693116421c4345856a232a1a1c3cb0ae50cf62998c34830b061405f42f786360e8a171c0130d2d08f622b8459127508d622b8459128108be0098724842b01bc09f41bf837e08f410a422b8b4217320dbc53b106906ce2c082708343115c22c87fa8307140401941758c5218920b3c41f02d1021e118808680a3063c028416589fe0cfa0a7c6eb028301d403b809881d3132429040cb890212e2064c58f0531031e2d3841f092a112a047c495020d01e61ef893a80e711642d7400585a200141654051878211ac250404d8aa202f42a940338b2e16c2016c25d0b05004e02c8013005a00cc1a4834b159500ce02c8057138a0d1c4e3403182ea0132016c01302ca00b4080805900ae04fc06482d3002600cc0288031069200b41a2810100b2015c09f819709650146609876a8067004c0188349136d00c60098165005a00c4080803301920774609861108ae116c3b54031805a040402c8057006204fa026c0cf00a100c60098165067202dc052802d0026032420183870812016c02b89ef01d201344d9803100e618242f78089018e281c2b58a2c80e7015c08d817b02c62742026c057067a002461c402b81d2046a009c01300ba28fc015801300ba023c0268b9106b22e4a026c079005600b40098073029e032c0808339016e029402e805b009a0d540c181a103660d645ab8bd7045619642f085e30bde05040b38be48367032c05b80a500ba016c0268b5517aa08ac32c85e10bc617bc0a0816717bd068600b80090726301418883208307298c1ac8a6082cf060c1d6414f80ba016455c8359157904660c1811880f3004c02e807881a7093416f40c9896e0eca047c05d00e6091c0cb80b50166016c02c801502c60a7c10982cb011e0d645ab8abd16f62b946448bc6811f017402d8059157229841d28b550186053a039c05d00e60d541cc807880e7029400480948057004c016805d011e2bfc0648afb005601740528009012a034c587402b80ba016454980e900b62bd40158339009a005c0048a4300e6030c0b385f101120e1c0f88af118ae06cc2f185d50c020bdc0848b0508520c820b3c05d1486030c0db414f830208d2064c02d011e032400940d386ae0d4458583991609032602e8059152603a402d8af50cb2178c30085ef019600ac19c81090852032458580d3160a0d4458740d380ba005c0048321070e0e640448a42819301741ab8b0e811f023c260808f045e059c009802d019200ac05a80b300ba016c02c804d0342178462980d316a62adc57186330bea0d3a069c013005a032401581a10bc232ec02e805906860a7c15087090d421b2c3b5825d01a62a3c2e9817301d60ac40a740d3819200ac069422f805a040402c80570279059e016816705c6004c01583750686016c02e8b5302ea032405a80b3002a084c5bc822f193217a41a7ca7d17850b8e02e8059154e2adc51e8343016a017402c801504261a0c54f821d043e2a8c0f88a96811f02d4059805d00b60164047817502ee05e45568abb05a2171c1d441b780562d6a047c1b7067202dc05282e308060e1c009802d019200ac02e8059034217842f18c530bde023c1a78a3c836f02dc052833905c6100c009802d019200ac02e80b500b200541cc8395034217842f18c53042606dc558834f81d218ba0dbc02b00ba016c02c804d06a22d5c55e8bd716f603a40db42e3802600b4064802b05c62d6c31042e38946004c064819e8027015c02e802d0026282a0dbc2e300ee06dc2ea408f818a0222009c05d00ae004c510403380ae0164080813e80270ce40098429002e002402e805708622854190838708ae01644e080e9016a00541a989af006200cc0b189cd02f6046c109860913f217bc044808f018e0d3a019c05700ba26bc4ea80c500650d4e19c801700120c8402e805707320d4c50f40138202187402b805d00b2004c4d7810102d604fa009c05700ba)) (q (ReplayFast.packedGroup 6 0x5bc07b8a4a808b005c27581f103ca095427285850b1a0a5400b8a4d09d607c40f9825509ca133c0e38acb143200fc0d680450216305c2ac856d028a12ec02c812d032632aa01fca49007d01160d68146807f039c57c818b0c96165c52740179596019c01f856f0aea0fb400b855901aa078414f8aa080872b0c551401780ce00fc2ba80450ade14b460f8205035a005c25d84770086040402483210046133c13684e70b22071c2c985bf04ea20442d08836808706b425d8c1f02de063c240815c802f019c01f81ad0ade14b460f82f5040a005c08080490642008c267826d09ce16440e38593008612ec23b8a4508722aba00bc067007e15d402281ad07fe0fb400b8c1f159605bc04b80b902ba12041a74097835a05bc03e80bf031e12ea021c5b315c220da00bc009002e0c8201fc25500ce00fc0eb81f303e20c8400e8017035a13040a284bb0326025a01fc25709b6019c60f84e70b1a1614021803f0092058a0c5c95717fa17c20b1c1ad02c6062a033cacb1572019c565825504ae081422581d715662ada54cc19505a1112e12a84e70b1a1614021803f00920a7c0918291153604f2033c0670896138c1958a991571112e27384cd1571019e60f820504ae095422581c703ae138c0ea8a4906420cac136801d05de164c073864b08da11cc033818f017d192e32585b3149d112e565825704aa08142738585099e2bec1e38ab308952bee2c2856d156609e42254a4983420ca4472464b8b66192a073c2e300260ca4362406b80d6039a472ca4911c92be60988ad300492ace559856d079215621a8c35112192bde09080fe884316ac2104813900e28ec409422f845e004c22c872895eb082c111416389022bcc0b184ba95e71204083463386e218ca578c21b05b12b9624084ba9553086c0d14a999582027a527ca9915522b7c57182b515c9197e5b1865f163d05d60ba8b65149e088459049938102264a1a7c20508da0d3c2f0433b8b16161426882bd08aa04b419d42a9856a0aa2577cab50e792a4e0ad8a928e7b107c39e4aeb846e08ec2934acb9596027a4abc95715d5299e0538a6695732ae455d856e955322ec5548a3b11812bb602584e495d725c451d898295d306e410c418b82de04fc0c5815c959713341958ac093270bac01248b7932622a422d88b693271164565464b92e2192c4c94aa7899a149c295854506ea0dfa4abcaa712ad192e4a389570c96260a572c47b07692b16562878e95c7208463388c495c309bc633825d10852b7e40b8c6711812926524845d15a1193602c802481b70fcc06d40d5848a1562043c0eb01aa193404343c5878a0cda561cac30f7d08462ce821086a3234c1588896867716142c5835106752b7615a82da958313340ce852b03722b0219dcc170676009256bc027078e15c256ac121027d2b4e213815b15a629742394ad388da11bc160815b182d05660ac846e95a3215c42d845910c52ae62ba8ab90add2abe45d8c67101d2a7654e8aae959f0ad441c4acd84be12a2565c45d11492b2647682b5117503ee14c80fb0b212b1e05480a705a12b163ed820b105d2b0e4d0820b11a50d4e2d58352958314ac2a382128f3f1e8422c879e956b09a455a4a9580b602d454a4045808a30e255fc7a50f6a115c3d64abd824204f255dc0a901561562246c48d09792ae61de8402956f0c8417482bc956b09ac0124ab38776100a558c57908652abe45082bf10a50a5614a829903220b42428c53b10a106960ab810b034a05ba3acc7590f0211643b74aad8b56108c1358590887f106c012810f087d2a6654c88fa955322ec45a82ff11612a9e4a382ff12e12a962d58c329547234c04c88369543048c14948e591ca21c246bc45910751fbe3f788dd11da115c47d47ef8fde116c22c88d6953f06b425f489b91360afc4244a9d85760ad442143ad856a0a9a079c0f301ea16420d5c1ab07592a6e0c382d09533238c47a88ed0c96237254bc0f908a10cf615a833c952b016405982d105252a4e213846e9523116c4084a8f8012005c02b805d06460d9a31cc123053e18e2546c3cb14c92a2e080827495130fe41b44a81860a2a02543c1ad0a2d2a163de81d110652a0e15d833c95030c0c48c43f5860a0c0c48843e587ea0f9405f4a7f8992147253ec41d026a223253dc501067d295e2d58a56941b09fc16c81db141929e612b83fd0ae129de1dc896c94eb07440b24a7388ee170a1aec35d0a3929c615783b894df131c28e4a6d893a0cd42264a6b83a209ba534c44f08a20f142504a678176100a210c4210b212996126856694c71a442724a618a5e297e126856494bb0f041604a5b879611dc2564a598a920fac2b646ff8dfe198a52bc29f1865192e20784570c95295620783fa94a70dc41c64467881e119a526c1d709d50bde20786628127024c17b48e59106115c43148d584ba166413f47f3825230223f7c8d511c906860d087fb1042115c40741a18fe6068422e87ee8fe71fcc22d880691ab117446a4a4990d6116c42d44d580f6020405180b109a9290e264852f0a390cee05984a1067528fe3f98511103d28f61ed8bf894730abc2e64385870a0e8251bc2eb058128d626889e2946714cc2828562945f15fc1374a2d8a62146c2bb85c0944b11ec2e14a218a1e16ba50fc3b70bc1286e18c84e49433134427244058226) (q (ReplayFast.packedGroup 6 0x5d416a87190daa02bc00d81e305461be2191c62509cd0a8e15182b109e627a216ac8e902ea02bc07787390162156400d81e305aa120a151c07f00fa27e419189cc82f7078c0fd4175982602bc00d81e30daa1c640ba82b10df103be0bd80ee82eb01ec03f80c303ea05d20bdcc1302f505d60ba868c851f13fc3bf420f83d2197a0bdc7770a0601bc39b4119810201fc5bb84f3168503be3298339041e01fc27984ef185e1ddc37c84ff0efe17e43be86db05461afc4f285bd04ee020403f89fb13ee28041d5828f0b8e26fc4ff80ef02f6118423f834d02311b6e03f807d13961afe105868c85470a8c53746538672083c2778c2f0f061be438c8347856a30d219cc20f06720b5627980af0036078c056807f00fa27944e482d513d20a8c36d86bf05761bf219cc4f3015e006c0f18339025a26f219cc0af0036078c03e89c902f603bc04089ed068e0ce43298054868f1da41a389ee8ed323a439b4759810201fc2954653989e194a2d2c07f13e91016344877b04161bca1b2c9ab13ba08844f943238546283a107c3230542083a191c07b135e020450e87770a0613fc39b877f151210142fc877d064628541b2838b07e21d1a191c08100f60c8c23ac3f1073d0c8e00e800b0e8e0c8c1b8860b0ec1101605880ad010201f4662807d139a02042024471883e11d2202c471080a1d82107ca050b7202c4057801b041e16942ac81e30907289c27889ea86ef0ddc241846c8e7301fc04080388e53125463947078e0e203a384c5010a0a209a383c30510051c0619a84508dbb03c433346d9893a017a365c965047a2622330c45b0cc1064e14f81928d4324bc11e891c8cc311744ad464d92ca13fc4b6464b84ba167415d8329038e2832321c54b0add069614f81a48c83071c63345e98a02258a2efc25503c207fa0e2c1c50ad917561fe85748b7f0ac416c45a38a5a19822d0c1d10e0d025e04b8024838b0f240e245938b4e127c2e6458980de07ea2a4c41709ef16ac091845089b7116451d40c3974213cc5a440638186018a026c04d0aaa0f242e6448d86021372239c4b901c612ea233c46716ba2f5c27b8bee88cf119c5a884ef16bd119e27984f117b111563bb868d03a21ae2225c5df0c8110562668aeb195507060e08212880b288c2308a1c87db0f044eb43a583820e0a1d0c3b7146d0e663c6863b0f2d0bbe011802104da0bba015c64300550a0e09181448303012c65981d8823709fc141818102350d4e1be846c839f073c63342178096264a027c495009d01561d582e500a90546075817302a1070e10b8213038614921a7c4cd0a4d0cee2a1856e865b150c293432185660b6214cc5a300220c8414c84590676169c196433b98521c12196c01106420a6422c85ab076611dc1968a1118521b1a196cc290eb10a6614c85a70f020ecc23b85ab14221b4a190ca0305320b4c60985ab0b4e1b4c50887808533168c38b401198261dac0088769052f141401940fb8b4e017402c841f0531004614b86cb0b56017402d80590012004400a8a4b08a2163c14f80fa852f016c02b829703f618943504299892a115214bc709048e004c394805d00ae0ecc1b484770ad628443b785a70bd2172a07dc5ab01f60a64210864c852b13945038690845f124425e421981c631a2078c54901e1071611d8414834b01bc0c9c1230285063e1d2891f08ba257206cc47b1855009e00b802707e615b429680d90ba6175400987390dba165415a85c081b3005c01383f30aea095c498856d0c460364244816b878612f40b5839e81b3036424680be831701ec04083a082c701f4040847282af049c22883c5089d036e14b81e70539025e55a8352804f005c013804386321012013c0270baa004c11781350e71009e00b80db140e010c272858b0b1a133c013818f004a305c024c07d010202b4662864e804f010c27284cf0b1a162c5038097002e036c1c2807b004a042c57b84e501b6055c07b84cf0b0a162c024839b07ce009c0b14043802e036c503830d0086162c2c6818b031e264c012807d08e5063e085815b15ed062e0218017061a036c0c58019015a02c451a81628317010c2718017061a054c08585850b1a162c0908a6902ae03fa0b1c4a10675057608f82988093306c60a84548087281c04b821909ce010c03e808119860122073c12302d201ae2c782908093071c02481c700d602c405684a1015e0b44040807d01ce0a7c5d28b7117762ec456c82a308c21b9a073c135083a1b62035c1a118ce22da021c01701b6281c186802509ce025c021842702b611cc196839306ee24c403540438216071c02180e7073205ac2ba81f303e22af2073c10b0242039c21181a514d1010e211814901fa0d4c2c885931492010c09a8aaf15c6119c56f40e78b0e162407f40438b66010a04bc017099a286c04b40db8636293204bc017140e133427284e70636071c560832d07260de404b806b01ce0a7c54a406b8102264c0d280bf0356095c035409784aa151c2b84067899e0c3c27240498d72319c37c4045863a293201fc4d103aa077c13481c4806b142438040179852081456580171432293427584e50b1a16142678045007e01242b7857507da156406a80af016a078414e8127006901265658045157100fe56b85850b1a071c01f856f0aea0fb406d8559015e02d401a81ad0216) (ReplayFast.packedGroup 6 0x240c15888cc82ff05fc42782bf113d05fe15d82b5108104c654e835081d704c415a80eb0576235a098c89b08b2213415f889c825b23bc47e8459121904a655a8290823308cc10640eb856a0aec41f40498942012405f40e785762b3a056c873117a0ac4477407b95d600d62a3856e80530cac007400180f602b400083f9006a00a424584bf032e0b9c157856d0a5a328c123817502621ce416e87130e060216264860c800300a400080ad010a1a1407386830d01039e18a84eb038e19c4545828c810b000403d8029015a05d4098873901ce02143b3873f09920dc4290820b0dd102160ba808505ea271439c85f308b21d3c26483710be902160ba873909ca13ac26181c7010a271463384590dc902162cb80710d5219bc34c869d06e203a4207845914aa146c1a1820b0412081c60184350b061074075817f0a7a02141338c0a81cf00a410780ad80f600a439c8131000202c405181ef0cfa1cc4056872b09921a0c39381290e46100c1b88696815b04c403d80290e721cc4311872306e203a410586de806b0004014807b015a1ce405880af0ab215bc123803505b2142439d82b50dbd00d601a8000815b02bc05682d1023200a403d813108be0a7c39c80b101ce0fe43e840e7816202b425080e6823304c403d80290e72117c05880af015a04b408c8ca3094215642b8844d181e0d6c272411980de04c422f807b0052091c05680b1025a01042508c0f09ce071c0f881450286065c08082750231062e3ad813e808306b413d402980021404343800b003607643528711000200a403780410d9e166412e8a0d05621bb2020c29f0402091c16f8197028e0404020407b80f6062a0f3c4d90b0501ee09880af0146020403d807f0e7207cc0f3877b0d120dc42028a510d620874110825916cd08760f38c670de507ce39c813108be01ec00e81e70e8607bc3998313070907be284800083db0ac425441e78a0a0002098c08100fa330c0984029800200a4284872e82631a7c09881010c761b9a098c13103ba079c0d680010bce27120f3c07b00fa05ba0c5c001005214143b8417587e2079a094c3190315046616f8694808309c412f827503a21bb2014c501000300a40008c13023207b40f787470c161d843b68081008211dc23d87830b4e105c0ee8175089e04a43be837108f22c442538be68083304c08c8029000207b40f787470c161d843b6821d0efe01040f983710f0605d43be421d843a1df42fc81f30f050876305876106e215f460140418c4e0bd4020420f862a01020f9c08100fe27043be85290b360be20f7c0a304f20d6c02041ed8a7200a4058801d066e0d6c0c54119982604640ba81ed03de14e401481f30162007419b41f38b4e05d405880af07e215542e441ef8efa1d1c639852d0bf61324306876083db304c08c81750efa1d5c23b85fb0ec2103c0f68c030e8d07b60008c130eae0464014801d0bf61d8420781ed0016006c00c89e30e6a1dfc27f81630eed07b66098029016200742fd876102ea1df4005801b0032278c23b80af010201ec2aa8c0308ea1d1a0f3c08100f60c4c1ce417598261ce42fc828f0eed046600080b1015a020403e8119198a05d43ac8585089e048c09641758b161d6208ccc130052000408c80498162012208cc77d0eae1d84207876d0f0611ec040807b18061d1c1cf818b06b60bd439b8457086500066098000818729c4173400180fa00a400e800b003600644f18327010201fc06186230e8e1a3408c85150e7217e43ac85290eee11543c184c3194614b42cd824709fa089c27081db0716000208cc68d00fa2bcc3b086230e8e1df41b886f9041603a2061c07d01622bcc3b080af0efe13fc3bb87390efa155429786670f06166c34684c90d721be4040807f04be082c3028463170d00a660980290e31018e264852f0bf900a60618c130d1a05d42ad807f03da135c39c81e700c61df412386f904160464112856b00520d2c1ab8b7883db304c0ba8081001601fc00d877708aa07640f6877d0bf21e0c294852d068e1be20f6cc130d1a01fc37c820b164613bc537406398261a3426b87390efa079c12381eb03ee05d42ad80c300fe0894014834b16d900a6014851300c6187c2f541e798261ce43be84c902ea1be4105856f0a5a14720f1c29f040105d660980b1015e028c03f877f0d1a096412684ff0eee1ce43be85550a5e07dc5b4404d809a172a077c5570a51030e0618c2f01dd058e26a8313031504660b184f109de2d02077c0ef01861ce403f877d0d1a046437c820b053e05d208cc0ef02321a3439c877d0df2082c0f1821d03ce16920f1c07b00fe07bc107416396fa13cc5a24119823203bc0618c2f0d1a1ce43be807f03ca07cc0fb8338823303bc0618c2f03c61a3439c877d09ce13ac2c581630ec207b43a38371023207de10586f883db0bd4311831306321db439b89b70ead0466040807f13f607b408c41e3815e028c12c4175967e13cc5b640c382ea03bc057807b00fe006c0f180c30bee07dc0f882d506720d3410f86730cea0a8c33c434d93c213cc4ed433993f213cc4f241f781de05d406180af0036078c4f384f31415030e0f981f709ce16142dc80af015a0b2c00d81e30daa1c6437c82b1018505d62fb817485ab26bc27989a8843b01ec03f8365043a269c10d89ac843b087410f89de82eb))))) (q (q (q (ReplayFast.packedGroup 6 0x30f2052c8a7114a150c0528a3a81f7131c05a85830a5a0a9453740c98296053462540b78a5a0292059c3710d850176609805c814b199c45b405d80f2029403c805d00f20e9c05940b580e6199c48940b3801201e4397891d1276165c0398483125d0296019891880bb00cc491405b860a0d5202cc923150224ea02bc009084a0d4c0124015892a113a009c14908c500461588af117ed0026064829f00120b8c00480130d8a03ec064800900261b14008805d00b207c452584e68023004c39680130652074433d40098012016c00a8137002207640e3805706521a6a02bc05d00ae199202dcc29014a0044120804113a604dc02d8299086a090405a80b305961b841688bf704161d32052c0a50022032461482a10ea902960088137016e029402e805900ae050c0898065027e06b4203836882871664334875080b7016402b867f0226062a008c05b13a6004202dc13700b616640a180410485050e02d8137038e050c2cc85b10a0a1ab20a1c329026d03ee31289ba80b7050c0088247026e016c35a86250b110046120875b01f6050c09b827b0022017402c8057027e0d9c08082f5069218ac35a40fb85a6050c09b859f0482017402c844d08ee02dc05280570d6a0974508878101f6122c3af840f0cb61dd41b483670626101a169c1370b3210a405b80b500ba016c02c8057089a0b4c12184810b620da41b383ef180a155c547819d0a0a119c3a0875d06e21de2169c5990916090e3168010826f0b4c09b41438542032209bc13707661b5c02e805714522a243684137826e004402c8057027e304c08086d30882185436341378022032409b81dd0d8e304c34186d28193154c121814300ba016c02c84d502021a6c14c8451019218ac3634243822613520a1c5bb02861ad4121855300210ece24583b2848712bc22c805d00b2090c22644af832e12ba0a1c05900ae174c08081428aa7016402b85528ba716ec02e805b00b2015c2e98145035a0a6422880c9148d174e02c80570c2a00442a9c1ad028912be02c80570289090e23b84ae8483090400885d300ba015c14c85b70e2e165c1b381830e1a0c5431687048483174c12182410e29090e121871b0766304c38b85050b4e122c2a980108b7314bc2b145539456154c382424384860ecc2d2c4771451090e38a85bd048610d621a83b28487174c120c05707f2090a0e0c5250a5609040e0443b84c2097c3e340f381e610ec1cd458f8b4e0ec4228457d8592164a0c2c07d030915462a88abe8aef16ac2288a4b0b1e025a1c8c3050721025e21080968ae71644212c427084a00922b2c4cd0799157621380fe8817102c52d81708aab140438e448d891a303a2a8c45b08b21e822a3c3c313ad14f623b8c028a73150c2e443b18b4e0ba41d883368a6f0c4c129451381ce22ca23dc47b097113f61e1837e89e72b740cb847b0975129e2ee8477094d13be2ae82d889b3169c24585cd0a2e061c1a144d580b2015c0a144a78976065c56e44998faa116c3e9448d878a292a121c05d06d2174a094c0af156a16ac12181288907169c24585c902fb1734001817d0a2d057e0af81dc88ff060c40d447b88ee284223cc41f089d11d663388b088c70ac40994441853228aa0f7cc07149505fe0bf81ee886b0a6450b415f95e612040af43bb856a31aa1d8c49d07610ebe15f8c2a822b043408a802482fb038c1dd4119875e046200fc01f02f910162d386d882fb0034569408782fa021a1cdc047185903262c380c8872b0fbc115c3130735005e609882f002e20742cb822b0c5a202a115c395182620bc35386a90a121fdc280822b10490e566098033105d0a3612585370ac9031e24a80c705e2047202fc49900bd08ae1448315021a045409584e4802f005c22040c183c2155200bc0c1080a005c14682ce81831f9c2f780c10976065c16d8017105a20c41ca8c2f146620ba060c7e709720f2c00b80c104550eee1de82668183030425d422b905a08ac2e7882f0a5a0a342b14017802e0eec35386a908e612ec17381870db90eee609882f086a1fdc00b860108b6202c0ee8417077610f222ac503098a1232220cc13105d10d61fc84b9002f110421a83f90fee0fcc609882f091620c42ca801714422092220c43507f21fdc609882f08b630a440544358ada14b4609882f08ee122c5228830880b122c418426d892e056207cc0f904d90f86266832f004d0f3629585250482155a0e2c1c50ae90eee25c87f309750e9e262863687430f5c2b4439f855e17420b3c49502cd0e7624a841f02e10e2e6188135070b129c16d4365945e137a1abc4c30aee18c429343518a1a142c4a3434d8b1a09ac1348a6286970c4c27543478e160af409383cc868b2ac42d9434398c2173219cc2b1057e237a193c3b706fd077e0ef8aa481eb03d42a842f989ca094c267838485bb150c01e407980f214242838503132d0b561bd82c285a3150c2e5425584aa190a14ac295140e04ac3488a4c80c3151c03042a3879612fa147c2e70592122c4d2428d8a0a20b213cc25d0bc6027a133c245088101e603c850109fe250a110c229044108ce26684e8844b17242c2852482f305e41d383e081bb015c06e80be8443086c128421f87260e8210ec0bf01e2017c1dd8572841b095c2ba80df0401082620b844e840f23dc22c88e683e70d1448041ef911a) (ReplayFast.packedGroup 6 0xb2c2c684cf025615bc56b81270536171c06d41e5858e152c4e7415d8a0a14243fc410f85c213ac087815c8383042c1a641899002005c1b8881480d316ac00084cd013e094c1488a0703c6085c17681c0803f048c14f85ab00d6000400f81d703aa07940ac806f034a051407a82fd089e1c041998189047a04a4250873d00d2138c1b541e580d6007c0ea81d7024600040f282fd09ca0ba415141eb8a0a1424495893309b6248200fc123053e007c0f5806f004207f40a281e1181907ae091806b03ca139a0f1ca0703ae00920e2c31307de0e541298c1b06c506c60008047021607d200fc06b003e0714000826307f2108c14881270e1612243e84195801a0c740ff815d80ce0004272858b0b0a06c205cc10f0885008603781e2803f01ac0e2800104c600840068a0702ba0a942d58127084609ec148801f053211445348335017206542ac80db053a2ab427581eb03de15c2148c4cd155909ee00082a504c6049c1488021001a04a42118a0715320a62132c001044a07d609584e483d315144eb415d80020a94189832f06960fc42c2826306d607d40f4815c82af16ac0ab41c5985201ac0e28205024605a427b81e5078a0ba427241ff800213ac273831d0255054e00084eb061a054a0f2c4cf091907160358001038a0c3418d823d140e295c14f802503c2069c21181e515320af20f2cc07078e15b20e2c1230b5601ac00084eb09ca094c2c5858d099e295c06d81e103ca2b5c15e8195030215c41e480d483030fdc1f380be80d70604035407984ca0b2c0ff406b80f201ac1a883f9000209ec0e284b886a31404284893d0a1201ac1a881ad097611dc2ee88aa86a3142446c42838992097c2cb858304e210344ec41818a120a0a035cc2900f201ac2848181000d044e2a181128693095400083478afa101416580bf07ee15d2141c00700f208762d480010afa101416580010aea09541fe821c83030a7c03785df000215f42028293059604e41008c71030101ae61485090a0201e42d689c50d420a7c03785df00de0a7c00085ab02460a0c54d806b08a20cd40d5426d883e09b20e1c1c30a510a4e1f583fd017d0a3e16380be835f00041f984b7038a06ba0ffc3ff0ae906c61698442835310641a341598002056203cc5010b5a00041a4807902b30a3c091829f00de0a0c0d881a902b207841498c7b03fd05660008159017e0cd4611428f85ce0b1c147417d891605f21a4c349057d0d360ad855c869316b403c85050692116461489628693141461481a50c52258a1a3c9d5195d0afe2828986854708f404b41e7849a31e2083c4770545036615f80d8802702dc0f38935000e251c46e88b110c60afc2ce8a250b8624b423b8013020d079e05b8007128e22c446e84f310c506be1f984c0816f30a40f381af0306247405b841c835f001c07381e7068e06b40d784ba868f001c392893c83cf001c432885d107230a41a387c1035a2b9412f88570b2a216420782cf03ce319a1a3cad102690ce603c82cf000e21942188007127a0d444a240e781ce211c07383391131039e28982b101ce219219fc1d114f502762d3809c863f1724046856c82fb05f42e440058b9e061c00241f9893a02fa079cc0118761742003cc29000d03760fc80dd03f9002600480f2830b00240c242fd801215da171c0090ae50b56004842482fb00240be40978012025a169c0090735045600481148253002409441c580120712165c0090e950a96004834c81eb002407a42a1801223e214cc009068d01860048060842f002410b42678012099a10ec009043904ae004812a80930024024429580121052132c0090db90866004821881e30024078426380120a520d5c0090355090e0048aee8483002421f423f80120f9211ec0091569054e0048152844b002434841f18012326a034c00900d10236004808c817f002405f415980120fa2012c009004903ee004841a800f001c20f85a7092a013c0ac831f01f505362a1837b05aa29040e18585029708fc16841378a8633042e485870b0a16a42378361065903ee15e8342816b052404740558a5a0e7a003cc13000d00ee45b88b0800f015401d8007016a06842a88635016f08f449740b5816a18743fd86350f4902d64e2893a80e708fc2e5403b915622c40398007800e00ec052c3f3000501ce45b861c8077304c01d405d83a20d9201dc03b00ab053448e403b80f200ec19f81830ff607443d2403b927224ec1ef8597007602dc2d7403b9276165c29680730ac624bc1e58002800f304c02e80a5121e24444518919081e2454390871f098a14042cb8137122e186c38e865b016a03ec01d82fd04ca098c296800708d213e432a8054826f246448a85970a02150c05a41138676044c2b640a580ba0294493891b125a0fd409b8555125104de2a18667124a116430e40a5814a04dc0a5814d081e0e9c2808941098e0dc42908c3d07f60a94276858283b30f2c1c6418b86e230f20a5c137029605360c18922829704dc182805d0a8615b41e5814306da0e320a1c0090a8615b419d85f9044a1494046858505a104de052805d123a24ec46c840f026e24dc1b883fb0b2e132464780e8816f08f405b41378a861cbc19d856d048e044c2df885c822700242d489cf011a172205bc667125d029602e88ab1162229c4528305014a22b41b88a3b016e)) (q (ReplayFast.packedGroup 6 0x38607081848173042c05c40579526015a09dc13b06590d0e2a1873485930b241654339803e00ca19ac7df0b421e6a191c203075907661b681d8863b091c651426d803e09b218cc1d109bd0c0600f82ce819301d4064417981a205e202bc64f00ad0bf605e8564843308642da40cb87f2032a17cc1e50afa02fa0f4c4cd0a5607a41a742f78a76180a060c0c115410bc6187843c827b048c09e42ed821604fa174c543069d0b9e2d882e1813e003215ec3f908f50a8e1a7819d042602f44eb428f85920a3a14ac20b03fb12a42d1851c8297094c006413b852a052c09d405983fa01620f9c1f3133504ee2a1813b05a10a6e29585250a9e0e0214cc2b10f310a566008c3b0b95061e0c385cc8513149c29484d306fd0a1e2cf82610cb504ee09d85c88507027c0d8427b87f2000a139c53314bd09b628288888077141401d4267836209662a185f9080a0254165833a843f150c333421d93720dec1e641ef92d607bc45d4219886206da10ac4390d9210ca106c23b04b107fe35086610d9507f60fe81ff12c908062f4896c83ff0bfc181895083fb0c04181894a83ef07dc34641f9929e250c48c83d7126907be10587ac83830f4c4aa413987f204e20dbc9b510d906c60068032802b107c2d3801481d3169c07441af87e204e20bec49f03f10586149857482ab16b419c411b8b4e05f2084c007127903fe39c829480ab11dc02a40ed801a0b3a029c00d0b6100ee28088c8801b14140068053032a055400f800d00a600ec10781b11389014e006815500a606bc2a08c290bd1014e01d800100a60c4c27282630b1616340858121042a070407f816105f1014e00681550076083c20e80eb04ba16643158329006e06dc4b487531292132433180ed021217fc629811b00a613c41b7851a836f116421686631319055600681b7032a06b400f800d036e223c01d8517112a01bc0aa81fd10ce18cc43b41b7807600340d681ff036e0fbc6118a9f0e1211242ec8214836f00ec03781ff035a145c61481fd001a00ec03785e9036e07ba0fec02f090207f454f41ff835a145c614803b001a0004037815503fe07f40178201036e2034325896e836f083432581b70949083641a899f1302097417b4201920a23844798633121507fe0d68c23153e1124131810b042905561f7815483f7056c57941b7836e005a0f7c50111fd07b654b85908363220422c886e835f14044c34145803e05120cac01f0a022222096c25d0c2209ba075c81f08b22032046c08d0b91025624f8c72801b30a401d81f5012a00ec0008263001a296412a84230b4e02fc24f8125089d02e60908214815b1944272403d8b2603c401e40958076025405c800c812b27142808095040e007c0568459087626143d980eb0951025604a8459117103ae0f782b1012903a61368495068502e61fc80010916101433382e708e6099c25f40ad90da25843d5834111cd025628088c2801b00ec00081b1007606bc05c80eb032a007c2d6800103da098c006810b012a2714074812d015a0b6c0cb821501ee05ba0cac03b035e0fc40aac313027102e60008155062a06542c580b9025503ae01d800101d606c61fc862f12621f4405d83c9134903ae00f8597026a03ac2e0853b09e2005c46a8851071621fa0d7cc29007606c44e28041035d07be00f81ee8363165c0fd801f0b82140429d84f10362221a0fec2f1043e0d9a0fdc01f0a0205fa0f7c50110f907b655d8a788363235400b41af8a02063e4b384591315057624382ca81d3221422c8872815b0ac40568459118d038e1498570816f299c10c403b81c6142428087f5016e00ea071c509003e00ec07180e910be0a0c41c410f836204d2074c9f10b160c8a071c5010a1200ec00f893710ba0974331840d13e1031e18c810e816f06540338001140e090201dc03b0a12271405b801702ba1e1424c81af04161fb4074836d06e200bc3f840b7816e063c0718505018e24fc0f688da816f007c2d680b709b2009a071c50501c5063e00f850510c100ee00f85ad0a1227143cf81a111ca00ec0c787ef03db09740f641b194220aec1c24167822a07720abca9303c5051620e87cc81c7142445740c78a1214143d14079869e00e42a6837e80d706042ba401f803e01ac0a2807900d2055c0b383150512019406384e50202005c07184c30a4214141cc820b0fb1059e0b3815780d6007c03c8417000215f420281e5008a0b2c0338a07017e00942ea815683130094095842081c714140c4407980f201ac0d880e3003d06c603c8167828a057203cc06b028a007c2d680010afa10140f282cb069201e405f85750baa0f2c0f7820505ea0ec40d082bd08ee1254256881282b3111c14e414582ce007c03581fd01c504a6100828703f5038e000829f024601bc0a28a6d01c60c5c18581290355038e0918a6d00de0a7c0a281a502b20dac071840703620d2a0fec167043a007a0fac2570ba907ae2d4829d03c201320b3c167082e01ac0fa831d00020c3c11e874902ae04aa0b3c01f03ea059c24583b1096501e6000840500f1059e0fe81f505ea007c0b381ea83fb007c202857d0002079405f806b069208140fa83b1057a0b2c2b785c70aea192406f829f024604f410681a70202071c12d827283eb01ac27284eb0002133c0f1858b02ad07be2d480010afa101427584e5149a) (q (ReplayFast.packedGroup 6 0x22ea01fc04d00da00fc18b830b047a16a4112812708460a7422781e102f900fe2d48317061608f4268859100da087401f81bf02b203ca026c06d025608742d480a9009904ae0fa803c80db0c5c185823d00da025c01f821d187501b616382af18260c5418b83130b52162c09584cd09c6049c141844f08ee12540be806d0252091c16c88ed11ea241c1cb88e283db108c0f64195832a142c13642018402141432641878922061c117424387ae03f416c423b80720a0a11bc40505f1087639c829083bf0a7c0ef4203802a20ca0f4c4f504fd04261a7820317e903de15a82fc81cf0ca40e382e681c301ec19e88dc80a7014c009408d8c82027a029c83900a6217c3c8825f01ce12a2029c09f038e319c41c40139826042449d8595046e004a025c0f7013d00d601a8c13104100d62cb8297103e11fc029804b05d200d4141404b8b2e012c636881a8097012c129808c8097012c046c0ed1045012e41185ad00961ffc1f08313011a28fc366404b870e07a4070834f0a8e14b4141804b104616540ea824f00ad038614181c70f16133410180ab01c2088a0f4c3250505077605e837e838b1894141410d821a230c60981c4821b08ec14181c7021a20fc19487d6821b087400f81dd0202069408641dd86b21f5a086c10d03ba304c46288b717fa1f5a0b6c337076205b20eec10d03ba231445b89c483bb07a40e384e70b0a16da086c23b03d21ba420b828303ba10f408682a283d322a446187d703d2231428785a10f2907a64618c2f03d108ee60988c4843b30bc46241e9907e1e5432c87d6838b060c462417993460ad448441718c32046a0afc79305321e720abc5050a1201ea075c0eb0f2505362668a1a828b13ac27284cf03c5032e57684e6805f00bc0d684ba805f00bc065862f19460f2411d848b0ab1032e609848b004d026e26784e8805f00bc1f9809b18260f82017c4cd09ca133427380cb043e13340a2848102be107c0174145806a07a2065c4cd013e328c27280cb07c607a207bc0f7069d04d63cc87bf056a1e72075c349111503960a68878805f11b4272832b07260ddc0b887d0802b06c4017824305122034358814508b6005403d402f906a03b441a80e504861654144880d005e04d422d807b050600e42d8814b038a30141f68a9e81cb0a240758134805f06c407288350512203410e880104861aac35787e90f1a0b3c09a801f0296116c07587cd05ea00bc33689d114220db4124817907190396072848504860a0c358832506fa055a16ac2f50295039612180e502960a2407585b481cb090c2668283083e169c04780e5009d08760d8839d0362090c266821c85470c3c0f142898b2e090c1078a090ff109f60a585b0848716b42cb80bb0b6105160a285b4846f007c2d842178b2e13ea05dc709017507660ec87a88427103423441f18c820a0a0eccc13100e07644af81b110d6196413c895a83b330bc19c895e838701fc000877d0e8e17ec3b0837103ee2e1206ac3c90b8e03520dec547054506ee22f8c048373117c4eb416789fe297a0aec2b5038505560d8890711220ac44674045808a03ea09bc3e1154d03fe1b88a2c81fb0abc2e685cb08ee14b425882d70acd03e62778c3681c31f8c40f824d0f1502ee0fc8828815700d4273408d8b5a30a40d0407b80f6304c4a1801f02aa003404f81c710c20ca43fc407b982600cc4a14061838e01465fd85b080530204014837500a209f41bf80ab01760182028c0290aea03e4070807b011a01441ba808102ad03e601484e70a4615b2070c0fd09ce0dd404080e101f103f61ba858b099a297423740f988de109c0f140e1892e0f0404082ca80f700a404085750ada24c41e1852309ca139c4eb804b00f611ac07084bc80f7057423781d505a900a650f8253013e012c17583b713ae1334040824301020edc50f825313ae00a403d8253013e012c26680f903aa0b8a07cc1bb01f101ee50f8253005201ec1db847913ad03de1f1856e805300a450f8253013e01ec0ea835b0b0e0edc4eb821708de03dc2264029943e027c0ea8a1f099a094c01482eb0102059a072c591037a03f410b407b876e094c4eb84cd00f600a4188809f011a304c07280ff05ea11dc08081c70ade07642968275100a2914401407b81ca1334040807b052503961db8253092e275a046c08d1982150c1e082530ada15bc4eb849b01fd02361ba82c114ba0f0c2e740358372084c1f1803515d1008e2a185f902860cec04d80e5076e008c09b832d0b0a0234168413783e2126c09b40238286026c1db833b0a860c9c1448023046e084a0a6c32311260534191889307c2222c26288430f9e097c3c98349061221c420c89fc86130c24441884304be0c8c44983e11116131444b859b0692196c270840d05ea10ac205432386460e7444b4323883e16940b842fd8afe0c8c1ab41c38a6228b42e28461077500e601c82fd070104860e384e0802b13341298263013e0c2c1898121053600540e1434983a21f3a0fbc1f70ef90bc635c877d159a1a3207dc24101f60bc20c2c26b03090a46129809f05220c2c0f14319861a0c6c11e406180c215b2134c4c50a060c620fcc4ff106507060fc89910382250a0e1c453064e308a088c3790385009609185ab034a042c088802501ea0ccc22841df84d2077a0c2c423196104ee2c3858b0275) (ReplayFast.packedGroup 6 0x205c02e87ae80a316b42de817f11fe080c464888902ae0b6412388d503b619042c4404f98ce0432009c8d311a214c446740079826001c0d8801300e6001a009c0070672004c04a80268027001c009804f0b32055c2d8404f89ae03c402740138026001c03d84d700fa1f04027885b00360a0c0e3879100462154063805080fb004c03d807d01c209e43c240e1800e071401a80230fd901f6003814d0b3201f42d940138026001a03ec1c50341004e42381c50fb9001e3fd88b10026250463381c7000d004e3d2801300c601ea003c07d128e027c003407d81c2004e3fd87a500fa004c0e8847480fb1e9401380951282169c45880798992021a039c183002500ee0eb82828037165c2d980f10672060c01d801b03621ce4266828305360df40f18495152500ee13380730211006e07882670306006c01d85970b6601ce03e82be807703c419c810880370ce40d88739099a006c2d38253013e0bbc1c0834f00f215341978cad03da078a00dc1b10b4e153c00d8073069d006e19c85ad01e2099c0c181090b2e0654100803b0b66006c22c820700221eca084c183043101f62d6845900f903d62a185f900cd03ce2a681108197116c06540f186721362077c23f02d60a82074c4c509922652072c0e51121036e46581d10fb502de2e683c90b95028e0558136806314fc0184029859a00a456040678ade0c7c2e5406189360efa029c45d08ae2562027c0530f81010e0278043067223b2027c04f182623b2027c04f109207143ef404f91ce304c476804f11d6142c2188848809f013c4738043030623b2021c8e90085013e021804f11d223b2027c0950361010e60988ed0086013c04f87df00c2007c0e28848809f304c47680ed11dd010e4738501066900f604a80af036200f444884c9036222443c987cf0b4e021c421403d812a06c4027803d00860bd4096404f801202540d8803f0f5900f604a80af036203a401e8a3b0f5d00f604a80af0362013c2d380e9007a28ec4be404f812a06c4021c0170f1e1fac1a087da807b09742648663010e103c460400b8db202fc078856f0472172a004c095008610142f0804f012a00bc0d88043182610142f0820f0012028c00087370ec21df43b6874708060dc41e98be88013083c017800b0b4e00245038255007a095c2ba80df02f5002602185a7005e095403381e3007a095c2b78575016e037c0048ad4807b101401e817d017e0644104400980ce045426884e50012139a04ac54305d200bc16e800b012a0d7a06ac0610505032e22e81d880d3071c036403f8196076447685a7101e1d5c034896b1176097c63384a903a200444b28871007e002c491896d07b603f2034c0d50b4e0abc168896d01960764476880f0eae22ec55782b103a221c44b2803f00d228f449140d591da29dc47682d9048e0cea065c757023502c609380da809b203c0e3804c8097012c2af40ad8096312a018c04b006102a602585d680ff254c3d3820b1169008e1eb8a65013e14b40e38108801b01dc006802300fe23a44bf407f80ee0034011807f000e304c4bc8761102e095405488790cb21eba054c2370afa095c0b0407f80fe304c496407f94b202a403f81428153169c60988170f5e25f426488c1010f097c14a4023810e008c45f881518ce071c14180808047008c0d840878152021c056832f07e208ac52c834305e502b601789250b2e010c316891a8153001c04083430361021e03d8597062609f2040c18312ed0036006807680ff1334129832f13ad0036474807f010e0a5c00687af14ea25e2006c00d050600343d788c1013e018c4be400d838e00343d788c111ea093457a808112f9021e03f88a70c8223a44968283000d003614181c703aa0034028408183aa13340408252801b00340a584cd01030a6c18981bc80ff23a440b850511d2205c2cb88e90b62205a03bc077103201fc4bd8033003e071443d407f867e1ec203bcc13130501d6025843308261044625407195221ff2025c07f067201fc03880750df602b403b86f10a86012c0c186ea80ef01fc03a866b0d7901d603b808117ee0504347407180e201d403b82ab010101c603f80810d7a0b3c5088477094a14b405680a9010e13340ce834f0296032c1ba83a900fe107405680710482015c3718c0508b22a7c08640af805e002a056c1b100fd02a60c1807e810f053c351408181020ce403f40818d261b0403f86770cb20714387407f98261adc0a086f680fb0804019401d80fe020405780b101dd006e2d8819506521c2200cc52709fa14aa005c0470b5210142be800b059605b42b7833b0032139427581450b1a049c00d80da80331014023816d0a92048c0238019040a163a00dc0d50159006600581e5068d002e05483870e720004040801d0032002c03f801b00fa156c02385bd04ee30bc4f18123053e2aac56d8b73176a2eb42f281f718820b941d586090c1e195c30983310232146410b4047982600fc04382af0e72011c17886f8810f00fc0798163182600fc07985fb0162028c040807f00fa16f413b840701ea011c35c876d0ec21be43bf874704be0dc41eb827116fe2b9c0438bc881eb1ce400b86ef03e21df2079c03f02ea00fc054cc130e7202040e18047800200ca01fc047007e13aa023c1d5034a16a402380f509ee0ccc08582d280db007c028404d98ce)))) (q (q (ReplayFast.packedGroup 6 0x23ea0a5c0151211051600a8868828700543d34141802a200a09fc01511c504ee00a8954826f00543a2412f802a1faa096c0150fb504ae00a87ce824f00544074125802a241a091c01510a5046600a8870822f00543d64115802a1ef2088c0150f69043e00a879c821700543dd4109802a1efa07dc0150d1903e600a899081e3005448640ed802a268a073c01511a5035600a8896819b00544b840c1802a233a05fc015116902e600a8798816f005446840b5802a210a051c0151175026e00a86f8812f005437a4095802a20da039c0150f2501c600a889280db00543c74057802a2682029c01512d9014600a825d14d60082022c0b5001900ee00a803b00a2263c3be8053001225ac2d386d904aa00f40d5823503ea098c037800b024a0bb201dc0150f76241c00b88cf04be00ec137815503a201140104051802a241c00a805100a7005446780170f7618d40104045802a233c02282af015e0a7c2d489cf016e0302028c02f0f76030c4ce40458076005400b8c670f7602bc0e88020807700544ce83b90f7500e600a87bd0f7614c43df4029861a026a00fc4950019006e549800c802b30a400a40198632025a00ac0290036006401c801f00520b840e3805100290066014803905c2071c0a582f5002a319c13785810866006422c810c8073014c014401b8072006a00cc01b059e00a400d8045035a00ec00c8a0701720992029c0d50029006e014801500360ce414181c700a60ca4422405380520a0c0e38c670029011600a801b008a00a419c82830c4a21ca022c029002a00e414181c7008a0146633883a808b00a414181c700da005201cc0150b2a039a014c01b030600a43d5896711ce00e4029886d0576011415e83b912c50116014818311ce006c4b3803910da0aec1c581d88073060c014801b0602259a014c0290672014c0208039059e00e419c81830a0a014201cc3390036060c0bf805300521ee4481804107722662014c1830b5a00a401c8615025e1d9401281fe807300a40c18763002900a60148339030600e2014c33900a604040c18015017e06dc03780a3027e081c08b821080331f2c00340158036011400a86bb005206c419c85f100e20a0c29b825304c60c2c0fd80188053006c00a8811008a025401a40158052005402b878700860934167801f13a21f0a02bc045003600a402b80ed002a0b3c2888073000d015e0668045090203b401d805703aa0a0a022c0290036060c3f2882b002a0ce43e482bb01f20b3a014c01b030600a4017882b0602010402240298036060c0148809105603361d1803480530ce4014409588b2025205fc01b0306063a030c28f00c202fa04ac5b505aa0d12014c1b1099a0254022832f0051032e238800c818f0db4056c46d001902ae1258320812f077c04b40298052027a051c339035a060c614801b032e05fc16d884f040e1072012c1df0049024613081fc80ab0bfc0034021920220a401081f30122232a010c777023601544c48021014630a400689650b4e103c29c847701560b0c1b684648157169c16883a50706077c09d40a3919620a44ca85a70f6e03a40434055920220a402a84951196024415780cc80ab266c02a88ca8123097c16c8c67054e086c3db402198520082047caa918cd02060088c6680ab16f43db882904be319c48081f300aa0b62010c7b71052169c4cb89650ee6232c12f863b04de073c08181c912020ee4069819b03320acc07e83d1095602b4208802080fb023c00640218ab62404414825f049a0ee413784330b7e0abc0e382f51116273c12180fd12a20f2c1ed8091000e0834010407b82e2003203bc83704be234a022c00700a600bc02280cb1389011602981b10e72281c022406998f2015610d83ac80a7060c61480070036014c021845b14f9014e00d803908b6032c4b384a7117100e600d8a7c8067141c003400d982600cc0068a1300a500ce01980530b7a00e40d8806900aa23c443a82bb059e1424003807705b20c744b94077806616f402980390362015403488f1021e21d2034c9b300a500e619c8052806700cc0d880528067014c01c808100d200cc029406980a6007c01c850b10ea23c42888a83001900e602980390fc201ec034807c807301ec0e38053007201dc0348c67107901ee141805280ef0ce43e2403980a600ec39c803900ee006c14181d501f500e60298039038a205201cc2bb00a607141dc87888033133400c80ab0702077401c4073899a0a0c197823b04a607540de4053902e014c4a6807312f21ebc0e8826f04ea15fc08084e105ea0c14222895880e7230403d807711ea01cc19e897e80f71ebc039897f11ea0934029894d0b7a00341ea85070ad101ce47a88c100e601dc057810880e716f415a84cb12fa015626680a280a7014c2de805512fe2304039897907c225f417b87ae80e71ebc03d88c080ab01544be87af00c6230202ac05512f2027c46081c718ce205a02ac4ff00e5014e029810b12fd014e3d7800d00a625e4286805d102d014e078897500a6003406387af147a23d2029c0f1001a25d4085897f07b6014c03b85a70f5e23d41dc8a6500aa12b2085c077102e23043d7825f11ea04240578a6b12f1042603b88171182097c3d7800d10f20ac4254897d012a09a44bc40f180ee1d8408d40e18606001a03ec1c5109501ee31a881680e7) (q (ReplayFast.packedGroup 6 0xc29680010c0e055a002cc290046003c00f825f002204fc02b8055000a128c0118047028a01fc5fb40578022007c011825f18ce071c04f805580ae005201ec2f5060a030a008c03f0046007c01e80110166005c046805b002900f6011805f003f007c0bd801505ea0014251812f001e011c09582530215007e0118005094604bc004803d0282004400f8a53002e01b400580ca803f03cc097400f800a128c008800f0282049c089808500aa103400f80c70c4d003e00284a3002200240ba800f002e00cc2dc400f8046023400284a3001205d42008011002a003c02c808f17a5004601180090406004402fc5a700fa007c0a48a3918d500460028009029604ec6148053010a002408a80230012080c12f8005094609bc5358011002a011c0384005801200140ab811b01f1001600280170046017c031811080bf008c00b805f0132050c31d8c29020201ec1b8808707f606b40a4816f010603a204cc05f00f6005c011820b01322b342978bff0a3e04dc09f83730566035c06981cf0c79017e03d801702820dc40c1852f0a3d002e004805f025d0016005803500460024097805f002a133403d809f04a60a6c0dc81bb017a123c2a680050979002e005808d0045002e011801509fe29d400583550c76016c17a8101088a045a074c465020e0e3a061c2530029008e05f8009018602dc05c810d07ae04a40a783b914ca0abc29680e9002a008c042812081d3053c08680e9017d008e10780230b4e021c00b853d0ba1030e05c8009016e030c0a74129817e02e4096800900f602dc08683d70252049405a826f01b609e400b852f1486086c2b34129801201ec05b810d07ae16a40a783b914ca0abc296801f0ba1048661480a2823b132c00b40e3838e074407140ef822a027408840c98222005401a8635021900ee01d8184817718d400a405f80be050426b820300da058412680bb01d20e9c1aa816514be15a41468035024e0bd417d83070712072c29a83d900f610f4064821280bf017c10180a580da02540f3812e80bf04bc036805f0916080c052817f14bd0176036805f0406058c02e84770b4e17242e6852d048a03bc0978a8d030d0176036805f0406047402e807b010e01b4090836d072a0674019852d14be04ba090c46500f50476036864500bd03d604a80f5023a17042968621025d04762cd809481eb048409740f381e6025408e812b001b284423b807901ea003208ec11d08ee166c2e18121856a04b2079c009003e080c079812b023b01e40b44113824e068402a8432821704b40c18bf681eb0524231812c81e703cc541809481e704b40228462807b00f401a408580aa0212074c24d09fe0e8201ec03d0405015e0a0805704dd038e04f801481bb009404840cb80460052043c40f007f00fc08b4085812228ea024c079001a02140438048818303b40788131077102be0a480ca815b038400a40a788ee02b2052c52d14e2173a003c3cf000d02861ee8006813b0f6c003409188ae001a047c50d000d0036237800c810f124c0064085892e003203cc41f001901ae06280a0809b304c0264067817a03ca030c00903d5017e02f806100cb0e740064061840600d403080070a0e28f4097406180be018429b801480c30194093840f025a058c01282870255017e101805d802e14bc0c18a7f002d00f61eb81408057002408483bb021d009e00480268017050402e814280130024617800900ce0054015803d03ca002c02f857d00d5002e0048259002e019c00a800b001a00ac01e81e508aa0214003852d0afa038a01ec009015e00246178009005600f202fc143017e18d40a0403d880a15f4165400b801216a402f800b0c1600f4053806705960182033c0af00110186004800b0c1600f405381e500d6027400485a9001606a4030860b007a029c089805f03ca171c08e82c113860a2c14280dc80c3002c00485a90c16019a01ec5a900be0794030402b802a03ec04d863502c5002e00480af005600242d480f503ca1ca42be85fb013a15ac0c082930016037c6178129002a03a402c8120805700242d4805f0aea17ec015849b059500ae00485a900be15d42fd82c9077d0026609800904b2005a004c10b00120054060825f005629ac039402b82160304047855b00f2057c08781110b3e097c0528c670b7e176c0cd819905022fdc110802b0c7d002608584c90a2a169c004812b00da060c04840098012132412f80870b3e01e40ad803c80f3169c03c40878b4e021c039415b822e02942168582821704b405a80b904ba042c00a8009007a1bfc051412584be097405a410b8cb202d2060c12b025a01b41a0812e814b01b43158072811f087c4748017005e005413d8007138e005c0b88667001a14b4052818b00af05040e881428077056c006402d89d6005200bc10b018200ec0928057056a0b64047801680430aec2ce84a5005a09740f44015802a008203bc01500ed004e00a8012809b005402640e9802a03a2072c01501c9036e00a80da807f005401f407f802a01fa0bcc01502f103ae00a80ea82bf00540af4135802a04d20c1c015158905fe00a81f882fb0054542417b802a1c1a0bac0150381016600a805882db00540f74131802a04c20b5c0151591058e00a86b882c300543594159802a1a2a0abc0150efd055600a8718829f0054450414d802a) (ReplayFast.packedGroup 5 0x24007800d003e008400d80708043002400780110262007c010833d01a90086098801f15060304084401f8296048c078859d0a661702008c00f001a002400880710296006e04081148023003c00680110086046408b8bf70cb205b413c801480230044087800d0022048c0288011001e006c00b80050a6e007c0e3823305ea2a1c3f78a3b00c9007e0068c67001d006e031810e8023003400781250022103c00d866300c601ca00dc40f001a005c00d8c67038e027c075401b85620ca45fb862b01560ee401b822d01150046006800f000a004407282b102660ca45fb862b05b20b6c0a88c7503690046007806300e6057c0228132801f0034004814f016e003c05a8011000a02e400d80170652071c06d834b0066298200dc005017202d404b8a75002a14dc01982d914be15a415b82b90a6a0274050804b05bd004612680b8801f053c05a8a8301cd0036096812f0256002410182b1077201b2004c009001e006c008801f012a00d40968021025603640064021801201b404a812d006a0ad4093816115ba31e40cb80cf0332092431c8027034200541da8439042a11f401b81cb00e9007e00d8011003e003c0108c67003e0024098801b002231ac0d182d904360424088807301b226c4108402184be00246338021019a01a408b40218c7604040d280270192319c0138015039a18ec081803704be00240488a3b086629ac208810902b200ac0548add0c2e054200fc01b0022003c00480a3021a026c05c801f01ba06cc080809b147610cc01d858114d600541318026803f039c05a813114221294315821113a20b6c23e810300610046008800901e9004601780150012004400f8c6703a2042200fc01b002200bc00a84a30ab6319c0e8825f15ba31e41dd83ad019e05cc11482510896067a008c00f017200bc008401b803600bc00a814f003e04ba00dc14f025e006c00a801f98ce0744087401b808600240788155003e15e42078027004a098c0988a730035007e0078043001203c40a6814f02aa10cc21b87ef020201bc1318193024603641d78477003500460e98014801f003c087800f025e0bd40a7801f18cd003e17a800f024e045c05180bb009a13aa007c00905ea003c0968095056a0044010803d023900860d78140802303840138014801f0044010800f009d008600882f5038e13ac00a80e103a20104088401185ea002400880fb021202e431d8c67085e071c01084eb00e6005401280e080230bd4008801f838e074401640118012128c137825b0af601dc092829f034e2a941578ac703c228940c68048801f0bd401781390159000e07c809100a5000600486670236))) (q (ReplayFast.packedGroup 4 0xeb200ac00700160004004801d0006003400a801903a2045c084810f004a03dc04780e109b9006663380068017001c001800b0023018c00b400b802e000400480390006001c0008109021e01b40ae813500f228b41b680a70b89001e00080090006003405c80070026053c0738167186a00541578a5f013600cc152826306960cbc2c280b0800f02e40a780e70a66059c00a8a5f043a00ca000c003001a09dc000814f014616f405c824d012e04b41c383b901a605dc00581c701b60d2c019828d17f2034404e80070095002e0bb82750446089c0828231018a022416286470bd9000600480010016017400a400198ce00fc00681c7000600040aa810f03a200540318017001f1334119831b003100060e38003001a00040e883b9002a0abc4e7852d14be054c04f811f04d60182000c003001a02ac31d81050012169c0078001002a023c0708a308003135c0198001022203bc07e85b90116068a007c0fb0049000e00480b70012080c6338009001e080c12f811501da014c2d38005001a071c0be8015053e0d2c54380f9000618ec0808011079612d4256819708ee04f406f840900ce0ef400b865d0ba100460148157012608f427582f5147600ec0ef8188801f00241018009029616f405b8179016e097c1d68c6715e20452006c0110262) (q (ReplayFast.packedGroup 3 0x1e004800700020014001800b002e003405c811700da04d412f82d905b609c4633824b020a03dc0d1801900d618dc2b08390801b001c00081428017000c00480070002050c29880b9056a28b42e080ff0b8a0db42bd8477015e0aa2004c10f000f001c000813f0006053c00480170a62082c5ff851d0a3e0d742bf836d08ee02bc1564009800e04bc0a780e318cd001e001800d000e00240008005049a0b6415a816b017e002c01e8017002629941c486c2801706cc08080d3032e0a7c0a3806f006609ca003c00303ce04b2000c0030002001c052800700120004005801d002a003463381c7001d006608780ab0116) (ReplayFast.packedGroup 1 0x182630a40018001000a001c00480e700220422004c001000a001c073800918ce0252004c001000a001c08480e30129))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20388 : (runProg 6 (evenMask 217) (s20388,get4 s20388 0) p20388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h51 h54 h58 h61 h64 h76 h78 h84 h94 h107 h108 h115 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s20388 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5370 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6828,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2077,Z3413⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5491,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7156 u116 116),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u107 Z2428 107),(R Z4216 u86 86)⟩,⟨⟨Z440,(R Z5641 u96 96),Z440,Z440⟩,⟨Z1724,(R Z7447 u28 28),Z1724,Z1724⟩,(R u51 Z2668 51),(R Z4424 u96 96)⟩,⟨⟨(R u7 Z722 7),Z5836,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1920,(R Z7674 u108 108),Z1920,Z1920⟩,(R u57 Z2947 57),Z4730⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5401 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z6865 u108 108),Z1088,Z1088⟩,(R u121 (R u107 Z2123 107) 121),Z3471⟩,⟨⟨(R u7 Z317 7),(R (R Z5519 u93 93) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z7232,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2451,(R Z4286 u90 90)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5669,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1760,Z7503,Z1760,Z1760⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4471⟩,⟨⟨(R Z782 u14 14),Z5871,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7734 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3045 121),(R Z5251 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5425 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z6926,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2186 u108 108) u122 122),Z3548⟩,⟨⟨Z334,(R Z5564 u93 93),Z334,Z334⟩,⟨Z1574,Z7278,Z1574,Z1574⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z4319 u96 96)⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z5703,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1823,Z7571,Z1823,Z1823⟩,Z2849,Z4542⟩,⟨⟨(R u65 Z854 65),Z6757,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),Z7776,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5315 u90 90)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5451,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u57 Z1248 57),(R Z7018 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2310,Z3800⟩,⟨⟨(R u71 Z368 71),(R Z5605 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1659,Z7377,Z1659,Z1659⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4382 u93 93)⟩,⟨⟨(R u78 Z680 78),Z5775,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1857,(R (R Z7628 u108 108) u116 116),Z1857,Z1857⟩,Z2897,Z4644⟩,⟨⟨(R u84 Z948 84),Z6799,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2055,(R (R Z7828 u108 108) u116 116),Z2055,Z2055⟩,Z3351,(R (R Z5344 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5376 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,(R Z6837 u116 116),Z1030,Z1030⟩,Z2081,Z3424⟩,⟨⟨(R Z269 u14 14),Z5496,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1373,(R Z7161 u116 116),Z1373,Z1373⟩,(R u107 Z2432 107),(R Z4244 u86 86)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5650 u96 96),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1738,Z7468,Z1738,Z1738⟩,(R u51 Z2674 51),(R Z4442 u96 96)⟩,⟨⟨(R u71 Z740 71),Z5841,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1925,(R Z7691 u28 28),Z1925,Z1925⟩,(R u121 Z2957 121),(R (R Z5200 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5406 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z6869,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2136,Z3500⟩,⟨⟨(R u71 Z321 71),(R Z5525 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7251 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2463,(R Z4300 u90 90)⟩,⟨⟨(R u76 Z573 76),Z5683,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1766,Z7516,Z1766,Z1766⟩,(R (R Z2769 u118 118) u125 125),Z4486⟩,⟨⟨(R u76 Z791 76),Z6718,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u7 Z1987 7),(R Z7748 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3057 121),(R Z5270 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5433 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1184,Z6953,Z1184,Z1184⟩,(R u107 Z2233 107),Z3608⟩,⟨⟨(R u7 Z339 7),(R Z5574 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1598,Z7282,Z1598,Z1598⟩,(R u57 (R u51 Z2518 51) 57),Z4332⟩,⟨⟨Z599,Z5714,Z599,Z599⟩,⟨Z1827,(R Z7588 u28 28),Z1827,Z1827⟩,Z2859,Z4560⟩,⟨⟨Z869,Z6766,Z869,Z869⟩,⟨(R u71 Z2023 71),Z7782,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3258 u125 125) u128 128),(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5462,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u121 Z1276 121),Z7047,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3854⟩,⟨⟨(R u1 Z389 1),(R Z5613 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1689 65),(R Z7384 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2611 u118 118) u122 122),(R Z4396 u93 93)⟩,⟨⟨(R u78 Z689 78),Z5783,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1869 u108 108) u116 116),Z7642,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z4662⟩,⟨⟨(R u84 Z999 84),Z6809,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2061,(R Z7835 u116 116),Z2061,Z2061⟩,Z3357,(R (R Z5349 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5381 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,Z6850,Z1049,Z1049⟩,(R u57 Z2091 57),Z3430⟩,⟨⟨(R u78 Z288 78),Z5504,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1386,Z7182,Z1386,Z1386⟩,Z2437,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z5655,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1749,Z7474,Z1749,Z1749⟩,Z2683,(R Z4448 u96 96)⟩,⟨⟨(R u71 Z748 71),Z5850,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7714 u108 108),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5210 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5414 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),Z6873,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2151,Z3517⟩,⟨⟨(R u71 Z326 71),(R Z5530 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1554,Z7265,Z1554,Z1554⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4304 u90 90)⟩,⟨⟨(R u76 Z578 76),Z5689,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1787 u43 43),Z7540,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2827,Z4500⟩,⟨⟨(R u76 Z802 76),Z6725,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1995 7),(R (R Z7755 u28 28) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5291 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5439 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1205 u20 20),Z6976,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R u107 Z2239 107) u108 108),Z3641⟩,⟨⟨(R u7 Z343 7),(R Z5584 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1603 u93 93) u96 96),Z7326,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,(R u121 Z2542 121),Z4358⟩,⟨⟨(R Z621 u14 14),Z5741,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1834,Z7612,Z1834,Z1834⟩,(R Z2872 u115 115),Z4578⟩,⟨⟨Z882,(R Z6775 u108 108),Z882,Z882⟩,⟨Z2038,(R Z7801 u116 116),Z2038,Z2038⟩,(R Z3263 u125 125),(R Z5326 u90 90)⟩⟩,⟨⟨⟨Z194,Z5471,Z194,Z194⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7101,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2345 u110 110) u125 125),(R (R Z4192 u86 86) u90 90)⟩,⟨⟨(R u1 Z405 1),(R Z5626 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1698 65),Z7404,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u51 Z2620 51),(R Z4411 u93 93)⟩,⟨⟨Z705,Z5788,Z705,Z705⟩,⟨Z1879,(R (R Z7648 u28 28) u108 108),Z1879,Z1879⟩,(R (R Z2927 u116 116) u118 118),Z4684⟩,⟨⟨(R u84 Z1007 84),(R Z6816 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2068,(R (R Z7844 u108 108) u116 116),Z2068,Z2068⟩,Z3375,(R Z5355 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5396 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z6859 u108 108),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R u121 Z2115 121),Z3446⟩,⟨⟨(R u7 Z304 7),(R (R Z5509 u93 93) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1391,Z7209,Z1391,Z1391⟩,Z2441,(R Z4272 u90 90)⟩,⟨⟨(R Z514 u12 12),Z5661,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1755,Z7478,Z1755,Z1755⟩,Z2738,(R Z4464 u96 96)⟩,⟨⟨Z768,Z5861,Z768,Z768⟩,⟨Z1963,Z7720,Z1963,Z1963⟩,(R u57 Z3022 57),(R (R Z5233 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5419 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R Z6880 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3524⟩,⟨⟨(R u71 Z330 71),(R Z5545 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1559,(R Z7274 u108 108),Z1559,Z1559⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z4308 u90 90)⟩,⟨⟨(R u76 Z586 76),Z5695,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1818,(R Z7555 u116 116),Z1818,Z1818⟩,Z2833,Z4510⟩,⟨⟨(R u65 Z843 65),Z6742,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),(R (R Z7759 u28 28) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5302 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z6995 u28 28),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2254,Z3689⟩,⟨⟨(R u71 Z363 71),(R Z5592 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7358 u28 28) u108 108),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2564,Z4368⟩,⟨⟨(R u78 Z629 78),Z5766,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1838,Z7618,Z1838,Z1838⟩,(R Z2877 u115 115),Z4586⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z6791 u116 116),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2046,Z7822,Z2046,Z2046⟩,Z3322,(R (R Z5337 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5486,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1355,Z7139,Z1355,Z1355⟩,Z2403,(R (R Z4204 u86 86) u96 96)⟩,⟨⟨(R u65 Z427 65),(R Z5634 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1717,Z7428,Z1717,Z1717⟩,(R (R u51 Z2634 51) u179 179),(R Z4416 u93 93)⟩,⟨⟨(R u7 Z714 7),Z5826,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1900,Z7668,Z1900,Z1900⟩,(R u57 Z2940 57),Z4710⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6822,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2073,Z3385,(R Z5360 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5371 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z6832,Z1023,Z1023⟩,Z2078,Z3415⟩,⟨⟨Z247,Z5492,Z247,Z247⟩,⟨(R (R Z1365 u28 28) u155 155),Z7158,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2429,(R Z4226 u86 86)⟩,⟨⟨Z450,(R Z5642 u96 96),Z450,Z450⟩,⟨Z1726,Z7455,Z1726,Z1726⟩,(R u51 Z2669 51),(R Z4428 u96 96)⟩,⟨⟨(R u7 Z723 7),Z5837,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1922,Z7675,Z1922,Z1922⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4732⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5402 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6866,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2125 107) 121),Z3472⟩,⟨⟨(R u71 Z318 71),(R Z5521 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,Z7241,Z1461,Z1461⟩,Z2454,(R Z4291 u90 90)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5670,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1763,Z7505,Z1763,Z1763⟩,Z2757,Z4472⟩,⟨⟨(R Z783 u12 12),Z5872,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7735 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 (R u107 Z3047 107) 121),(R Z5255 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5429 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z6939,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2187 u110 110) u122 122),Z3550⟩,⟨⟨(R u7 Z335 7),(R Z5566 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1577,(R Z7279 u108 108),Z1577,Z1577⟩,Z2507,(R Z4320 u96 96)⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5705,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1824,Z7572,Z1824,Z1824⟩,Z2853,Z4544⟩,⟨⟨(R u65 Z856 65),Z6758,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),Z7777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5317 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5452,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1253 57),(R Z7020 u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2313,Z3821⟩,⟨⟨(R u71 Z369 71),(R Z5606 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1666 1),Z7378,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2596,(R Z4383 u93 93)⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z5776,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7633 u28 28),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4650⟩,⟨⟨(R Z969 u115 115),Z6800,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2056,(R Z7829 u108 108),Z2056,Z2056⟩,Z3352,(R (R Z5345 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5378 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R Z6841 u28 28),Z1032,Z1032⟩,Z2082,Z3425⟩,⟨⟨Z270,Z5497,Z270,Z270⟩,⟨Z1378,Z7162,Z1378,Z1378⟩,(R u107 Z2433 107),(R Z4245 u86 86)⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z5651 u96 96),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1741,Z7469,Z1741,Z1741⟩,Z2677,(R Z4444 u96 96)⟩,⟨⟨(R u71 Z742 71),Z5842,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1931,Z7699,Z1931,Z1931⟩,(R u121 Z2961 121),(R (R Z5201 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5407 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R Z6870 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2138,Z3501⟩,⟨⟨(R u71 Z322 71),(R Z5526 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z7255 u28 28) u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2472,(R Z4301 u90 90)⟩,⟨⟨(R u76 Z574 76),Z5684,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u51 Z1768 51),(R Z7522 u28 28),(R u51 Z1768 51),(R u51 Z1768 51)⟩,(R (R Z2770 u118 118) u125 125),Z4488⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z6719,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u7 Z1990 7),(R (R Z7750 u28 28) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 (R u107 Z3060 107) 121),(R Z5271 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5435 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,Z6965,Z1191,Z1191⟩,(R (R u107 Z2236 107) u108 108),Z3609⟩,⟨⟨(R u7 Z340 7),(R Z5575 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z7288 u108 108) u116 116),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,(R u57 (R u51 Z2521 51) 57),Z4342⟩,⟨⟨Z615,Z5715,Z615,Z615⟩,⟨Z1828,(R Z7591 u28 28),Z1828,Z1828⟩,Z2860,Z4562⟩,⟨⟨Z871,Z6767,Z871,Z871⟩,⟨Z2030,(R Z7783 u108 108),Z2030,Z2030⟩,(R (R Z3259 u125 125) u128 128),(R Z5323 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5466,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u121 Z1277 121),Z7062,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2336,Z3866⟩,⟨⟨(R u1 Z392 1),(R Z5614 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),Z7385,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4399 u93 93)⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z5784,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7643 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z2914,Z4666⟩,⟨⟨(R u84 Z1001 84),Z6811,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2062,(R Z7837 u108 108),Z2062,Z2062⟩,Z3359,(R (R Z5350 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5390 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z6852 u108 108),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R u57 Z2093 57),Z3441⟩,⟨⟨(R u78 Z291 78),Z5506,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1388,Z7195,Z1388,Z1388⟩,(R u107 Z2438 107),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z5656,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1750,(R Z7475 u108 108),Z1750,Z1750⟩,(R Z2692 u20 20),(R Z4456 u96 96)⟩,⟨⟨(R u71 Z749 71),Z5852,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1951,(R Z7716 u116 116),Z1951,Z1951⟩,Z3018,(R Z5220 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5415 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),(R Z6874 u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3519⟩,⟨⟨(R u71 Z327 71),(R Z5531 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1555,Z7266,Z1555,Z1555⟩,(R (R Z2479 u64 64) u176 176),(R Z4305 u90 90)⟩,⟨⟨(R u76 Z580 76),Z5690,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u107 Z1793 107),Z7552,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u51 Z2830 51),Z4504⟩,⟨⟨(R u1 Z814 1),(R Z6727 u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),(R Z7756 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5292 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5441 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1207 u20 20),Z6983,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R u107 Z2240 107) u108 108),Z3647⟩,⟨⟨(R u7 Z344 7),(R Z5586 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1604 u96 96),Z7337,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u121 Z2550 121),Z4362⟩,⟨⟨(R Z623 u14 14),Z5748,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1835,Z7613,Z1835,Z1835⟩,(R Z2873 u115 115),Z4579⟩,⟨⟨(R Z887 u20 20),(R Z6777 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2041,(R Z7810 u116 116),Z2041,Z2041⟩,Z3317,(R (R Z5328 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5472,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7112,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R Z2346 u110 110) u125 125),(R Z4196 u86 86)⟩,⟨⟨(R u65 Z421 65),(R Z5629 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1704 65),Z7405,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u51 Z2623 51),(R Z4412 u93 93)⟩,⟨⟨(R u7 Z707 7),Z5817,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1885,(R (R Z7650 u28 28) u116 116),Z1885,Z1885⟩,(R (R Z2928 u118 118) u128 128),Z4685⟩,⟨⟨(R u84 Z1008 84),Z6818,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2070,(R (R Z7851 u108 108) u116 116),Z2070,Z2070⟩,Z3378,(R Z5356 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5397 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R Z6861 u116 116),Z1077,Z1077⟩,(R u121 Z2117 121),Z3447⟩,⟨⟨(R u7 Z305 7),(R (R Z5511 u93 93) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1392,Z7220,Z1392,Z1392⟩,Z2443,(R Z4274 u90 90)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5664,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1757,(R (R Z7484 u108 108) u116 116),Z1757,Z1757⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4466 u96 96)⟩,⟨⟨Z778,Z5862,Z778,Z778⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7721 u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 (R u51 Z3029 51) 57),(R (R Z5237 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5421 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),Z6895,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2171,Z3545⟩,⟨⟨(R u71 Z331 71),(R Z5549 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1560,Z7275,Z1560,Z1560⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z4312 u90 90)⟩,⟨⟨(R u76 Z589 76),Z5696,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1820,Z7556,Z1820,Z1820⟩,(R u51 Z2836 51),Z4512⟩,⟨⟨(R u65 Z845 65),(R Z6746 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),(R (R Z7763 u28 28) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z5308 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5447,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,Z7003,Z1235,Z1235⟩,Z2256,Z3691⟩,⟨⟨(R u71 Z364 71),(R Z5595 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7360 u28 28) u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2576,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R u78 Z632 78),Z5768,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1845,Z7620,Z1845,Z1845⟩,Z2878,Z4624⟩,⟨⟨Z917,Z6793,Z917,Z917⟩,⟨Z2047,(R Z7823 u108 108),Z2047,Z2047⟩,Z3325,(R (R Z5338 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5487,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,Z7146,Z1358,Z1358⟩,Z2404,(R Z4206 u86 86)⟩,⟨⟨(R u65 Z428 65),(R Z5636 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1718,Z7437,Z1718,Z1718⟩,(R (R u51 Z2635 51) u179 179),(R Z4419 u93 93)⟩,⟨⟨(R u7 Z716 7),Z5827,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1905,(R Z7671 u116 116),Z1905,Z1905⟩,(R u57 Z2941 57),Z4712⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6823,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2074,Z3386,(R Z5361 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5372 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,Z6833,Z1025,Z1025⟩,Z2079,Z3420⟩,⟨⟨Z263,Z5493,Z263,Z263⟩,⟨Z1368,(R Z7159 u108 108),Z1368,Z1368⟩,Z2430,(R Z4228 u86 86)⟩,⟨⟨Z460,(R Z5647 u96 96),Z460,Z460⟩,⟨Z1729,Z7461,Z1729,Z1729⟩,(R u51 Z2671 51),(R Z4430 u96 96)⟩,⟨⟨(R u71 Z733 71),Z5839,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1923,(R Z7676 u116 116),Z1923,Z1923⟩,(R u121 Z2955 121),(R (R Z5196 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5404 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6867 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 Z2126 121),Z3491⟩,⟨⟨(R u71 Z319 71),(R Z5522 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1464,Z7242,Z1464,Z1464⟩,Z2459,(R Z4292 u90 90)⟩,⟨⟨(R u107 Z532 107),Z5680,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1764,Z7506,Z1764,Z1764⟩,(R (R Z2766 u118 118) u125 125),Z4474⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z6716,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1977,(R (R Z7737 u28 28) u108 108),Z1977,Z1977⟩,(R u121 Z3048 121),(R Z5256 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5430 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z6940,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3555⟩,⟨⟨(R u7 Z336 7),(R Z5570 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1579,Z7280,Z1579,Z1579⟩,(R u57 (R u51 Z2509 51) 57),Z4322⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5706,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1825,Z7577,Z1825,Z1825⟩,Z2854,Z4545⟩,⟨⟨Z859,(R Z6760 u108 108),Z859,Z859⟩,⟨(R u71 Z2021 71),(R Z7778 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5319 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5453,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1254 57),(R Z7023 u108 108),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3823⟩,⟨⟨(R u71 Z370 71),(R Z5610 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1672 1),(R Z7381 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4384 u93 93)⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z5777,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R Z1867 u116 116),Z7634,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4652⟩,⟨⟨(R u84 Z997 84),Z6806,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2058,(R Z7830 u116 116),Z2058,Z2058⟩,Z3353,(R (R Z5346 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5379 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z6842 u28 28),Z1046,Z1046⟩,Z2083,Z3427⟩,⟨⟨(R Z271 u14 14),Z5498,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1379,(R (R Z7168 u108 108) u116 116),Z1379,Z1379⟩,(R u107 Z2434 107),(R Z4248 u86 86)⟩,⟨⟨(R u76 Z470 76),(R Z5652 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1744,(R Z7470 u108 108),Z1744,Z1744⟩,Z2678,(R Z4446 u96 96)⟩,⟨⟨(R u71 Z745 71),Z5847,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7706,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2962 121),(R (R Z5205 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5412 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z6871,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2140,Z3503⟩,⟨⟨(R u71 Z324 71),(R Z5528 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7258,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4302 u90 90)⟩,⟨⟨(R u76 Z575 76),Z5685,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u51 Z1771 51),(R Z7525 u28 28),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z2825,Z4490⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z6720,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R u7 Z1992 7),(R (R Z7752 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071,(R Z5275 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5436 u96 96),Z88,Z88⟩,⟨Z1197,(R Z6972 u28 28),Z1197,Z1197⟩,(R (R u107 Z2237 107) u108 108),Z3611⟩,⟨⟨(R u7 Z341 7),(R Z5576 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1601 u93 93) u96 96),Z7301,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,(R u121 Z2538 121),Z4344⟩,⟨⟨Z618,Z5730,Z618,Z618⟩,⟨Z1832,Z7599,Z1832,Z1832⟩,Z2865,Z4574⟩,⟨⟨Z873,Z6772,Z873,Z873⟩,⟨Z2032,(R (R Z7792 u108 108) u116 116),Z2032,Z2032⟩,(R (R Z3260 u125 125) u128 128),(R Z5324 u90 90)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5467,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1282 u90 90) u93 93),Z7076,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R Z2342 u110 110) u125 125),Z3868⟩,⟨⟨(R u1 Z396 1),(R Z5615 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1694 65),(R Z7386 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u51 Z2618 51),(R Z4400 u93 93)⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z5786,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1871,(R Z7645 u28 28),Z1871,Z1871⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),Z4668⟩,⟨⟨(R u84 Z1002 84),Z6812,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2064,(R (R Z7838 u108 108) u116 116),Z2064,Z2064⟩,Z3372,(R Z5352 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5394 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),Z6856,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u57 Z2100 57),Z3443⟩,⟨⟨(R Z296 u86 86),Z5507,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1389,Z7196,Z1389,Z1389⟩,(R u107 Z2439 107),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨(R u76 Z481 76),Z5657,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1752,Z7476,Z1752,Z1752⟩,Z2719,(R Z4458 u96 96)⟩,⟨⟨(R u71 Z751 71),Z5858,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1954,Z7718,Z1954,Z1954⟩,(R u57 Z3019 57),(R (R Z5228 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5416 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z6876 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3521⟩,⟨⟨(R u71 Z328 71),(R Z5540 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1557,Z7272,Z1557,Z1557⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4306 u90 90)⟩,⟨⟨(R u76 Z583 76),Z5691,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u107 Z1796 107),(R Z7553 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u51 Z2831 51),Z4506⟩,⟨⟨(R u1 Z817 1),Z6735,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),(R (R Z7757 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5296 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1215 84),Z6986,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u107 Z2241 107),Z3651⟩,⟨⟨(R u71 Z361 71),(R Z5588 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1605 u93 93),Z7347,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u121 Z2551 121),Z4364⟩,⟨⟨Z625,Z5750,Z625,Z625⟩,⟨Z1836,(R Z7614 u108 108),Z1836,Z1836⟩,(R Z2874 u115 115),Z4582⟩,⟨⟨(R u84 Z894 84),Z6786,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2042,(R Z7819 u108 108),Z2042,Z2042⟩,Z3319,(R (R Z5330 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5482,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7122,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2347 u125 125),(R (R Z4200 u86 86) u93 93)⟩,⟨⟨(R u65 Z422 65),(R Z5630 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,Z7416,Z1712,Z1712⟩,(R u51 Z2626 51),(R Z4413 u93 93)⟩,⟨⟨(R u7 Z710 7),Z5821,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,Z7654,Z1894,Z1894⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z4686⟩,⟨⟨(R u84 Z1010 84),(R Z6819 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2071,Z3382,(R Z5357 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5399 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,Z6863,Z1079,Z1079⟩,(R u121 Z2119 121),Z3469⟩,⟨⟨(R u7 Z306 7),(R (R Z5514 u93 93) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1393,Z7221,Z1393,Z1393⟩,(R u107 Z2444 107),(R Z4276 u90 90)⟩,⟨⟨(R Z519 u43 43),Z5666,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1758,Z7495,Z1758,Z1758⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4468 u96 96)⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5869,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R Z1973 u118 118),Z7722,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3031 57),(R (R Z5245 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5423 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z6910,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3546⟩,⟨⟨(R u71 Z332 71),(R Z5550 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1565,(R Z7276 u116 116),Z1565,Z1565⟩,(R (R Z2504 u110 110) u128 128),(R Z4315 u93 93)⟩,⟨⟨(R u76 Z593 76),Z5697,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1821,(R (R Z7562 u108 108) u116 116),Z1821,Z1821⟩,(R u51 Z2837 51),Z4516⟩,⟨⟨(R u65 Z847 65),Z6751,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3211,(R Z5310 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5448,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),Z7010,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2259,Z3756⟩,⟨⟨(R u71 Z366 71),(R Z5596 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7364,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4374 u93 93)⟩,⟨⟨(R Z651 u93 93),Z5770,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1848,(R Z7621 u116 116),Z1848,Z1848⟩,Z2885,Z4638⟩,⟨⟨(R Z938 u20 20),Z6794,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2049,(R Z7825 u116 116),Z2049,Z2049⟩,Z3326,(R (R Z5340 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5488,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1359,Z7152,Z1359,Z1359⟩,Z2409,(R Z4208 u86 86)⟩,⟨⟨(R u65 Z430 65),(R Z5637 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1720,Z7438,Z1720,Z1720⟩,(R (R u51 Z2639 51) u179 179),(R Z4420 u93 93)⟩,⟨⟨(R u7 Z719 7),Z5833,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1914,Z7672,Z1914,Z1914⟩,(R u57 Z2945 57),Z4716⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6825 u108 108),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2075,Z3388,(R Z5362 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5375 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,(R Z6835 u108 108),Z1027,Z1027⟩,Z2080,Z3422⟩,⟨⟨(R Z268 u14 14),Z5495,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1372,Z7160,Z1372,Z1372⟩,Z2431,(R Z4232 u86 86)⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z5648 u96 96),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1731,Z7462,Z1731,Z1731⟩,(R u51 Z2672 51),(R Z4432 u96 96)⟩,⟨⟨(R u71 Z739 71),Z5840,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1924,Z7677,Z1924,Z1924⟩,(R u121 Z2956 121),(R (R Z5198 u86 86) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5405 u90 90),Z35,Z35⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6868,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u121 Z2128 121),Z3498⟩,⟨⟨(R u71 Z320 71),(R Z5524 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7250 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2461,(R Z4298 u90 90)⟩,⟨⟨(R u107 Z535 107),Z5681,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1765,Z7513,Z1765,Z1765⟩,(R (R Z2767 u118 118) u125 125),Z4476⟩,⟨⟨(R u78 Z788 78),Z6717,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u7 Z1986 7),(R Z7742 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u107 Z3056 107) 121),(R Z5266 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5431 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z6950,Z1182,Z1182⟩,(R u107 Z2228 107),Z3606⟩,⟨⟨(R u7 Z337 7),(R Z5571 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1597,(R Z7281 u116 116),Z1597,Z1597⟩,(R u57 Z2512 57),Z4330⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5707,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1826,Z7582,Z1826,Z1826⟩,Z2855,Z4548⟩,⟨⟨Z864,(R Z6762 u116 116),Z864,Z864⟩,⟨(R u71 Z2022 71),(R Z7780 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3257,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5461,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1256,(R Z7025 u116 116),Z1256,Z1256⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3824⟩,⟨⟨Z386,(R Z5611 u96 96),Z386,Z386⟩,⟨(R Z1680 u161 161),Z7383,(R Z1680 u161 161),(R Z1680 u161 161)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4392 u93 93)⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z5778,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7637,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4660⟩,⟨⟨(R u84 Z998 84),(R Z6808 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2059,(R Z7833 u108 108),Z2059,Z2059⟩,Z3355,(R (R Z5348 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5380 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,Z6849,Z1047,Z1047⟩,(R u57 Z2089 57),Z3428⟩,⟨⟨(R Z272 u14 14),Z5503,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1384,Z7181,Z1384,Z1384⟩,Z2435,(R Z4255 u90 90)⟩,⟨⟨(R u78 Z473 78),Z5653,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1746,(R Z7472 u116 116),Z1746,Z1746⟩,Z2680,(R Z4447 u96 96)⟩,⟨⟨(R u71 Z746 71),Z5848,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7712,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z2963 121),(R (R Z5206 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5413 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),(R Z6872 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2145,Z3505⟩,⟨⟨(R u71 Z325 71),(R Z5529 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1553,Z7259,Z1553,Z1553⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4303 u90 90)⟩,⟨⟨(R u76 Z577 76),Z5687,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u51 Z1777 51),Z7533,(R u51 Z1777 51),(R u51 Z1777 51)⟩,(R u51 Z2826 51),Z4492⟩,⟨⟨(R u78 Z799 78),Z6724,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u7 Z1993 7),(R Z7754 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5290 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5437 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1203 u20 20),Z6973,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R u107 Z2238 107) u108 108),Z3613⟩,⟨⟨(R u7 Z342 7),(R Z5582 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1602 u93 93) u96 96),Z7314,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,(R u121 Z2541 121),Z4348⟩,⟨⟨(R Z620 u14 14),Z5736,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1833,Z7606,Z1833,Z1833⟩,Z2866,Z4576⟩,⟨⟨Z881,Z6773,Z881,Z881⟩,⟨Z2036,(R Z7799 u108 108),Z2036,Z2036⟩,(R (R Z3261 u125 125) u128 128),(R Z5325 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5470,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7089,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2344 u110 110) u125 125),(R Z3910 u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z5616 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),Z7387,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u51 Z2619 51),(R Z4408 u93 93)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5787,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1877,(R Z7646 u28 28),Z1877,Z1877⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4670⟩,⟨⟨(R u84 Z1004 84),(R Z6814 u108 108),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2067,(R Z7842 u116 116),Z2067,Z2067⟩,Z3373,(R Z5353 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5395 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z6857,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R u121 (R u107 Z2112 107) 121),Z3445⟩,⟨⟨(R u7 Z302 7),Z5508,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1390,Z7208,Z1390,Z1390⟩,(R u107 Z2440 107),(R Z4266 u90 90)⟩,⟨⟨Z493,Z5659,Z493,Z493⟩,⟨Z1754,(R Z7477 u116 116),Z1754,Z1754⟩,Z2735,(R Z4462 u96 96)⟩,⟨⟨Z758,Z5860,Z758,Z758⟩,⟨Z1957,(R Z7719 u108 108),Z1957,Z1957⟩,(R u57 (R u51 Z3020 51) 57),(R (R Z5232 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5417 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),(R (R Z6879 u108 108) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3522⟩,⟨⟨(R u71 Z329 71),(R Z5544 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1558,Z7273,Z1558,Z1558⟩,Z2489,(R Z4307 u90 90)⟩,⟨⟨(R u76 Z584 76),Z5694,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1814 u115 115),Z7554,(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u51 Z2832 51),Z4508⟩,⟨⟨(R u1 Z823 1),Z6741,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2007 71),(R Z7758 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z5301 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5444,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1227 84),(R Z6992 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2253,Z3663⟩,⟨⟨(R u71 Z362 71),(R Z5591 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1614,(R Z7356 u28 28),Z1614,Z1614⟩,Z2560,Z4366⟩,⟨⟨(R u78 Z626 78),Z5752,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1837,(R Z7616 u116 116),Z1837,Z1837⟩,(R Z2876 u115 115),Z4584⟩,⟨⟨(R u84 Z906 84),Z6787,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2044,(R Z7821 u116 116),Z2044,Z2044⟩,Z3321,(R (R Z5333 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5485,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,(R Z7131 u28 28),Z1341,Z1341⟩,Z2401,(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R u65 Z424 65),(R Z5632 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1713,Z7417,Z1713,Z1713⟩,(R u51 Z2632 51),(R Z4415 u93 93)⟩,⟨⟨(R u7 Z713 7),Z5825,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1899,Z7667,Z1899,Z1899⟩,(R u57 Z2939 57),Z4688⟩,⟨⟨(R u84 Z1013 84),Z6820,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2072,Z3384,(R Z5359 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5400 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z6864,Z1082,Z1082⟩,(R u121 (R u107 Z2121 107) 121),Z3470⟩,⟨⟨(R u7 Z314 7),(R (R Z5515 u93 93) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7231,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u107 Z2446 107),(R Z4284 u90 90)⟩,⟨⟨(R u76 Z522 76),Z5668,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1759,(R Z7502 u28 28),Z1759,Z1759⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4469⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5870,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7728 u108 108) u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 (R u51 Z3033 51) 57),(R Z5248 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5424 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),Z6911,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3547⟩,⟨⟨(R u71 Z333 71),(R Z5563 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1566,Z7277,Z1566,Z1566⟩,(R (R Z2505 u108 108) u128 128),(R Z4316 u93 93)⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5702,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1822,(R Z7568 u28 28),Z1822,Z1822⟩,(R u51 Z2843 51),Z4528⟩,⟨⟨(R u65 Z849 65),Z6752,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),Z7770,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5312 u86 86)⟩⟩,⟨⟨⟨Z141,Z5450,Z141,Z141⟩,⟨(R u57 Z1242 57),Z7016,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2295,Z3757⟩,⟨⟨(R u71 Z367 71),(R Z5597 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7371,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4376 u93 93)⟩,⟨⟨(R u78 Z679 78),Z5772,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1851,Z7622,Z1851,Z1851⟩,Z2888,Z4642⟩,⟨⟨(R u84 Z945 84),Z6795,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2054,(R Z7827 u108 108),Z2054,Z2054⟩,Z3327,(R (R Z5342 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5490,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z7154 u108 108),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R Z2427 u43 43),(R Z4214 u86 86)⟩,⟨⟨Z436,(R Z5640 u96 96),Z436,Z436⟩,⟨Z1723,(R Z7446 u28 28),Z1723,Z1723⟩,(R u51 Z2667 51),(R Z4422 u96 96)⟩,⟨⟨(R u7 Z720 7),Z5835,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1919,Z7673,Z1919,Z1919⟩,(R u57 Z2946 57),Z4724⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6826,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2076,Z3412,(R Z5366 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20388 ok20388)
