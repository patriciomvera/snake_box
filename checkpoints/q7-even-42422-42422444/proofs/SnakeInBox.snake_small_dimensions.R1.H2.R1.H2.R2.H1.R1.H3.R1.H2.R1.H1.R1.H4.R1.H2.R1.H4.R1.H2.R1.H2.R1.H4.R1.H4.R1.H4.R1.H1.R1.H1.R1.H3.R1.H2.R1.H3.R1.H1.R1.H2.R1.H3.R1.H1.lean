import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s31561 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646433067019) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 8265123228703135580212) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996941) (lf 125351439925324) (lf 5167996941) (lf 5167996941)) (node (lf 9372063017957162926262) (lf 855771899257929736) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11543879812) (lf 864774696439644184) (lf 11543879812) (lf 11543879812)) (node (lf 9002857885867424759972) (lf 9371900852629469298742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 1026943867457142880) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326217) (lf 828755799856988180) (lf 3326217) (lf 3326217))) (node (node (lf 153933305790472) (lf 810742498040643628) (lf 153933305790472) (lf 153933305790472)) (node (lf 35738356244527) (lf 981886980462428218) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913024067) (lf 1130517865746268182) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 107762877792324) (lf 3375425) (lf 3375425))) (node (node (lf 10773348927599370608674) (lf 9372062976718496792620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377182341) (lf 1116998268758081600) (lf 125908377182341) (lf 125908377182341)) (node (lf 630829) (lf 138000118644778) (lf 630829) (lf 630829)) (node (lf 3219847) (lf 999910174930747466) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 125351439925259) (lf 1089541) (lf 1089541)) (node (lf 846773498580074636) (lf 9371981916323250487348) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750395977) (lf 981901274113589332) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 104462731952136) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 900803495471939608) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 1008906379203444790) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 1144050653250650218) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 108861583835156) (lf 3408153) (lf 3408153))) (node (node (lf 12550627475) (lf 864785691555921964) (lf 12550627475) (lf 12550627475)) (node (lf 17114341567) (lf 9372062984415078187066) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 137999044902938) (lf 6778560549) (lf 6778560549)) (node (lf 3342673) (lf 11006705700) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565637) (lf 8043618184630142189620) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520195) (lf 954873079279550536) (lf 127007083520195) (lf 127007083520195)) (node (lf 974947) (lf 138003608961118) (lf 974947) (lf 974947)) (lf 94563100622855))) (node (node (node (lf 11074183301) (lf 9371720692151699734552) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381430800) (lf 7379562420672666271798) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916691) (lf 8486484176279750525014) (lf 14295916691) (lf 14295916691)) (node (lf 140203773386943) (lf 792721504743063564) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117110136283283) (lf 8043744270026546003992) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297241) (lf 8043645209526441345082) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202833862875) (lf 1130525561388253192) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 7453376400973216923670) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 1008900880974053420) (lf 1564827) (lf 1564827)) (node (lf 141300197695665) (lf 1035933474257207360) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 134705073881182) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 101166881767472) (lf 3375457) (lf 3375457))) (node (node (lf 12416508069) (lf 9371810779537410097204) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 9371954905720602493000) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056419) (lf 1130514570432561222) (lf 2056419) (lf 2056419)) (lf 864793387331960843))) (node (node (node (lf 110511187370117) (lf 7379517368183718068248) (lf 110511187370117) (lf 110511187370117)) (node (lf 12148170899) (lf 9371846809433940754486) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 1144031961552863318) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 130851279847436) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546404981246148614) (lf 9150611964845915668504) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 102261695545402) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025212113) (lf 138001058529300) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 130852219371546) (lf 3424565) (lf 3424565))) (node (node (lf 3422871587) (lf 8265123224305089069100) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 8265123235300205346880) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 1130507971215212582) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539307) (lf 130854232637544) (lf 3539307) (lf 3539307))) (node (node (lf 32438747504683) (lf 98963160662068) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 1008923970718318668) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800679) (lf 16846274670) (lf 8523800679) (lf 8523800679)) (lf 105560230330379)))) (node (node (node (node (lf 286727) (lf 1026938369496236043) (lf 286727) (lf 286727)) (node (lf 3288703013) (lf 9150566944242804670516) (lf 3288703013) (lf 3288703013)) (node (lf 5436465227) (lf 1144040757645852748) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 936836692550746120) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288473613) (lf 8412580072309605793816) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 8486466144289054965814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275482) (lf 1117015860944126048) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 882806691967041556) (lf 3162383) (lf 3162383))) (node (node (lf 88520954912905) (lf 819749695282135084) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956079) (lf 8486511182484352008250) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789603) (lf 137999447965722) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 13557301322) (lf 3522881) (lf 3522881))) (node (node (lf 12148056227) (lf 7822239241346715402292) (lf 12148056227) (lf 12148056227)) (node (lf 8412670170696942895236) (lf 963880277192048712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291535) (lf 1130512369932877872) (lf 69826438291535) (lf 69826438291535)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 1144040757645852679) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 7084387493895012302902) (lf 7449485359) (lf 7449485359)) (node (lf 15101206729) (lf 1008922871877861460) (lf 15101206729) (lf 15101206729)) (node (lf 2007229) (lf 7674737322161552801800) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 1026904284635693080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9150611981338590085174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 137999447818248) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 122055723565076) (lf 3162395) (lf 3162395))) (node (node (lf 119859250946194) (lf 8412580083304722071596) (lf 119859250946194) (lf 119859250946194)) (node (lf 17114325175) (lf 8043681241621995257920) (lf 17114325175) (lf 17114325175)) (node (lf 134155788370084) (lf 138000119103530) (lf 134155788370084) (lf 134155788370084)) (node (lf 3490133) (lf 12349390886) (lf 3490133) (lf 3490133))) (node (node (lf 56628540137507) (lf 837768493851426868) (lf 56628540137507) (lf 56628540137507)) (node (lf 126457260597442) (lf 8265105225299742343240) (lf 126457260597442) (lf 126457260597442)) (node (lf 811059) (lf 1130511271360757822) (lf 811059) (lf 811059)) (lf 1144008871808172043))) (node (node (node (lf 188423) (lf 810731500911099928) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 8265006136212335362102) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 8412724221582542372950) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099197104318) (lf 10738565132) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 117110136283269) (lf 963853890255241240) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 864793390150582330) (lf 12953526425) (lf 12953526425)) (node (lf 17114603743) (lf 1130488178260787212) (lf 17114603743) (lf 17114603743)) (node (lf 3260711) (lf 909809595080851478) (lf 3260711) (lf 3260711))) (node (node (lf 1827007) (lf 1116987273641558060) (lf 1827007) (lf 1827007)) (node (lf 9445602264933595480224) (lf 8043735284817523802176) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941351) (lf 138004682506350) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 12752191550) (lf 3514795) (lf 3514795))) (node (node (lf 12416508041) (lf 8043681235024925491252) (lf 12416508041) (lf 12416508041)) (node (lf 12101532526851584983048) (lf 9371981927318366765128) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1859763) (lf 138001997692998) (lf 1859763) (lf 1859763)) (lf 1026922976333217799))) (node (node (node (lf 106507) (lf 819738702179123224) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 1008906378532192310) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 1008926170412744794) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 84672327663636) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 1116976278525526040) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150619963546) (lf 8486457139288823463994) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890896033) (lf 1130525562193559572) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408183) (lf 11409817642) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 9371927868729675431980) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 9150566950839874437184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960523) (lf 1130525563401519142) (lf 7449960523) (lf 7449960523)) (node (lf 3391859) (lf 111063425695806) (lf 3391859) (lf 3391859))) (node (node (lf 90067113590792198824411146) (lf 8265096207105371308084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 1117010363385823308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798647) (lf 720652915320127496) (lf 7986798647) (lf 7986798647)) (lf 1008916274136809479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144031961552699403) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 1008905279691817012) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 8043744303011894837332) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284664) (lf 90169080578056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5436219409) (lf 9371810764144247308312) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 8265123229802647207990) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510733373595) (lf 9150621013826612281444) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 101165002719252) (lf 3293455) (lf 3293455))) (node (node (lf 720660063086346376) (lf 819749697295401004) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216672815) (lf 8486529196882861523002) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 1130500273828397082) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 15973220462) (lf 3260743) (lf 3260743))) (node (node (lf 12148121765) (lf 8412535051706494795828) (lf 12148121765) (lf 12148121765)) (node (lf 47833655337027) (lf 1035937872303718472) (lf 47833655337027) (lf 47833655337027)) (node (lf 17248936145) (lf 1130525564072607792) (lf 17248936145) (lf 17248936145)) (lf 774702701744422923))) (node (node (node (lf 4630814725) (lf 7084324427007554584600) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 7896044233139708969014) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1026937270387376212) (lf 6107603027) (lf 6107603027)) (node (lf 69826975096895) (lf 9127657480) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3556974613) (lf 1143997876692156440) (lf 3556974613) (lf 3556974613)) (node (lf 106115288719541) (lf 9371981917422762115126) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701903) (lf 1130500272620437512) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293467) (lf 101165808402454) (lf 3293467) (lf 3293467))) (node (node (lf 19059130380) (lf 9371810775139363586092) (lf 19059130380) (lf 19059130380)) (node (lf 21475369022) (lf 900825485704495168) (lf 21475369022) (lf 21475369022)) (node (lf 57731273482311) (lf 138001461280830) (lf 57731273482311) (lf 57731273482311)) (node (lf 3490135) (lf 12349423658) (lf 3490135) (lf 3490135))) (node (node (lf 10847144912193109417990) (lf 864790089602433076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 8265123239698251857992) (lf 1646665) (lf 1646665)) (node (lf 2056437) (lf 16443228222) (lf 2056437) (lf 2056437)) (lf 981883680853491723))) (node (node (node (lf 40133852209157) (lf 8264952076524132401176) (lf 40133852209157) (lf 40133852209157)) (node (lf 3959857203) (lf 9150449851752004452406) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647124) (lf 8486529212276024311894) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249067201) (lf 792710507210866700) (lf 17249067201) (lf 17249067201))) (node (node (lf 7822230218758660702340) (lf 9150566928849641881624) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9150449853405433594008) (lf 7822320309438543102010) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17114587351) (lf 1130496974353940492) (lf 17114587351) (lf 17114587351)) (node (lf 3309867) (lf 101165808435226) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 954857686116761644) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 954868681233039424) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 138001058660388) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 13289062470) (lf 3457383) (lf 3457383))) (node (node (lf 12416589961) (lf 900818888634728500) (lf 12416589961) (lf 12416589961)) (node (lf 114912455598217) (lf 981901273039798348) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007269) (lf 1130525565817438282) (lf 2007269) (lf 2007269)) (lf 1116994970222804999))) (node (node (node (lf 1155085) (lf 7379535382582227583000) (lf 1155085) (lf 1155085)) (node (lf 169328347856932) (lf 1116992771199696950) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104419007622332438) (lf 1026940568922259546) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 891800697082265620) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 6862999537914772619308) (lf 12282159251) (lf 12282159251)) (node (lf 12685107381) (lf 8043744288718243676218) (lf 12685107381) (lf 12685107381)) (node (lf 1153045214564941984) (lf 137999447932950) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391803) (lf 107764488863812) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 8486529189186280128556) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1008911876761583680) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181262891) (lf 138001058709546) (lf 7181262891) (lf 7181262891)) (node (lf 3375481) (lf 114362363281476) (lf 3375481) (lf 3375481))) (node (node (lf 102815948431523) (lf 9150539922645040398388) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663170) (lf 119853881704524) (lf 1663170) (lf 1663170)) (node (lf 16712130775) (lf 7453151213295266594824) (lf 16712130775) (lf 16712130775)) (lf 117653516156939)))) (node (node (node (node (lf 1335443) (lf 123152416636939) (lf 1335443) (lf 1335443)) (node (lf 846773498580123812) (lf 1026919678201331764) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731143) (lf 9371909876321398472788) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 12349145096) (lf 2056379) (lf 2056379))) (node (node (lf 5570224147) (lf 8043681219631762702360) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503480342) (lf 9150566945342316298294) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224362949183415074970) (lf 9372063007504822370404) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 7674728321559367811092) (lf 3227927) (lf 3227927))) (node (node (lf 828750302635262088) (lf 8412553061706957799468) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953575611) (lf 1035930175990972474) (lf 12953575611) (lf 12953575611)) (node (lf 55531981545509) (lf 1130512368456482842) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490121) (lf 101166076461092) (lf 3490121) (lf 3490121))) (node (node (lf 15369412773) (lf 9371765743541136310324) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 8043735289215570313288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17181819056) (lf 138001998348358) (lf 17181819056) (lf 17181819056)) (lf 1143997876691730443))) (node (node (node (lf 13221568645) (lf 8043555118842196099096) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 8486340043499488362550) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586627) (lf 1117009263874359380) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563509310) (lf 81373255860236) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5704687637) (lf 8486457120597125791768) (lf 5704687637) (lf 5704687637)) (node (lf 12953526455) (lf 7379562422871689527354) (lf 12953526455) (lf 12953526455)) (node (lf 69825364418639) (lf 1130512367248523272) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490077) (lf 93468555034646) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 9371846803936382615596) (lf 1319063) (lf 1319063)) (node (lf 106115691323553) (lf 963875879145537600) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365607) (lf 138002266587210) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490139) (lf 891806191687614506) (lf 3490139) (lf 3490139))) (node (node (lf 15503646887) (lf 8412580087702768582708) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 9371927884122838220872) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056439) (lf 1130534361105285182) (lf 2056439) (lf 2056439)) (lf 864791188308672523))) (node (node (node (lf 9740205138888510980100) (lf 9150395792063801491480) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405347) (lf 8412616117599299239990) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 1035945569153761366) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105569) (lf 108861046964236) (lf 2105569) (lf 2105569))) (node (node (lf 47830433718291) (lf 1008889886529028120) (lf 47830433718291) (lf 47830433718291)) (node (lf 1414164371814629418) (lf 981886979388571706) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 23623114846) (lf 137999447916564) (lf 23623114846) (lf 23623114846)) (node (lf 3309873) (lf 12349292570) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 8412679162496524402732) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8412679173491640680512) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 1130534359360454692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309929) (lf 13960151120) (lf 3309929) (lf 3309929))) (node (node (lf 101166211170440) (lf 963869282075770932) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362699792520) (lf 116555346772044) (lf 114362699792520) (lf 114362699792520)) (node (lf 8523817079) (lf 138002668781648) (lf 8523817079) (lf 8523817079)) (lf 954868679756480519))) (node (node (node (lf 11543879812) (lf 837753100688637976) (lf 11543879812) (lf 11543879812)) (node (lf 99517816152213) (lf 8412670160794827784246) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 1117012562409242714) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198226) (lf 7896017206044386557996) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058221) (lf 9371909862027747311674) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 138001058545686) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 882809991307231294) (lf 3244351) (lf 3244351))) (node (node (lf 55528894275619) (lf 1035922479409578028) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182403) (lf 9150611986836148224064) (lf 125908377182403) (lf 125908377182403)) (node (lf 876621) (lf 1130514568553513002) (lf 876621) (lf 876621)) (node (lf 3473785) (lf 122059079008326) (lf 3473785) (lf 3473785))) (node (node (lf 102266125508770) (lf 8412679166894570913844) (lf 102266125508770) (lf 102266125508770)) (node (lf 44535388921925) (lf 1035951066443415628) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114783927) (lf 720660611901636616) (lf 17114783927) (lf 17114783927)) (lf 126450682920971))))) (node (node (node (node (node (lf 155653) (lf 1026937269984591883) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 8412697181293080428596) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448837) (lf 1117018059967332428) (lf 5436448837) (lf 5436448837)) (node (lf 2039929) (lf 882793497022201864) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 7822284261949826400280) (lf 385041) (lf 385041)) (node (lf 9002857885867424759956) (lf 8043744286519220420662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 9150612004428334268512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 93468420816916) (lf 3178765) (lf 3178765))) (node (node (lf 153933305774088) (lf 9150395803058917769260) (lf 153933305774088) (lf 153933305774088)) (node (lf 69823350956091) (lf 9150566947541339553850) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 1130525562327777302) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 936857584882286662) (lf 3408193) (lf 3408193))) (node (node (lf 10773348923200854310916) (lf 6863008549512073887796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276696404162) (lf 1144019866924957760) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1957999) (lf 1130534359763107882) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 13959495760) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 1144039658134208519) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 1116991671688314932) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 9150566961834990714964) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105565) (lf 7305793433487435923464) (lf 2105565) (lf 2105565))) (node (node (lf 12013723795) (lf 9371846792941266337816) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 9371954895824997842998) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160135155924) (lf 1130480481410842632) (lf 123160135155924) (lf 123160135155924)) (node (lf 3424537) (lf 7674755343157132083220) (lf 3424537) (lf 3424537))) (node (node (lf 14698111123) (lf 7822284272944942678060) (lf 14698111123) (lf 14698111123)) (node (lf 12819325111) (lf 900825483691229248) (lf 12819325111) (lf 12819325111)) (node (lf 13134550210374361710628) (lf 1130534358689366042) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3375445) (lf 7231916401692590342182) (lf 3375445) (lf 3375445))) (node (node (lf 125906229436549) (lf 8264979113515059462196) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 9150539933640156676168) (lf 127008023060679) (lf 127008023060679)) (node (lf 974931) (lf 16443179112) (lf 974931) (lf 974931)) (lf 94563100622859))) (node (node (node (lf 13221666949) (lf 6862999526919656341528) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474381414416) (lf 864791189114060854) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14698602707) (lf 981902373625217110) (lf 14698602707) (lf 14698602707)) (node (lf 9445881521099734106334) (lf 101165808320524) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516071190661) (lf 8265105198911463276568) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 8265006138411358617658) (lf 12953526453) (lf 12953526453)) (node (lf 15101321435) (lf 137997836943368) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 108861718052886) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 1026915279751970860) (lf 1826971) (lf 1826971)) (node (lf 7121298999747529801888) (lf 105560230428736) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 138003608764510) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 108863462883376) (lf 3408225) (lf 3408225))) (node (node (lf 11208532105) (lf 900818886621462580) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 1026930673317609544) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056403) (lf 1130517868967493702) (lf 2056403) (lf 2056403)) (lf 102259682131975))) (node (node (node (lf 13490004101) (lf 8043600154838469885976) (lf 13490004101) (lf 13490004101)) (node (lf 12550856883) (lf 954863182198439990) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 9372062999808240975958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 7231799298206673846292) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044238822162438) (lf 9371972893730832941080) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015911211163) (lf 1116994970222952506) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 1130507970007253012) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506485) (lf 765703206855852070) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 8412697176895033917484) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 8412697187890150195264) (lf 15235342531) (lf 15235342531)) (node (lf 1621361843598311524) (lf 1130512369261789222) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3285391) (lf 7305793463174249873470) (lf 3285391) (lf 3285391))) (node (node (lf 58827831877675) (lf 1116991671688069172) (lf 58827831877675) (lf 58827831877675)) (node (lf 50033081278531) (lf 1026938369496236108) (lf 50033081278531) (lf 50033081278531)) (node (lf 8523800663) (lf 138003608305758) (lf 8523800663) (lf 8523800663)) (lf 1144019866924613643)))) (node (node (node (node (lf 286739) (lf 1035945568885194759) (lf 286739) (lf 286739)) (node (lf 3288702989) (lf 9371927873127721943092) (lf 3288702989) (lf 3288702989)) (node (lf 5436465223) (lf 136347495776332) (lf 5436465223) (lf 5436465223)) (node (lf 25233924200) (lf 10738532360) (lf 25233924200) (lf 25233924200))) (node (node (lf 5435957261) (lf 8486367048604578218008) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 963870382929657910) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 1144037459111002208) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 909828289731313684) (lf 3211535) (lf 3211535))) (node (node (lf 101715631349909) (lf 7822239236948668891180) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576148527) (lf 1008908578226700346) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 13959954512) (lf 3547567) (lf 3547567))) (node (node (lf 15369281699) (lf 7896026217641687826484) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276495052932) (lf 981894675969966152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291503) (lf 1130514568956166192) (lf 69826438291503) (lf 69826438291503)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 136347495776267) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 7379535399074901999670) (lf 3154468903) (lf 3154468903)) (node (lf 15034097864) (lf 9150593983432754987092) (lf 15034097864) (lf 15034097864)) (node (lf 1810621) (lf 108860778528776) (lf 1810621) (lf 1810621))) (node (node (lf 1220629) (lf 1035911484024651800) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 9371972910223507357750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 1130493675550572552) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 9932963860) (lf 3195163) (lf 3195163))) (node (node (lf 1812111373) (lf 8486367059599694495788) (lf 1812111373) (lf 1812111373)) (node (lf 1144019871287689398) (lf 8265042170506912530496) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1099004218327990436) (lf 138000521756720) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 1071957877524906022) (lf 3539285) (lf 3539285))) (node (node (lf 10846928735012479320070) (lf 9150422829054728552500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575462789314) (lf 8412679177889687191624) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 679987) (lf 1130512370872401982) (lf 679987) (lf 679987)) (lf 819754091852234763))) (node (node (node (lf 319495) (lf 7822230218754297856024) (lf 319495) (lf 319495)) (node (lf 1581233) (lf 8412580088802280210486) (lf 1581233) (lf 1581233)) (node (lf 14698569875) (lf 1008923971389489238) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 828752500785184780) (lf 17249067257) (lf 17249067257))) (node (node (lf 810731505810817156) (lf 9371909843336049639448) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711688377) (lf 9150449853951027707962) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 137999447851020) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309863) (lf 114359276273686) (lf 3309863) (lf 3309863))) (node (node (lf 999903581619568790) (lf 1144008871808434220) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 9445602264933327044768) (lf 8265096213702441074752) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 1130494776941264932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539297) (lf 104465953521726) (lf 3539297) (lf 3539297))) (node (node (lf 12416589989) (lf 8265042163909842763828) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 1117002666804592712) (lf 114912455614661) (lf 114912455614661)) (node (lf 1728691) (lf 1130534361642156102) (lf 1728691) (lf 1728691)) (lf 1026922976333217803))) (node (node (node (lf 221195) (lf 9150404799263056248856) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 1026920777310109750) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 9150593986731289870426) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 747685509006147604) (lf 3293443) (lf 3293443))) (node (node (lf 12282175639) (lf 1143997876692402200) (lf 12282175639) (lf 12282175639)) (node (lf 9224218816401005428890) (lf 954865382698156090) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345375905) (lf 134700107366420) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 11812470832) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 8412724198492798189612) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 9371927879724791709760) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 137999850209318) (lf 7449960491) (lf 7449960491)) (node (lf 3424627) (lf 122058542137406) (lf 3424627) (lf 3424627))) (node (node (lf 90068884478223274941366282) (lf 8412670159695316156468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 1144031961552699468) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986667575) (lf 5534689829625983565832) (lf 7986667575) (lf 7986667575)) (lf 1008916274136809483)))) (node (node (node (node (lf 1204357) (lf 1026940568519524363) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 9150593965840568942644) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 8265105231896812109908) (lf 6375989323) (lf 6375989323)) (node (lf 140754200461496) (lf 6494001586253917896712) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1204243) (lf 900803493458673688) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 8412697182392592056374) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675210) (lf 9371981942711529554020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 104463537258516) (lf 3326223) (lf 3326223))) (node (node (lf 828750302635278484) (lf 9371765739143089799212) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11732696719620923899950) (lf 1026922976736215098) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 7047258211) (lf 138001058578458) (lf 7047258211) (lf 7047258211)) (node (lf 3293511) (lf 765702103586127908) (lf 3293511) (lf 3293511))) (node (node (lf 11611185285) (lf 8486322028001467220020) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 109958276939848) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040730801) (lf 138000521297968) (lf 16040730801) (lf 16040730801)) (lf 864774695634010123))) (node (node (node (lf 9463472261) (lf 774702703892070424) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 8043618185729653817398) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 9150611997831264501844) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 7231790286609372577804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5704458261) (lf 8043735262827291246616) (lf 5704458261) (lf 5704458261)) (node (lf 12416639157) (lf 1116992771199942710) (lf 12416639157) (lf 12416639157)) (node (lf 52232909938767) (lf 138001058430984) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 10738647062) (lf 3375389) (lf 3375389))) (node (node (lf 156132396138508) (lf 900814488574951468) (lf 156132396138508) (lf 156132396138508)) (node (lf 175926223028272) (lf 9150485886046581620800) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616135) (lf 134703329050692) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 101166479114282) (lf 3359067) (lf 3359067))) (node (node (lf 88859811120685952352403462) (lf 7822284277342989189172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 8412697192288196706376) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 16845881406) (lf 2007267) (lf 2007267)) (lf 1026919677798285323))) (node (node (node (lf 40133852274697) (lf 8412526029114077249560) (lf 40133852274697) (lf 40133852274697)) (node (lf 3557187619) (lf 7822320307239519846454) (lf 3557187619) (lf 3557187619)) (node (lf 1531270608053633044) (lf 1026938369899003990) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105593) (lf 12349177868) (lf 2105593) (lf 2105593))) (node (node (lf 954862087049461892) (lf 9371927857734559154200) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 8412616119798322495546) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 1130500272888872972) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178801) (lf 855771900465889306) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454617) (lf 9150539918246993887276) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033730115) (lf 9150539929242110165056) (lf 5033730115) (lf 5033730115)) (node (lf 1071983720075411622) (lf 1130507971080994852) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178857) (lf 108864000032838) (lf 3178857) (lf 3178857))) (node (node (lf 828759099600830600) (lf 9150485879449511854132) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362699792580) (lf 1008922871206674508) (lf 114362699792580) (lf 114362699792580)) (node (lf 2007253) (lf 138002266128458) (lf 2007253) (lf 2007253)) (lf 1116994970222805003))) (node (node (node (lf 3020038157) (lf 7822257240352062128152) (lf 3020038157) (lf 3020038157)) (node (lf 169328347856916) (lf 1144014369366573110) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248573974) (lf 9150612001129799385178) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3514795) (lf 10738630676) (lf 3514795) (lf 3514795))) (node (node (lf 14429642899) (lf 7084360466799689891884) (lf 14429642899) (lf 14429642899)) (node (lf 12685107373) (lf 8412679170193105797178) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005126304) (lf 1130494776001740822) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440955) (lf 108864000491590) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 1026915280154820652) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 9371954901322555981888) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 1130507971483648042) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 13154189380) (lf 3408249) (lf 3408249))) (node (node (lf 102266125508770) (lf 9371900851529957670964) (lf 102266125508770) (lf 102266125508770)) (node (lf 1786059) (lf 1117012562409111628) (lf 1786059) (lf 1786059)) (node (lf 16712130743) (lf 81372987424776) (lf 16712130743) (lf 16712130743)) (lf 123151745384459)))) (node (node (node (node (lf 1597587) (lf 1144037459110920203) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 9150611980239078457396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 8265123246295321624660) (lf 7449862223) (lf 7449862223)) (node (lf 2105595) (lf 101164197412872) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 8265042148516679974936) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 9371927874227233570870) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956382669815962) (lf 1117019159479009382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 107762072190996) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 8486340038001930223660) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 9371981919621785370682) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258181) (lf 1130514567479771162) (lf 7047258181) (lf 7047258181)) (node (lf 3195211) (lf 104464611000356) (lf 3195211) (lf 3195211))) (node (node (lf 15369281669) (lf 7084387492795500675124) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 8265096218100487585864) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973613744) (lf 138002266783818) (lf 15973613744) (lf 15973613744)) (lf 810742494416699403))) (node (node (node (lf 10000375941) (lf 8412490000317058220056) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605713) (lf 837769593363054646) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 1144030862041235540) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884026638398) (lf 720658413146783756) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 46732801122309) (lf 954846691000483864) (lf 46732801122309) (lf 46732801122309)) (node (lf 136902151184567) (lf 864793388137316410) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357932669026390) (lf 1130514566271811592) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3522845) (lf 96767089967126) (lf 3522845) (lf 3522845))) (node (node (lf 1564833) (lf 954857684640301100) (lf 1564833) (lf 1564833)) (node (lf 106115557171377) (lf 981890277923455040) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 138002669240400) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 122057199960106) (lf 3277151) (lf 3277151))) (node (node (lf 127005875298467) (lf 8486367063997741006900) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 8412724213885960978504) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023651) (lf 16443277380) (lf 2023651) (lf 2023651)) (lf 100062672109575))) (node (node (node (lf 9740205143286557491204) (lf 9371756720948718764056) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282405043) (lf 8486403093894271664182) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 9150621006130030886998) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105537) (lf 891789699013197836) (lf 2105537) (lf 2105537))) (node (node (lf 47832447000599) (lf 9371954879332323426328) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814629402) (lf 1008908577555447866) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818512) (lf 1103472078591655956) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326257) (lf 101165405372442) (lf 3326257) (lf 3326257))) (node (node (lf 2885984291) (lf 963864885371519020) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 8486466149786613104704) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1130496976098770982) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342697) (lf 14899675230) (lf 3342697) (lf 3342697))) (node (node (lf 101166882275464) (lf 981883680853688372) (lf 101166882275464) (lf 101166882275464)) (node (lf 114362699776136) (lf 1117009263874179148) (lf 114362699776136) (lf 114362699776136)) (node (lf 8121147495) (lf 16443490398) (lf 8121147495) (lf 8121147495)) (lf 954868679756480523))) (node (node (node (lf 1155204) (lf 9150422813661565763608) (lf 1155204) (lf 1155204)) (node (lf 103916265447589) (lf 8486457137089800208438) (lf 103916265447589) (lf 103916265447589)) (node (lf 999917328870719638) (lf 1144034160576118874) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 828752501322055700) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 8043591158634331406380) (lf 1253401) (lf 1253401)) (node (lf 864795044787683500) (lf 8265123232001670463546) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6913040483) (lf 1130507970141470742) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 909831589071503422) (lf 3277119) (lf 3277119))) (node (node (lf 29140078338053) (lf 9150620983040286703660) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377215173) (lf 9371972915721065496640) (lf 125908377215173) (lf 125908377215173)) (node (lf 876589) (lf 1130517867088445482) (lf 876589) (lf 876589)) (node (lf 3506553) (lf 13288407110) (lf 3506553) (lf 3506553))) (node (node (lf 12483649698) (lf 963869283418030132) (lf 12483649698) (lf 12483649698)) (node (lf 5436448843) (lf 123152416637004) (lf 5436448843) (lf 5436448843)) (node (lf 16577781975) (lf 747685508200841224) (lf 16577781975) (lf 16577781975)) (lf 7114162187))))) (node (node (node (node (node (lf 286725) (lf 1144030862041055243) (lf 286725) (lf 286725)) (node (lf 3020251173) (lf 8486484157588052852788) (lf 3020251173) (lf 3020251173)) (node (lf 44535388872717) (lf 1144039658134208588) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161192) (lf 891800696276959240) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9961593105863934033926) (lf 8043645190834743672856) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 9002839869819446395028) (lf 8265105215404137693238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909840411) (lf 9371972933313251541088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 828759098391920660) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929301) (lf 9371756731943835041836) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356211759) (lf 9371927876426256826426) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 137998776467478) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 13288865862) (lf 3440961) (lf 3440961))) (node (node (lf 10773348927599370608644) (lf 7084369478396991160372) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 954873085387358340) (lf 9372062987713613070400) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826438324327) (lf 138001058758704) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 14899019870) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1409359877) (lf 1144039658134208523) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 1144013269855191092) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 9371927890719907987540) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105533) (lf 7674728314962298044424) (lf 2105533) (lf 2105533))) (node (node (lf 12013756563) (lf 954846689524023320) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 8486529194683838267446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1130485978969063432) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 111060607123476) (lf 3490073) (lf 3490073))) (node (node (lf 14698373275) (lf 8043645201829859950636) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866551) (lf 7822320312737077985344) (lf 140200551866551) (lf 140200551866551)) (node (lf 125909316706469) (lf 137999716450340) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 7453277330577507614758) (lf 3391829) (lf 3391829))) (node (node (lf 8412526040113556504708) (lf 8412553066105004310580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 9371900862525073948744) (lf 127008023044291) (lf 127008023044291)) (node (lf 974899) (lf 16845832296) (lf 974899) (lf 974899)) (lf 1026915279751708679))) (node (node (node (lf 13221798021) (lf 7084360455804573614104) (lf 13221798021) (lf 13221798021)) (node (lf 12953460909) (lf 7822284278442500816950) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 9150566962934502342742) (lf 14430134467) (lf 14430134467)) (node (lf 9445881521099734106302) (lf 855771899526365196) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117108257235077) (lf 8412679151501408124952) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622745) (lf 8412580091001303466042) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 1130534357481406472) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211559) (lf 8191246163922941165590) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 1035922479140929580) (lf 1564823) (lf 1564823)) (node (lf 9445602264933595545776) (lf 1116998268757835840) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 16442982504) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 11812012080) (lf 3440993) (lf 3440993))) (node (node (lf 12416589991) (lf 7822320306140008218676) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 9150611991234194735176) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056371) (lf 16443293766) (lf 2056371) (lf 2056371)) (lf 102259682131979))) (node (node (node (lf 13490135177) (lf 8412535036313332006936) (lf 13490135177) (lf 13490135177)) (node (lf 12282388643) (lf 963870381587398710) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653250196) (lf 8412724223781565628506) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 82473304375316) (lf 3227907) (lf 3227907))) (node (node (lf 10268893331) (lf 1035911484293300248) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 1144016568389828666) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025113761) (lf 1103489670777962516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522869) (lf 11141382182) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 981879283881033772) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 8486484164185122619456) (lf 14161633475) (lf 14161633475)) (node (lf 1621353597059760200) (lf 1130514568285077542) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3482023) (lf 107764890763326) (lf 3482023) (lf 3482023))) (node (node (lf 58827831894059) (lf 1144013269854945332) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 1035945568885194828) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800631) (lf 1130534363252768862) (lf 8523800631) (lf 8523800631)) (lf 954873077803057159)))) (node (node (node (node (lf 548883) (lf 117654858416135) (lf 548883) (lf 548883)) (node (lf 3020201997) (lf 8412724202890844700724) (lf 3020201997) (lf 3020201997)) (node (lf 6376005711) (lf 139646433312844) (lf 6376005711) (lf 6376005711)) (node (lf 140754200477940) (lf 87970057879560) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3288473609) (lf 864774698452910104) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 9150548930943806783542) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558295504352788506) (lf 9372063005305799114848) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 12349243412) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349897) (lf 8043600165833586163756) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705591) (lf 9150593969139103825978) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 114359947558992) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565667) (lf 8043600170231632674868) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276696404100) (lf 1008916274136842312) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17114718439) (lf 16443113520) (lf 17114718439) (lf 17114718439)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 6641602569237720039448) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 837769591349788726) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 9371954912317672259668) (lf 1728595) (lf 1728595)) (node (lf 1153058959936684220) (lf 114358336749576) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 3556941843) (lf 83569997873176) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651826838) (lf 1035927976967716918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001999) (lf 1130494775062216712) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 130851816718356) (lf 3244315) (lf 3244315))) (node (node (lf 156132396138508) (lf 864785693569187884) (lf 156132396138508) (lf 156132396138508)) (node (lf 1581121) (lf 8412616123096857378880) (lf 1581121) (lf 1581121)) (node (lf 134155788124324) (lf 16845832352) (lf 134155788124324) (lf 134155788124324)) (node (lf 3359063) (lf 11140923430) (lf 3359063) (lf 3359063))) (node (node (lf 10847144907794593103878) (lf 9371783757939645825076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126458200129735) (lf 963880278534307912) (lf 126458200129735) (lf 126458200129735)) (node (lf 1666396739890462770) (lf 1130514569895690302) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864790088797028363))) (node (node (node (lf 581639) (lf 7896017195049270280216) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 8486367065097252634678) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 2105599) (lf 738667311682322444) (lf 2105599) (lf 2105599))) (node (node (lf 954846693886673028) (lf 8265123213309972791320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136902151184537) (lf 9371810782835944980538) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967070935) (lf 1130493675819008012) (lf 14967070935) (lf 14967070935)) (node (lf 3195179) (lf 10067181590) (lf 3195179) (lf 3195179))) (node (node (lf 12953329817) (lf 8265096202707324796972) (lf 12953329817) (lf 12953329817)) (node (lf 9445602263833815416992) (lf 8412670166292385923136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 1130496975964553252) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 13154844740) (lf 3391845) (lf 3391845))) (node (node (lf 11879620745) (lf 8412616116499787612212) (lf 11879620745) (lf 11879620745)) (node (lf 110514274869385) (lf 1144024264971468872) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224480056518695862450) (lf 1130517869235929162) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102261695397895))) (node (node (node (lf 352267) (lf 9371765728147973521432) (lf 352267) (lf 352267)) (node (lf 6863008549520194945170) (lf 1035927976699068470) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248672326) (lf 9371954915616207143002) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 101165808386068) (lf 3318163) (lf 3318163))) (node (node (lf 14429659287) (lf 9372062965723380514840) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 9150539925943575281722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564942032) (lf 137998642249748) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522871) (lf 96767761514544) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 1008900881645305900) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 8412724209487914467392) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181459531) (lf 1130534359494672422) (lf 7181459531) (lf 7181459531)) (node (lf 3506547) (lf 12751536190) (lf 3506547) (lf 3506547))) (node (node (lf 90068884532267570048622602) (lf 8486457135990288580660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 1008926169741606988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114800375) (lf 720657313366704136) (lf 17114800375) (lf 17114800375)) (lf 1144024264971190279)))) (node (node (node (node (lf 1335429) (lf 119853881704459) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 9371954894725486215220) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8412679184486756958292) (lf 7449731147) (lf 7449731147)) (node (lf 2089211) (lf 828753600028393480) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 7822320290746845429784) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 8486484158687564480566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675162) (lf 1117018059967381604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 7305793440084505690132) (lf 3162391) (lf 3162391))) (node (node (lf 828746454143238280) (lf 837764093791649836) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732696719070832541742) (lf 9150611983537613340730) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 57731139264549) (lf 1130507970409906202) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342663) (lf 7231916400593078714404) (lf 3342663) (lf 3342663))) (node (node (lf 15369347237) (lf 819754095341912116) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 1117002666804346952) (lf 56630687883331) (lf 56630687883331)) (node (lf 17248690353) (lf 1130534360165761072) (lf 17248690353) (lf 17248690353)) (lf 1026904284635267083))) (node (node (node (lf 10000343173) (lf 7822194189957278826520) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 8264979114614571089974) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 9371972926716181774420) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640414) (lf 7453151215494289850380) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46732801155093) (lf 8265096191712208519192) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107974297) (lf 1144014369366818870) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451415) (lf 1130507969201946632) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391773) (lf 87970997403670) (lf 3391773) (lf 3391773))) (node (node (lf 19059081228) (lf 8412616112101741101100) (lf 19059081228) (lf 19059081228)) (node (lf 21475369008) (lf 9371846814931498893376) (lf 21475369008) (lf 21475369008)) (node (lf 61029942616103) (lf 138001863934020) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391835) (lf 104465013653546) (lf 3391835) (lf 3391835))) (node (node (lf 12282290339) (lf 8043645206227906461748) (lf 12282290339) (lf 12282290339)) (node (lf 57729259987013) (lf 8486484168583169130568) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007251) (lf 1130525565012131902) (lf 2007251) (lf 2007251)) (lf 1144013269854748683))) (node (node (node (lf 9739988966106397196292) (lf 8486313005409049673752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3557187603) (lf 8043681236124437119030) (lf 3557187603) (lf 3557187603)) (node (lf 1531270608053633044) (lf 9150611998930776129622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018081) (lf 101164465848332) (lf 17249018081) (lf 17249018081))) (node (node (lf 954862087250813060) (lf 8412724187497681911832) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638576115755) (lf 9150485882748046737466) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 1130525561656688652) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 891800697484918810) (lf 3211569) (lf 3211569))) (node (node (lf 123158188531864) (lf 8043744281021662281772) (lf 123158188531864) (lf 123158188531864)) (node (lf 5033746499) (lf 9371900858127027437632) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 1103492970386636836) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211625) (lf 1071965575314260038) (lf 3211625) (lf 3211625))) (node (node (lf 101166882275492) (lf 9371846808334429126708) (lf 101166882275492) (lf 101166882275492)) (node (lf 936859236700815496) (lf 1026937269984591948) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007221) (lf 1130534361910591562) (lf 2007221) (lf 2007221)) (lf 1144016568389681163))) (node (node (node (lf 5167751181) (lf 7896044216647034552344) (lf 5167751181) (lf 5167751181)) (node (lf 1387137825643986964) (lf 7896161326730020814902) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068487) (lf 9371972930014716657754) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 87970863185940) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 810742496027377708) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 8486466146488078221370) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564843680) (lf 1130496975025029142) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473723) (lf 1507488) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 9150611975841031946284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 8486529200181396406336) (lf 117111478853827) (lf 117111478853827)) (node (lf 13355938164155175485482) (lf 1130511270018580522) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424633) (lf 111063962566726) (lf 3424633) (lf 3424633))) (node (node (lf 11544125602) (lf 8043744285419708792884) (lf 11544125602) (lf 11544125602)) (node (lf 14631395522) (lf 1144034160575987788) (lf 14631395522) (lf 14631395522)) (node (lf 17114783975) (lf 8191020976244990836744) (lf 17114783975) (lf 17114783975)) (lf 125351037075463)))) (node (node (node (node (lf 1597603) (lf 1035953265466703879) (lf 1597603) (lf 1597603)) (node (lf 846773498580123788) (lf 9371972909123995729972) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 8412697198885266473044) (lf 1712209) (lf 1712209)) (node (lf 2056413) (lf 7231979435594699227144) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 8412616101106624823320) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 8412724203990356328502) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 1144040757645885542) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 8191237155624174780436) (lf 3293463) (lf 3293463))) (node (node (lf 6107389979) (lf 837764095804915756) (lf 6107389979) (lf 6107389979)) (node (lf 12953575607) (lf 1116994970223198266) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1130517866014703642) (lf 7047258149) (lf 7047258149)) (node (lf 3178833) (lf 8781532974780047196196) (lf 3178833) (lf 3178833))) (node (node (lf 99517413499013) (lf 7379535397975390371892) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 8412670170690432434248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140753461969072) (lf 2007224) (lf 140753461969072) (lf 140753461969072)) (lf 819749693805658123))) (node (node (node (lf 11074117765) (lf 774702705905336344) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681342992) (lf 9150422830154240180278) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 9372062998708729348180) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388959) (lf 82472767504396) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 99516071190675) (lf 9150539907251877609496) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 7822284280641524072506) (lf 12416639129) (lf 12416639129)) (node (lf 12913288357382577635406) (lf 16442785800) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3178789) (lf 12349259798) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 963864884029259820) (lf 1826977) (lf 1826977)) (node (lf 106115557171361) (lf 1008911876090331200) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118798918) (lf 2007200) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 11409358890) (lf 3318163) (lf 3318163))) (node (node (lf 126456052375714) (lf 864790091615698996) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729259986953) (lf 8486511190180933402696) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023635) (lf 1130525565414785092) (lf 2023635) (lf 2023635)) (lf 100062672109579))) (node (node (node (lf 9740205143287027277830) (lf 6863008534118911098904) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12550840499) (lf 900819988146356278) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269653364932) (lf 9371981935014948159574) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248821441) (lf 122055186694156) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632912558071889926) (lf 8486529178191163850776) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1414164371814563866) (lf 1026922976333365306) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556818512) (lf 1103478675661520916) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375413) (lf 104463939911706) (lf 3375413) (lf 3375413))) (node (node (lf 6644080675) (lf 9150548925446248644652) (lf 6644080675) (lf 6644080675)) (node (lf 15235326147) (lf 963875880487796800) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 1130500274633703462) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441003) (lf 1507432) (lf 3441003) (lf 3441003))) (node (node (lf 101166882259080) (lf 1008905279020564532) (lf 101166882259080) (lf 101166882259080)) (node (lf 1663051) (lf 1144030862041055308) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 16846143582) (lf 8121147479) (lf 8121147479)) (lf 981890277923356683))) (node (node (node (lf 11543879812) (lf 9371783742546483036184) (lf 11543879812) (lf 11543879812)) (node (lf 101716973625493) (lf 954863183674900534) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 9372063002007264231514) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 90169885884436) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 8264952087519248678956) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 8412697184591615311930) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1130512368188047382) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 12751994942) (lf 3309887) (lf 3309887))) (node (node (lf 55528894341157) (lf 1116987273641803820) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 1035933474525855808) (lf 117111478853765) (lf 117111478853765)) (node (lf 827469) (lf 16845717546) (lf 827469) (lf 827469)) (node (lf 3539321) (lf 122059347443786) (lf 3539321) (lf 3539321))) (node (node (lf 1417261) (lf 9150548929844295155764) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1144037459110920268) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 792721504474628104) (lf 16577781943) (lf 16577781943)) (lf 136347495530507))))) (node (node (node (node (node (lf 548869) (lf 1026938369496236039) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 981883681927544884) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 126450951569484) (lf 5436448781) (lf 5436448781)) (node (lf 206716307161192) (lf 909815094786473992) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1140957193) (lf 8265006119719660945432) (lf 1140957193) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 8412679167994082541622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275530) (lf 9371981940512506298464) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244301) (lf 96766955749396) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 6863008545114027376684) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 8412724206189379584058) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 1130534358420930582) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 108862389420102) (lf 3506497) (lf 3506497))) (node (node (lf 11611185315) (lf 819754093328646196) (lf 11611185315) (lf 11611185315)) (node (lf 1026930679425286276) (lf 954873077803089992) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324303) (lf 1130507971886301232) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 130856782774366) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 126450951569419) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 9372062981116543303732) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 8412724220483030745172) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007261) (lf 107761266884616) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 963853888912982040) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1026920777712959542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 1130488177992351752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522841) (lf 114359142055956) (lf 3522841) (lf 3522841))) (node (node (lf 120409073868947) (lf 8265006130714777223212) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 7896107289032050409536) (lf 17114325179) (lf 17114325179)) (node (lf 134155788370116) (lf 137999850668070) (lf 134155788370116) (lf 134155788370116)) (node (lf 3424597) (lf 855785095410728998) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 8486340042399976734772) (lf 1368103) (lf 1368103)) (node (lf 117661167575234) (lf 8043744296414825070664) (lf 117661167575234) (lf 117661167575234)) (node (lf 811091) (lf 138004682702958) (lf 811091) (lf 811091)) (lf 1026915279751708683))) (node (node (node (lf 73735) (lf 7379508360984463310872) (lf 73735) (lf 73735)) (node (lf 1450157) (lf 8043645207327418089526) (lf 1450157) (lf 1450157)) (node (lf 14430134419) (lf 9371927891819419615318) (lf 14430134419) (lf 14430134419)) (node (lf 9445881521099733975230) (lf 891800696545394700) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117110136316053) (lf 8486466127796380549144) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 8486367067296275890234) (lf 16711622837) (lf 16711622837)) (node (lf 15101321431) (lf 1130485979237498892) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 8191264178321450680342) (lf 3227943) (lf 3227943))) (node (node (lf 1826967) (lf 94565114150956) (lf 1826967) (lf 1826967)) (node (lf 9445602264933595545760) (lf 1144019866924712000) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941383) (lf 16845635688) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 891817192172601406) (lf 3490145) (lf 3490145))) (node (node (lf 11879637129) (lf 7896107282434980642868) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530700077023300) (lf 9371972920119112007752) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1859795) (lf 1130525565549002822) (lf 1859795) (lf 1859795)) (lf 981886979388424203))) (node (node (node (lf 109961364447364) (lf 8486322012608304431128) (lf 109961364447364) (lf 109961364447364)) (node (lf 12282388627) (lf 981884780365316150) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8486511200076538052698) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 828747003763834900) (lf 3252619) (lf 3252619))) (node (node (lf 100615582834835) (lf 9371981900930087698456) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227824150620029082) (lf 8412670162993851039802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490593) (lf 16442884116) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359031) (lf 91270203375654) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 981890278997311552) (lf 15235375299) (lf 15235375299)) (node (lf 1621361843598311496) (lf 16443031590) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3359091) (lf 882809987549134910) (lf 3359091) (lf 3359091))) (node (node (lf 58827831861283) (lf 8043735278220454035508) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 117654858416204) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798679) (lf 138004682096744) (lf 7986798679) (lf 7986798679)) (lf 954873077803057163)))) (node (node (node (node (lf 548899) (lf 117654858416139) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 8486511179185817124916) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1144050653250650188) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284664) (lf 7231862342004387381256) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5435957257) (lf 9150449835259330035736) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 9371909859828724056118) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439179) (lf 1035953265735155812) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260687) (lf 999900282278887444) (lf 3260687) (lf 3260687))) (node (node (lf 6789122479188201341064) (lf 8412535047308448284716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705583) (lf 9371954898024021098554) (lf 69823216705583) (lf 69823216705583)) (node (lf 1035953273856082082) (lf 1130496975293464602) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 1310824) (lf 3227975) (lf 3227975))) (node (node (lf 125906229436579) (lf 8264961099116549947444) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1026930672914759752) (lf 1630279) (lf 1630279)) (node (lf 17047609574) (lf 16845766704) (lf 17047609574) (lf 17047609574)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 6862963498122637312024) (lf 2483200005) (lf 2483200005)) (node (lf 7449468971) (lf 7822257256844736544822) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 8486529211176512684116) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 122054918258696) (lf 2089087) (lf 2089087))) (node (node (lf 46732801122323) (lf 1116976278525280280) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 9150620988537844842550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 1130496974085505032) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 792721505414152214) (lf 3277083) (lf 3277083))) (node (node (lf 19059130388) (lf 9150449846254446313516) (lf 19059130388) (lf 19059130388)) (node (lf 175926223028272) (lf 8486403099391829803072) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 134702926397502) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 792726999885283370) (lf 3424599) (lf 3424599))) (node (node (lf 10847144912192639614982) (lf 7379562419573154644020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126458200121538) (lf 9371909869724328706120) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023669) (lf 1130517868430622782) (lf 2023669) (lf 2023669)) (lf 981883680853491719))) (node (node (node (lf 1122313) (lf 8043591147639215128600) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 864791191127326774) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647172) (lf 9371954913417183887446) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249067233) (lf 765688909446594572) (lf 17249067233) (lf 17249067233))) (node (node (lf 954862087250813074) (lf 8412697165899917639704) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622809) (lf 900822185156345914) (lf 16711622809) (lf 16711622809)) (node (lf 17114587355) (lf 1130494775330652172) (lf 17114587355) (lf 17114587355)) (node (lf 3244331) (lf 130851950936086) (lf 3244331) (lf 3244331))) (node (node (lf 15100813465) (lf 8412670155297269645356) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 8486457142587358347328) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846534) (lf 1130500274499485732) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359079) (lf 107764488405060) (lf 3359079) (lf 3359079))) (node (node (lf 12416491657) (lf 8486403092794760036404) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 9372062992111659581512) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040053) (lf 16845979722) (lf 2040053) (lf 2040053)) (lf 102261695397899))) (node (node (node (lf 614411) (lf 7084387477402337886232) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 100062672289846) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 8486529214475047567450) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 855771900063236116) (lf 3350935) (lf 3350935))) (node (node (lf 118209782161559) (lf 6715425585324827770924) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559227) (lf 9371900854828492554298) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714698912) (lf 1130488178931875862) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359035) (lf 104465953980478) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 9371954890327439704108) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 8486511185782886891584) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459499) (lf 1130500274902138922) (lf 7181459499) (lf 7181459499)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619))) (node (node (lf 90068884532267569981440010) (lf 954862084163272756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14631395522) (lf 1026940568519524428) (lf 14631395522) (lf 14631395522)) (node (lf 16712130791) (lf 6124985639985762959368) (lf 16712130791) (lf 16712130791)) (lf 1144024264971190283)))) (node (node (node (node (lf 1597573) (lf 1144034160575987723) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 8486529193584326639668) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 963886875604074580) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 7453232278088559411208) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 7896107267041817853976) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 981884781439172662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029609626) (lf 1144039658134257764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 7453367392674450538516) (lf 3211543) (lf 3211543))) (node (node (lf 828750302635278472) (lf 8043618180232095678508) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115691405495) (lf 9371972912422530613306) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778806309) (lf 1130511268944838682) (lf 6778806309) (lf 6778806309)) (node (lf 3457353) (lf 792723701350400036) (lf 3457353) (lf 3457353))) (node (node (lf 12148056197) (lf 9150404814656219037748) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 1144024264971223112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17181819088) (lf 138001461477438) (lf 17181819088) (lf 17181819088)) (lf 83569997447179))) (node (node (node (lf 11074084997) (lf 7895981166252251250712) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 8412553067204515938358) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 9371981933915436531796) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640382) (lf 7674512144379207122956) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3556941829) (lf 8412670144302153367576) (lf 3556941829) (lf 3556941829)) (node (lf 136901614297269) (lf 9372062982216054931510) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451407) (lf 1130511267736879112) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 90170020102166) (lf 3440925) (lf 3440925))) (node (node (lf 1319067) (lf 900814490588217388) (lf 1319067) (lf 1319067)) (node (lf 106115691389105) (lf 954868679756578880) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 138001998151750) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 108863060230186) (lf 3440987) (lf 3440987))) (node (node (lf 15503515811) (lf 8265006135112823734324) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 138001460822078) (lf 2007219) (lf 2007219)) (lf 837769590141796363))) (node (node (node (lf 79791760533807327459983364) (lf 810731502924365848) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959873587) (lf 8265042165009354391606) (lf 3959873587) (lf 3959873587)) (node (lf 186922681532436) (lf 9371972927815693402198) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249018049) (lf 104463000387596) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 8486511163792654336024) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 9371846811632964010042) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 1103464382010146836) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244337) (lf 10738679834) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 8265105209906579554348) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8043744292016778559552) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 1130525563267301412) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3228009) (lf 13557497930) (lf 3228009) (lf 3228009))) (node (node (lf 96768164659336) (lf 954862082686812212) (lf 96768164659336) (lf 96768164659336)) (node (lf 110514207752328) (lf 1035944469373550668) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023543) (lf 1130525566220091472) (lf 2023543) (lf 2023543)) (lf 105558217064459))) (node (node (node (lf 81000834017446539126980612) (lf 8412553050711841521688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 169328347742228) (lf 8043735279319965663286) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976533143) (lf 9371981937213971415130) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 6272631656766815633428) (lf 3383707) (lf 3383707))) (node (node (lf 14429905047) (lf 7822230229749414133804) (lf 14429905047) (lf 14429905047)) (node (lf 12953559213) (lf 963872581952913466) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214430625952) (lf 1130500273559961622) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3506491) (lf 12349341800) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 9371972904725949218860) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 1026926275271098432) (lf 125907571876035) (lf 125907571876035)) (node (lf 876645) (lf 1130512369530224682) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 114362497499206) (lf 3449251) (lf 3449251))) (node (node (lf 12483657899) (lf 8265105214304626065460) (lf 12483657899) (lf 12483657899)) (node (lf 14631395522) (lf 1026943867054456908) (lf 14631395522) (lf 14631395522)) (node (lf 17114783959) (lf 720658412878348296) (lf 17114783959) (lf 17114783959)) (lf 125351037075467)))) (node (node (node (node (lf 106663500726404) (lf 125351439925255) (lf 106663500726404) (lf 106663500726404)) (node (lf 846771849111306380) (lf 1035926877456089140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 8486484175180238897236) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056381) (lf 7305766411889671651336) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 8486403077401597247512) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8486511180285328752694) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 9372063008604333998182) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 882786897804951572) (lf 3326231) (lf 3326231))) (node (node (lf 10404369013426299748362) (lf 9371783753541599313964) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140200686117047) (lf 1144016568390074426) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731139018789) (lf 1130525562596212762) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 108862657576996) (lf 3244369) (lf 3244369))) (node (node (lf 125906229502117) (lf 7822257255745224917044) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497987) (lf 8486457146985404858440) (lf 118210990497987) (lf 118210990497987)) (node (lf 17181573296) (lf 2056376) (lf 17181573296) (lf 17181573296)) (lf 837764092583575559))) (node (node (node (lf 13221601413) (lf 9150359763266782461976) (lf 13221601413) (lf 13221601413)) (node (lf 1369121227842879504) (lf 9371783759039157452854) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 8412697199984778100822) (lf 14295916739) (lf 14295916739)) (node (lf 140204310388927) (lf 747685508469276684) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 117108257235091) (lf 9371900836136794882072) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622839) (lf 7896071256936496496698) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 16845438984) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 104463671476246) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 981879282807177260) (lf 1269911) (lf 1269911)) (node (lf 106115288670369) (lf 1026926274868248640) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214755541699262988326) (lf 2056352) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342687) (lf 130853293113386) (lf 3342687) (lf 3342687))) (node (node (lf 11879637157) (lf 9150449850652492824628) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874309) (lf 1008916274808094792) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023603) (lf 1130534361507938372) (lf 2023603) (lf 2023603)) (lf 1144014369366392843))) (node (node (node (lf 10268778629) (lf 7084369463003828371480) (lf 10268778629) (lf 10268778629)) (node (lf 12148170915) (lf 9150485880549023481910) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364884) (lf 1117010363385987158) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162371) (lf 9396092940) (lf 3162371) (lf 3162371))) (node (node (lf 10256777027746147745798) (lf 1026904285038542872) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1414162721943142426) (lf 1035930175722324026) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 23623114832) (lf 134702523645972) (lf 23623114832) (lf 23623114832)) (node (lf 3391797) (lf 122056126218266) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 9371909854331165917228) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 9371909865326282195008) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 138001058676774) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457387) (lf 15973417070) (lf 3457387) (lf 3457387))) (node (node (lf 1400875) (lf 1026919677798481972) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 981902372551442508) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147447) (lf 2007144) (lf 8121147447) (lf 8121147447)) (lf 1035933474257108999))) (node (node (node (lf 1409165) (lf 7379562404179991855128) (lf 1409165) (lf 1409165)) (node (lf 103915996881045) (lf 9150539923744552026166) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 8486529217773582450784) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 6494019607249497178132) (lf 3293449) (lf 3293449))) (node (node (lf 153933305790484) (lf 8412526040109193527340) (lf 153933305790484) (lf 153933305790484)) (node (lf 35738356244535) (lf 8486484160886587736122) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 1130514567211335702) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 891820489096872004) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275589) (lf 1144008871808679980) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 9371981922920320254016) (lf 125907571875973) (lf 125907571875973)) (node (lf 827437) (lf 1130525563669954602) (lf 827437) (lf 827437)) (node (lf 3187075) (lf 130855440597066) (lf 3187075) (lf 3187075))) (node (node (lf 26941055131685) (lf 9371909858729212428340) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1035953265466703948) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 101165808287752) (lf 16577650871) (lf 16577650871)) (lf 139646433067015))))))
set_option maxRecDepth 524288 in
private def p31561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c216ac13f05aa0bf430f85c50b72186c874830321d643dc0e081cb055e43c452750f7827e187c2e285b90c3643da875c13f0c3e17142dc861b21d643de1548a4f21eb092c1a250eb8b8a43ac1598fcd149d43ae09f90e90b6217048758995149e0b2c55985d921de43ce0be8529154d43c609b8348a1df09c4876c6e50e161df430450eb8b62170415c85290afe2dda874c5b10b8a17042dc8615156a0aa415781c10a5215fc64b50e783a2073c68881ff1a15439686d8d1521c704dc69850e18c2e186486e50df8c2e18640128ce321bb027409450db8282436609d8d08a1af0ae41618994a1ab095c18682da8f0b1e1c3c2903ea1a7343c2b98d1a9f5f3ebc653505392ce12d44ae4fc79f8e08dc30f86150c36186482990b90655414e7e390530b8a16e4868c1450555433e2e085b90c2a43162aa858ea0a708dc843861f0c36414c85cc13b0699414e30a8619065606e48294fc7a0ce08dc30a8fc7210e04ec0a281410292163c8448d270392152c67890bb009234a46a18d370446105c84950a9882e104c8624fc7a172433c864813b034e419c2e085b90c2a3f1c04480910b1e332c69d90a90aa9433e864813b20ce42ec7e3c225034e012c2e085b90c2a05242c781410aaa42241c78fc7212643342098d7e9f8f089402586150b1e14bc7e3909ca19308dc84350bf84a242fa666d0c9199a3342866c6171af23f3c6bb50cb8ede1b1a864c20704023532863c76f0cf943166b28fcf1ac5430e02480850db2038a860c0850d12198633086d3048142fe138901105b542f63c386ee9b9314d429d8dc8a177023465450b98c32185416482bd0655423681d86068d0b1a14846823e999b07fc6664109806a042285bd03d0c0d42d66b2853b1b8142ce3c08684a163185c6868d1b0a763f3c68c50af9ac614cc6b550ad8d120212855c229212542a601983cf00cd429e344877f0d05429601980788cdf1c54042866f0d25422e34680848ccf0214344868d0cc2199c33c870f21160162851c08507321a343b7870ea14319b411f509f82ae07ea84ec15f0359426e30b83f2a1330d54235839ca12f185c20a84191b163f3c6c450958ae60d5424283eca127021434486610da608fa848cfcf1b8d423e68c8fcf1a35000e02a800301b942363c086d48d331dbc34c46d98d321dbc346466d8cda1b62845c00707314226035806d1a1d1a563bf86948d5f1d8c35750878c361662842c6192101420e10c908182d607ea83fc6190c2a0cdc14f832aa0d741ac3615061a0ba416c830507d8efe1b0a83dc7810d5541e630f861920ef0874110907582ca07ea839c77f0e1941c601e80788d931a6c3b186c8a0df037402a906d8d2a41ae3bf8678a0d3092c1a650678c3207da832cfcf0905418e36580850cda1a42830c13d1bc9417e0af81aaa0bb08f404286d30efe1a2282dc617082e104c82ccdcb1f9e375282bcf990c0941562e085b9037215427cec5d91f39414e30a858ea0a3163c2cc46ed8c9a163432246758cea1bb2808d0110ddd05b60b6816f0b99413e2f69004a09b1144825c7290c1219ce339877aa06f40dc3c2501784961cce32d859e8cef405c33b86ef0e66412616d85ab0911411e07782aaa08b176c2af8604a087047409750418e52094433986e304e540fe2ec86389ff73fec377503d84e640ee3b986df8f061b7a81cc7730c1140be2ea902e8e5b1cb481bc6770ee2182281ac6610e3a1092819c42f08a140c62f3839308d940be12d8282a05b194c815c5f31ff10aee2f985cf0cae0aec308460f8b9e194c30750298b9e194c30650278b5609ca812c5d90c11408e0b3801ea04319dc380501f89b210bc3a2872708a140763a386730e0e0cc280dc5e50c71406633b90178e020cc280ac7010dcf1e1c37346e18e4a1e0c3a146718dc20cc43388704a0271e14808c7870db9403e20e8596a01b093c139500b80ca0f62804c0db0529401e2f890058cae173c16586108ed71dac2d650038d6e1c9e3bb8726a0031ccc3c386b28d4b19cc3524fff8e721d2437b4ffd8f0e1cca7fdc7870ee13fe62e7860c9fef19c437582949feb1e1c39642e98c320b9c174826903e93fce7f685cc9fe31adc7f7c7770dc13fb600c801b0a1d3fae0b981f49fd317ac06d846e9fcf16ec2d986550c193f9626b8fe38eea1ddc3a245278ba2149a7f0c5e5060e0a4a7efc42f089d3f76009801b07093f6e7e28fd982ca07d27ebc31b05cd3f5613c8fd3813e032a7e8c2f705de24527e7c35f07ed3f362ea82c305ea0a02082c1051f97026c0654fc99c5a0ee471546138caa184a7e3c23f0d861dfc36942eb8c320bcc1754fc58c320baa7e1c2f70c59042608480669f831c447dfc7630d3505a6178825d0501059e0b381690b993ef630685ef0be20eba7ddc5bb0b8e11f27dcc6570c253ede25584da9f6b04f47d7492f925e0bcc5654fb38b9e184a7d8c5cf0bda1842240c6150c322c7a23dc4810b7a11ea275c4eb09d218b27d7ccbb090a33027d6c5d5033214b27d5c47d08f617ec7d4c3cb1f4f0d5c1d44fa5879e0ea27d1c3d100cd3e861e783a69f3f068c0c7801e83e705ac0f9474d8f061d327cec6071f3718dc7ccc7711f2f1e1c3c24f958bba18227c9c5df0c113e4621f8441003d3e3e30485a504e13e3612b82ff05b13e2e0b581bc9f1310841e3c393078d) (ReplayFast.packedGroup 6 0x152c88d8dc0a17704dc0a08d31210a04dc85d8d28a21b08d46c150bba21a1c3c3b7868d026e011c027806d045a34b404290bb038a34aa88dc3f7003604a2886d10d224604dc02386171a723f3c1fb8d471a6e0d3c23583bd072d4436842811b03c204dc88685731a51443689181370c2a35242c780470a5e42642a58d36a1d30edc1cc4a57826e04fc6788137009e295c87490bb1a5543a688d8137027e185c30c90e90462000c88690dd19b1427e30c905f035641be84f8d288007011c001873d0d9606ac005800520dd295e09b814314ae350a001c0470cfe1a740014a858836416a52bd0e9223604fc0a085c50b72069c157811b03c204dc8968a57048e185430c8a3f20ce244c0f18d2894af446c09f81410b8a16e40d382af026e050c30e85c10c2a186c31984b5095635242c785931a8e155469d84f3078a2a141d18a56a25b43a488d813f028217142dc81a7055e185c895824b148d44ae30b86150c322a6c1818a32a25334e47e78d36a24f021418986fb8d1e1d8c37d51259a52443c692511ba236448e09b9121827e33c288fc211198d447630b8413082e33fc7e78cfca23704dc0a0828f1a611b4634881e90e7a1b4283ac145054d353e30c8d4f20ea35ba88cd1191a45443e0b2910ea2330b5c6c1511787ee362a88ac69307361c5637f87148423186410881f6a14f429c04251139ade0b5c6c35111a20a0cd2887c619041e07e2886c0fd19e1442e8638686a21310cc2538488a20f129c64246f18f061bc210ac21520e144163ba8704a20743fc42b80b313dd43fe05880b9117543f636880110e7a19aa87bc431209919ce3398728a1c73f8c26c50df8c2a186419b832aa1b7176430350198f121cd63c187348ddf406437747758eee1dd2810c7310e921e32392c7830e491f36128827283c307843e690db21be408487150eb83f635ca810c13f0c3e186c81090eb21e243ea875c61f0b8a16e415782a9210a070415c821921ed408630f85c50b720cb487b90e7055e0aa48429020a1cf0cb430c90eb21ce120287dc61921f943de30a8619123a25fc181892ca1bf436c68a87cd03c2187c30d90f71a1a437c1a28349057243ea87bcd150c3e185430d8619210a43dc87f891d12fe0c0c496910185720d1287fc61f21fd43de68a861f21ee43fe10c81c11a2543f68758ac8a1ef185430c90f7123943ee30b8615027204f40a88cef1a3e0a3c55a8a9709562a8287cc04b0c32417c0d5909f1a1d437e86d90fd1a1a34542e285b90c3233bc157828f21d628ea86cc6c7035540860e082188f9b07843e6814103c243643e6c247204234543e6861512fe0c0c125892ca0431f342e285b90c2a04fc86f81c5055e4084875824521ef25fc1868910a1d7185487582ff061a2e0a875c615156a0c0c52750218b8216c486f81cb0a5204fc2e285b9038a0abc6a98db721d6408428e8aa6a0431f3411b825720420b6a875c24b048e24b2810c32f20421bba86fc13f0f9a17142dc86150552437c122897f21d6244286fc5c50b720aa43e6861521be293c5c190eb861a365a86fc5c50b720aa43e686151b2e0c0c17f8ab48f9b1864123891c83c307840a090d903c31f340f084810b6217142e0861921be345468981cb1a1614a4589817d13523f341598ac921cf0c1c51d50df890217142dc8619027e437c1548a3b049643dc56450df827e12042e285b90c3207141578a3b21be092c56450df860e43a23e6c1e1090216c42e285c10b72186486d90e7027e43e43e68d8721be2b241838a3b055e0acc0e089a91a9e14a40be8b12a1bf187c30d90f08f9b186430f861b0f9a43c45644ce3a07609c23e6d0f9027e12042e285b90c2a186c30c87cd060e28ec15781b920a11f3611d823903fa419c09f86190f9e1f3467d8d7321d607fc6b08d5302be073c87081ef196a338c36790df01fa1dbc33e8054a1f304fc240861f0b8a16e430d8619068a0aa45648a3b21ef0c1c6cb50e79a26344486d8d15044e18640f087cf0f9a12040fe81f71a1e07fc8738d0b194e07040468d0d02be07bc36786cd0ede1e0436386d520be0c1c12050f38bc612bc31c42d584a209c20f0c1e121d20b52875c1c1038a354c0ff8d86a1d3050487150e59b5a10546dc50d782ca07e216ac1e121b234520f0c1fd0c2a18640f090d7061a0bfc5c182d50c2a0bf40fe85c50c3243ac7e68a2503ee16c42e0861521f2353286bc1e121ca1bbc3c386dd03fa186487b90e90606435c0fb8d70a1d3078417e90e9027e43ea86bc5b10b82435c15c82b3137a09c40bb85292201435e2d885c1149e435c138817721e543de0f082fd0b8a16e487b50e58b8a16e487282fd03c20b7c12b90f784a243ec09f90e9060643fc87b81c121ae0abc52750ff8b8a16e487f90d71f9a0aa44ca50ff8c3e16c42e289bd149e0acc14050fb83fa186416ac1f71a1d07860f082d521f643fc18191031a26439c0e081cb194e34346888047011a417c330c6610d85440e6858d130b6217042949101149e2a9c0be90d6a2030ae415989bd02fa2dda87fc2fd21d243f609c8d08a1f70b5417e861f0c2a186c18682ff170643ec68981c1039634341a4828f027233ba87dc5b10b8a170430a8d0b1f9a289487cc17d0a52325a16ac2fd0c3e185430d82d5061a0bfc5c1813704960d22875c61f0c3643d430f861b0396)) (q (ReplayFast.packedGroup 6 0x40a2824114ae185c3308d691b6a347c3698d7f05ae34d420a84191a9b42446e84d358da635fc0af8a571a3e01ac0238617010a1a2c34687810ede1b3438781ef0ae637447e783f71b8e0d3c1ac853b19ef43a46de46d394ae347c03580470c2e18640fd801d02ae05941fb8d571ba2009c20a8a31010a14bc29d86891b8e1dfc6a646618d22000409c8047083634d43308d4f00d60214346876f0e1e33dc69386d30272186483746d38836011c03580850d1a1dbc36386890efe1b4c30d861f028a04e41a481ab051641743198d751a721214832505d8c3235cc6c381f703fa08fa6bac06b0836185c30a8b6b218235c62428d8a9a9f000409c8a571a111986000813914ae19846844d3588361a4452b80470c2e34d40f08d0d1a9e422468790d3010a15cc7e783f70d1a42c468c834f06b21dbc68b870f21d1353e52b80470c3207ec108801d02ae33240348023010a28c4344852f0a761dfc68c8d4d8cf244fa69ac41b0d22000409c8145008e186403580850d121a34347877f0ede1d8c33c870f0d8e1cec3308cf71a4e34c469c8d29224a18cc24281fb226612f400c909f01f6119c14580f89a43185c30a8d731af218cc2428c7699ef011c30b861907ba0fdc00e834f06b207ec6ba8d5b19ee4332330c41b0d22011c03580850d1a1dbc387868b0f021c6c36680010272051430b86611f9e0fdc1a78359008e349c69b8d3519ef14ec874466180d6106c67b8d6121d636b424285730cc133de30a86190c660b5c2b58b1e842b185c30c82151a6133be2b98b008d23000409c81450482295c30b8619011a021c6848d311a8635246958ccb0422426c69482159a720b5c2b9848516010006120800114ae011c30c8cef19e6340c0358215223a1a4467a81fb003a348468382331a9a28c40468087223e33da6a6c5b90b8614bc29d8cfd08fa0eba690c00114ae33bc1208d030c321a4467a8cf303ee447410a806b008e18542c7852f157e28c4112824719ed28c683181ac8d2300041208d03223a33cc10a8a5719de01ac0238615045628c4683858f0a5e06b4365873d0d22021455fc08d011e33dc2c98d00946300041208d0314ae33bc30b8615213633fc242857318f618cc67d813b19e119860f5858107d509060008147027a33c210ac61902ae057c0fd8cf4800317142dc80d7157e28c489c82fd051e0abc00082411a42021c86c828f05fa035c52b814b0cc2025c1478231008e186485482d71a7e06ac0ab815903f6353c6a6821519a134fe30b86cb0d8e1cf43b7869d0df2038c18984af096a333c0a88a909a430a3c000809700d608c417e80d714ae011c86c814b0cc235c40ac81ab0d961b1c39e876f0d221a7437c808501c612e418946fb8c2e105420c91288cc30bf452b8619029636846c8833f199e04745144241957e28c489c828f01ae17142dc82fd055e00041188047011a090433090d91bca01ac11886170c2a186437d8d7f05ae28cc51f912b14751bee30b861903f607dc00e81fd07ee417420a8dd08cc3011c118828f011a0904000806b14ae34fc85486610c66106c89346c38df60212330c61920c244640fe81f6848318542c7852f0cc206c2000c23114ae42ec87c86cb0d861b1c39e877f0ede1a4433f86d30df20c4c3198d230002344404682408003295c02385931a3a3484047840d078a021400080589ae342a416b8d4f1ae20cfc08e8cce9ae335c48878d50a153185c30c90a9146543061198047011a43028a1c1fb1a51450609e81491a6128c65189139a27236ca89fc3a9076201623b4c7830ed216b289ec2250456361c6b9913b848e07da89cc13b1a7d44de6da813b1a8528c655f80d70b8a16e417e82af146243646ee512b8c2e44ac0d886cb0e7a1a4404283e50b0e37446f28fcf219d44ae30a852f0b0a163c6f250d9827a34fa85dcd1f027a3422518d0e7051e44ac11880d70b7218642e184a5217643641818a30a1b3295c02386150f7e436423584b31a3244dc042868d0ede1b1c87c50d98c2a1efc25280d714ae011c30b85b90b862a3c2418fcf1a36104c89b808521861a34005876f21b144de30b8fcf14ae0234043808f1a22332468e821121a6164c69150bba2560474854c4a501ae16e430a86190b8628fc518c4b508fa28c255fc0d714ae185c2e285b90c2a18642e18d0d1a4e04ec09e82af1ac235a455f9065090a35947e783f71ac6120c00e846b03f6356c16b8a31060e2be2832c6170c2a186489582ff060e2c1255fcd27027a35a485480d7027635842e285b9055e295c686806b008e185c30c8abf1ab607ec0fb801d03fa0fdc6b28485199e09246ae808d2175333e30b86150c32291c5b5830d15812afe693813d1ad2035c09d8d6114ae343430b85b90c2a18642e182d7199e2b345608485096a35948328abe999f349c09d8d61045a04f46b490a9199e35746a5c33f1abd333e52b8d0d00d6011c046905d03fa08040ff8ccf20e2352a86fd0df1b3d44ce0239132a1d718640ab815f21d544d61ab83a680bb011c02e5133804e0152898c52f0b1d44be2c78d94a1c308b41118d8699b3438466c4a57826e050c52b8d42a25b185420884151b8e3794891c54b0b1d446e6f2905b8ae6374252bd05b14ad42ee113905c94af295c09b8d26a153185c854505b8c2e185430c90bb0826106c20b905b0b1e) (ReplayFast.packedGroup 6 0x34da205c6171b5636d47e784851b590e6e86684851afd0c2e52b8001210a4224023830b08160e6c6918d0f097a08bc04244278ae636b21cdc73b15f20e6c185838f0002421430b85b90b8604ec09e86671ae636e42138cfb090611ac6d68573090a310a674cd73045e36e257cc39b08160c2c52b8001210a422402380d7028a35846b98db9045e021434587810e36109c84a8dac884f295c00090852112102c023839b061636e46b9822f010a185c1fb842706b236a239dc73b073a00043b1d07f1a591cee1cd8d308e23186c2cb470d810a1a243bf867900b112f61858a570c2e1c741fb842706b2345a1cdca5700024214844840b008e0c2c34980850d1e1d8c39d909b0e3a0e6c6c18d79097a34a21cdc39b00020e7438683bd038a3692386ca5700024214844840b008e0c2c34980850d121dfc33c839d037e01640138d2487370c2c84d871d05ae295c00090852112102c0238693010a1a343b7870f0d161e0438d86cd027204f41cd870d1b7a37946e883530ae607b41f481fd00ea01fc66a470d808e1c7c3198dbf1baa341c1db835308d60e5a1cdc13d02720c2c84d871d05ae295c00090852112102c0238693010a1a2c3c08663073600840218045007e1c3438f86331baa341c6ac8355012e056c008470d99d204ac66a439b827a0c2c84d871d05ae295c00090852112102c0238693010a1a2c3c086cd0736055c0f7871122350e6e09e81390616426c38e82d70e1a295c00090852112102c0238693010a1a2c3c086ab003e024c08f839b0e3e12143198dd487370c2c84d871d05ae295c00090852112102c0238693010a1a2c3c0807b0e361b341cd8dd119aa0d5457c470d8616426c38e8a5700024214844840b008e1a4c042868b0f021c6c3668017069e1c3416b8711073634ec09e8d051ba134ee16b8a57000242148448047010a1a2c3c0871b0d9a01ec6658d3915f315cc0f6807507d11c4616b838f0c2e16e430c85c3094a1c4409c84830e3e18cc6838dd508d61214578471f8b8612942dc838f0906185c30a8619160a2be4242846b19fd1c76000908514ae1c560f090d31a451c4617e82151a910fb62b983ec8e1b426c52b8001210a4224205804706161a4c042868f0ec61cec6c18d0f1af212f434dc001210a34a225ec139027a33d46bf846b0c66121425e4693845a4432213c6890efe19e40238029076e0162205c30b0832105c1cdcde5027a3522185c39d0c2e164c185841108160c461f98dcc86170e7430a85930b1e14bc0008a57210a422402386170e1a0c2c6c08dd9045a0eec042868d0ede1c3c1f9839906aa374a185c70d0c2a163c2978a57000242140238617077a109c185839b073211ac1a7835507ee33fc09c8d388617422430b86150c321c3c388876f0ec61a3434d8085045a34a4687813919ea025c23583f301c635e4188830b090a2c12213c0470002421452b90890c2a163c297870d077a1c741ce85930d2604f46bf84271bad1a4e0238001210a295c84486150b1e14bc38683bd0e3a0e742c98d291a76109e1168427010a135434987150e3d33de04b80de8e3f011c30b861507360e64233835509a633da38ec6170e3e1c843b786ff0e1e1a4c1cc8085069e0d5411683f71af11c361ce800114ae1c3468a907f1a251c363868db70276351a386c39d0c2a164c2c7852f008e0ef43338d4d1a6236bc09c8cfb012e11ac1cd870d0e221dfc3b1871d0d36109c06f84d501f6365c19f81549a9b0e74000907f027634b2333d141226d0e761ce86671b0e04ec695466780020e7433390971b2a19bc6c484171b2204f46954667800242141ce8d6f045a295c68882d72112011c30b80850d161e0435586cd0e36199c6c48fcf1b1600343378d951a0b15cc37dc1ed0b020fa2337c6152245003611682d7001a003c08f83e703dd199e52b8001210a42241ce8d6f045a011c042868d0ede1c3c30b8d93077a199c1cc834f06aa445a333c6150a5e14cc897439d94ae00048429089008e185c30a90870b1e14bc2a5866f044e1bec09c813d1a9a0214346876f0e1e37043338de31a0a42642358dd3073a0d3c1fb4667877a199a6e0ca57000242148448227008e021434587810d5634646e38d7719fa0b5c04b811f090a426c6e04d4d8c2e35346e3841320bb0fcc6e04d4d8c2e105c20883f31ba11bee33782270c2a421c000858f0a9614bc52b90852112185c6a38d37077a199c20883f31a71199e02386668cdf421c00086150b1e152c2978a57210a422402391410cde34a46988d471a6e350c1118145077a105c678808508d64452337d141210e000430a858f0a9614bc52b90852112011c09c813b19f609046db8dab1b6a0ef423584170cde0e6a20ac4150df533de02386171ba23f3c1fb8dc7069e0d6467b46fb8c2e1bec20d8419027a35326bacfcf1ba135866da814719f5198684d8dac848343841138d728003000409c8d27000204e41208d43000204e452b86611a11353e8448d0f02be28c2348c6170826105c84746618d221854330858f0a5e000409c80470c2e01ac3698d351462104c20b91289a6b02340478d2b0b2634ea369c61902ae057c8a146918002051430c8691046244f2348c001028a18646b0822d044e356c89d8d5c8cc300040a286610d2208cc11a8d608d2335b41188db88cc3000409c8d490d22))) (q (q (ReplayFast.packedGroup 6 0xc2e0008660854716e486785c10ab2171430a8619061635946ea90b50816433c6ea90b50b7217042ac86170c2a051c6e886330546047463b430ba19e16e42e085590b8a161c157830b027a1a6c1aa86cd9a4e0a3c678435586aa42bc6e483558c2e18641aa469b8b7217042ac86170c3235b46838dcb051e379c29b83559472047454a430b8b8a16e42c382af219e18641aa869b061607da2c3c5b9219e187c2e2861b0272051c2c381d1054e0d1c366868a88170abc67f828f14722ac416b83031af2102c52643ed800232bc16b83ec8e37352c345469b8d3635fa185c30b0e76295a185c5b90b82156430b830b1ada358c6b48d6b090a14cc54a430b8b8616e424186170e362a545418dc90616372a38dc4851bca372438d45878b7217042ac80010c2e18546568cc519723ebc2c38cc094af091434546938c2e185430c86931a02331c1fe8ad917ea0c345334763a14e01da25ec73d0d3a038a240c73b09021a2c25e833f1b4d1cee2428693051e35a2330c66119690fb60008619195a32941f68cc48e3f185c30a8d7f07361c763198a9a8e3715a4556466183a2365a1cec5c50b720abc00086170c3232b46528cb51f5e19821aac2d70c2a18641aa8573163e18cc1ce43558b7217042ac8dcb1bca121430b861905ae12f41aa8afe8e1f074415346fb800232a234dcd830b8216e46bb85590d36348236cc28b00021a2c7d781d11b361b362428da08d5710a42cf4241a1c209046b7469b9b0614ec6ad4689810a40d4344435586aa35b2346c201122d1a2e8328cce8cfb0af4153466185ae0a3c51945878c6614ec63b42438cfa1dbc36b8242897b185c30a861905ae18cc58244818c2e18646e38d7f1bca3f3c16b8cef1ba1109e63d8c69095e310a20ac6170c2a18645828afb095e2bc2115c22b20bd102e12481f6872f021436c80de800f0214344868d0efe1dbc33c870f000e0e5a1f6c28f0ae628ea1f5c41d0b3d0fa609e8d36800f001c02c4003851e000a1efc227046235721cecd691bca17042dc86191b8e156429d8b1886ab14dc6f34311804601da151cdd50b8216e430a86190ab242d458d42158c36167a0f7c2a30aa9020e30c81fb003a003e30b83f6801b17042dc8615210a4312000ca57001a023404780011a22347484d85930e390006006808f011a000430b8619001e04ec09e8083213607bc10a831106aa36d46e88de505ae33ba1aac31103de426c007813b0c2e185430c835516022c141ce8633084d0e76000800d011a023c04182151bc10d56188800f0276102a188c001045f42146be42158cde36242c98dc283df426c6e7800f027a07b62428ddc8107003c09e813b0272000484286170b7218642e1838f090607bc0418215045e0b5c5808af1061615cc84d81ec861737942358d06845f170c2dc838f0906185c6da8cfb1b7211ac84d8427188508562e185b9071e120c30b86151ae633d46bf8d8308d618cc623408383de003c09e8139027600340468001210a085418582d7213607b424280831b2107b66ea8dd10c661c7a041c001210a0034007813d042a04ec18582d7027208bc04b81ef0106295c8448355090a37942b981ed037e355a185cdb5090a1982117d09b0d2508566bf8485213635e20f7c5c3001e04f42dc8139071e120c09d800d011e023400090850c2e186455f81ef042a0c2c2c99113045e3642185c6170c3236bc6eb82d7045f11ac5784215801a0234007813d042a164c6c8909b1ae10856007800d027a023c30b8dd7090a0c420f7cd6f0b2635ea007c00d011a00046958763213634e400090851a52003c6a485730c2e186469881ef05ae2c041ef8ae083df003484d8d3900024214694800f1a9215cc0468d2b0106295c8448d31042a0b5c6a1814719e2025c0f681bf1a4907b6023802702b643f40f7400f9a6a00360008a570c2e0c2c0068d191f9e19bc38e400d86160e7452b8001210a422402381ed07d204e409d813d045e1cec042868b0f021aac366871b090219bc30b84811f9e12f420a800d012e047c16b8dad0ae60fb41f5800f0b0207aa20acd07082a36e225ec6170c2a35cc8668d7f1b0618cc2b48c7a890333f46bb8dab082b025c16b811e87d312f41f4814903da0c2c30b86150c321a6c20a8d371f9e439416b8b051602161c6a444158d3612f4000830b07d20524117814703da295c8429089008e185c042868b0f021aac366871b1a9234dc7e7800d012e047c205c2d71b65003667d8cff001a0fb21f4c4bd00020e7418581ed210a1d8c6948d491a62185c30a861905ae34dc5828b011f9e18cc82d41ed86160e7452b8001210a4224023861703da04ec09e840b045e0e6c39d80850d161e0435586cd0e360fa420a8fcf0cce0b5c37d8dd10c6615ac24046fb85ae15cc00686fa8d27340c2428cfe8ccf37942428666882b07146cc43e980020c2c0f6813d0c2e19bc6e3848520b908be1f4822d045e36ac3378db887d342146b98d770cde1a4a0f6c1ed097a10546a441ed950a05240009085097a07b43498ce883db2a1425e811d0616295c00090852112011c30b80850d161e0435586cd0e361a6c69b8fcf1a92450469c800d0ae60fa40f6807503fa01fc6654a859a860c2c30b848522511cee30b873b150a371c8968d748e7719bc2c98dc7081a370a333c61720b112f618580010cde) (ReplayFast.packedGroup 6 0x1912173c61905cd14ae30a8642897b1854323445f8ba6117a24ac6170929125e30b84968933185c24c44938c2e124a25bc5d10a5912ce2e8852a88cb174c23244618ba6118222ec5d308b9118e2e984628507175414142898baa0a22140c5d50501126e2e7861085db186417642e58c320b92240c617093502161ee8084882b17bc81441698baa05a2205c35f074d00060008cbe87d3000465d43e7800232da1f2c00119610f7e0008cae873b0004651439b8002330a1aac6590b3d0d2e2f8860c86870d0c86180e3096e1a741858314868712d425986c306290c2e39e86fc8483188c3158344845f08c416b905f062a1b1c3b786f883db0d2c3128342810b003404290de83c312bc4aa4085801a16e42e2808521a106b63bf86a8810b003409d81d10df50036042813700190216696800d026e00340d68d39045e07240e781371a62186c30f8349027e02142e285b9055e01bc08d81e107be1a2c1f391211a4e349414786d3213e1b2c39e866b19b202540f6422f826e1bea0d6c001035a07140e38cb2842b006c1c541ed805e00420d6c00d026e06b20d9c001196506b600086610df6074430f861b068e003409f85c50b720abc6cd868b027e046c0f083e119f206b41478d5e835b06cc52140858092012c679400d800200340428ca70392344a042c00d000207b4042800d210a187c10a822f035a07240e182191b3604f416b86170c3236146d08485122e07fc6a841ad845e0b5c10a8085001a42140008241035a070465941ad800232c430f86170c3232ac10c81ac848300047da422f845e003210ac00d038e00040e28cb2810b0214006800103db32d40e48d96810b34e404281ed210d084607380a883db0034042861f0df6421412090890cde07b40e481c30432085418590a5042234ac0448cca861710441f44215809a3662108cd2b199a424a0f6c6150b1e186c30f8349037212f434541e9874611fa042c00d038e1bea006c085027a02140068d1b00de08448438d15042a344c6868d111a3e1a440008ca707be04340e78d0b03d20224664803300ce0f3c86741e982b207a2042cd09001b08440428dad03da421c09e800c83d3012c0f4400d9b6a12146cb8001196a16c42e08619021a073c10a82a31b5214ac185800d03f60f3c00a80668617354c6c3861f0c2e35cc10c81ff12c6147c6db42a380723e8a0f6c0851a6107a630a9131146106ce30a840b060629ca0d6c1ff122d057e0489092810b0844042908681db012c0d640858422021430c81fb01da055c00e83df0b8a17042dc86150c36170c09c813d0b1e0abc297815f0b3e155423e8fa082bf04f409c8001195a3ebc6608ca5009641940d68097051e34fa076c61b0422021430c81fb02ae007400a83df0b8216e430a858f0a5e03b40a386fb0b3e15541e78fa100ce119c07d8d27009606b4365873d0d3a33dc67840ed8c36007400a85c10b72052c37d859f0aaa0f3c7d080ed00cd02162e285b90c2a163c29780851aca35e469c8139027a0abc67f81b31ba1021630a858f042217142e085b90c36057c09c813d055e02140f4839d0066167c2aa83cf00ce05340f6868a83d304f409c852f07be356c6bf8cf50096121404b828f20ca34fc0d84085842207a40428d8e83d3187c10e85c50b720abc0008617195e35bc6ad8d7f19ea1214147830b121a073c666415f8c2a163c297821107be07a469486fb1a4e0b5c035804b02be4274363876f0d9e0a8a0f4c2110c2a163c29783df00d634a416b8d2b1a4e012c84e815f0d8e1dbc367839b03d1021616b821107be01ac30f86170c32087420a83550402022448b879f123a12141f28d69010a057c36844158002185c30c8faf0d1a328a1f6c68f01090e6e1008cca86ab187c10e86170c32334c66a8485122e33340e7830b8c3e17142dc861b054e0d1434542a383d207f485242118c320a8c68a821122761c52108cd0d0462012c68d806f0c2a18642c9858f1a3a14bc204830b042207ec664815706a90c2e68d85931a3a102430a858f0a5e3434185808b0b0e3322185c2310096353a151c2a306150d560458a3085470a8c0008cbb03a2366a151c355054617042dc8619082a04f41cd81fb003a0fb433386fa87db0d54388439b882a04f41cd83550b8a16e415783ed0c3e186c30c8d2905ae35242b990e70ab22b2220ac5c50b720e6c157835505460e3c2e08619029610540fd801d0e221204333c5511f49120600086170c2a32b46528cc51f5e3304147871c882b199c16b84810829199e6c18d5b19ea0a3c38f44bd890a350a20ac6170c3228ec51985730ccd0e6e0a381390c3e186c37d841503a20d1c36c839a882b17142dc870e86ab0d546e741b3851e025c118804b0c2e185430c82d702be28cc51f81b3096a12f436543558c3244ec1aa439b8d16047420543558b8a16e41aa82af073604f420a4587848e01fa20acd2905ae1b34205439b8b8a16e41aa82af0b260a8c1c7814b082a161c345839b0e760b5c2054587849201fa20ac693082a0b5c205873b051e1c6a20ac6171af6356c668839b07fa0a3c53343558c3244ec09c83550df6105409c861f0c361214345855983a20d1a20ac1470272350a205c6170c3228ec51983e114590d560a385930c36187409c84f30b8a16e407b82a703a200047d78cc1195e0b5c20a42a38546)) (q (ReplayFast.packedGroup 6 0x747c884609f6b0d641f74faf8cbe1b3c0f54fa3845202248454fa1890a047a7c7c09701c53b4e02183d9070d05ae0b581f49cdf328c3054e578b9a38ce1b383f09bcf379c05880b9116d379e42980b313d5379680081309bc71864177862c9bc316346eec5f50a5537662ed86049baf10ec6eac5ff0b99374e32e8fc29ba30ebc1eb4dcf8bfe11f26c9c5a30b4a364a6c5c5f9063e362a6e6c5050a4d347e2948527008a347a6e5c5ff08f1372613080c1050d371e1bb837f003d085600982149b870c1c1984dc183220a226dfc4a509b536f603281dc9b733ccc72a82011e8136de05990329b6b0bf42e1c5f50b8536ce17a82809b5f054c1a645ad8b5a1a6c2274dad8496167a6d5c1990a5136a63b986df0f99369e05a8da1a1da09ca6cdc24f016209ca0f4c5fb03d136663b986df05a9365e21884509b2b17ac8044d9388a236461398d8f8d7e1caa6c5c6510979362625284889b0f0b3c6bb4d85848e08726c0cd811da535f62ef8d7c9b073a4c0958e569b0339bc0958e449aff3fdc3c54d7d852a19d630486750ef9333e2ea8cce9af713142784d7989561222188c4430931015e011805722160c426bbc5f1093535d636c878a9a730bdc69c4d738c560d326b8c12b1c9135be2fb84bc9adb3a3476c812b1ca5168601f807c841b16842d3846c82e71b7c106827682e305c40b985cc9ad71cd46b4c74309b1191e02581590c8d35960448de89ac70cc46b0c7030e0a1b7c3ba8f8e9abf00dc0334d5d8cb216623c2c7850ee111d6222847506c617321fec3fd07f238ca6adcca31f250a6680c848885230a442d282989ab31954316467b8c9219ea1cbc049072d355e022801e9aa7142c6a8c5fd0b99353e20c853307311a1634280769a9b3fbc3824d4b8e463e5c31a4d3b885e34ea6a4c4af1a8f43cc6a1c4d91a7f1ae43c64d3ba1e61144393878a9a7309141a64d378596161a69ac1910501195e32b862c9a6312843164d2d89421172695c5d921ed03562218494819f035400980ce9a531174692c5c70a4d34862e78d209a470d7c1d4438d82920d1a1c1c383002e0e32690c6530c59347e1ac83849a3b3fe468cc5bb0a51345e35f82709a2b149c2dd8ff89a2712ac26c4d11893e10f422f4d0d885e342e392844e9a0f10f42314d0586060b72681c7730d6a295a680c5830c6933fe0778cfd8bfe120a67dc5ff055133e632d824b0b3133de1bd8cf588761182679c4af09b133be1bd846499d304f42764cd98cb210a427b4cd5849e0c1c14a435b8b8e14a4293804506b60e12669c4a119a310ec22f4ccf85ea18b2666c2f50505332e2ff80ef0551332617e82e6998f141c2934cc58bfe03bc23e4cc39fc61822660c37b0a4d32fe3128596997712ac2454cb980ca0f6a65bc5ab05bd32d632d906899671d0c3a287250eea11442d18608996332b41394caf8a12141c00f4cad8b4a1822655c43d092532a62e8862c994f0bcc3164ca58c12328e8828330963702e40994aff83320a0257dc6f700d21a440358130904f0bf419847f9904e15e43fc4af9a17a1aca55fc25105bd2a16122834494cf28c435b4a5780d601a40984a398de628c63ba860892ab10c424649178d2a1a0a27ac029011a0f0c02c402d81120ffc016807689df13d431184ee8f3f0a3c06e47878886127425f84928f07009c02c47818a82151c2e6477f8a1e17323bbc36306c217323b7c03b00f51db638c83848ed710ec22e476782b244cc83581aa8ecb16ec24d476384b60a0219dc33b0c591d7e2fb864f098a12f23adc041013609f408380ca8eb340541974757806601ea2cac5950c59015601180548e1f056c0f5870f03051d4606680d5013e0a023a7c04507091d26010805a8e8f094416c473f84e21b7c381832e8e7b037c7df80108e770d5c1c24739803a0e1a398c6250b3d1cbe00c81a48e530d5c1d7472182ce069238fc6610db901e601e821700f1191600c80a305060692115c22b0d92191238ed0a10cfd1c6e36183308e330d741ad85cc8e2f192c7d847158c9e17dc262852a8e23194c7d9470f8d821b3a385c6b909ad1c26218836d089d0ab686581aa854b0a942df82ac8dff01a43b146fd809628c2117c04b045d1bb620990988dd7173c7de431180d20c42372c6191fad0166023805880ab011c02a405b808e016a02bc04700ad06ae02581aa80ef01a403b41eb80da07aa08fc06b023d0e660268398835f012c0d741b1809606c2071c04901c5037e02480de81c30124070434b8b9e0d2a36cc7770ed51b463bb872e8d9b1ddc37546a38eee1a8a35ac7830d69197e3b7865e8d971dbc3ab46c18ede1b02363c77f2159191e3bf86468d871c2c38446bf8e161b9235dc70b0d751a9e38586a68d731d243a346a98e921ce234ec7490e611a6e3a487288d271d2438c46918e921ae2347c7650ebd1a363b287508d171d9438b46618f0e1982337c7870e9d19ae37f875a8cd31bfc39f46678dfe1c82332c73d0eb119263c086488cc71e0435f45ad8eda16b2330c7670b59004633480108cbf199400846498cc60042323c65f002108ae025822a8c8b025c06ec04901b9190e13e80410216032a309c03f00f5184687390fa8c1b17bc7fc45c38c2a1bb22dcc5cf0c2516c60208fd48b0f173c7dc45298ba214a2142c5d505090a1e2ea82868ab31854324452d8c2a) (ReplayFast.packedGroup 6 0x299e6018c050bb202e45338a6b1caf093c6d04a67862e3f5c08d8a668ebb077c2ba875d0ec23fbc35d812f201a046c8c48a6a8923196c30c831b22c212f424886e58b7e1b9264cc07104410b8e17982e31cae32848e88577193245528e8cca123a2474e8e98c30a3a347448eac57917a947462bc91d09caf193430c85cf0bda450c69082e1091e395a8d1c9df0af22862171d1a305c6110c6508c8323ae4752813d02708a9475e8c18c98a3ab0b8c2218ca11906460c8e9d1d10af2473c64a51d19806473e05c836485c70b8c8d1cd69232315dc8aac57d17b135a65ea857918610b8e65082f30c320b8c690849d1ad245528c7c57d168535a62bb857d17ce2fec6b48c0ca2ab45546298c97190235a621784af239e35a28aac0b90af22fdc5f18c05203f12bc80f42e399420b8c64cc57701720d9462ac57d18150d966c9918e85c732840f88365093a0494171436586ca32548ac8c5286cb0d942bc8b3e86cb02e48aa811b06ca315464c82fd060e3f5c55443659b2618242bc877317c610bc8e742e385c60d928aad1550af2300a8aac0b91b26299a69dd191144932868e68a19191315f44f04c8386be0fc21b2c4950b963f52171c2e3092a0d941f84c5598aa30cc2bb8d3a98ab31546509155191131562bb91a318aa320a8e7c725017211428e6c5790aee277a38dc71b0f1d472e175814105c947261278ce2a38f01c409851c596362be489751c38cb609242cf4ca78c32329a8aec2f722b947068bd8608a07740ec30551bf896a121a8dec4b5189546ee2578c3ea373176451851b785720a928dac09d019546ce09b84f0a3630bfc6ad464b8c96450a8d7c3071ab546b6055812e9fff3ffc16f50e9a1d20cd26acc5cf1ab146ae222801ea35308dc19a5111a22218228d3c0b521ed46962bb8c34a34715dc64c51a18aee31d28cfc57718e546761238220a33717941838636a13b13fc2ed909ca3331f3481d90daa32f0d9c1ac8526a32b03bc23d471f849e1c7c80651938b8e16ec23c5191860e26528c7c60922771dcc36f872522754636671860a94cf299c097518b8ce240328c4c3171fad461e08d812ea29709148a551858aee28728c1c5f108f1460619182a8a2ff076c10781d8a2fb12ac2578c10a2f7155c3b95179889e11b41d984d6a2ef12d482f5175803e09ac889c4470b993f267e49112a2e7436422a5171a01a45be6a68334a2db0cd48828606a2b310bc8ac516b8aee2db28b4c4dd22cf3ff43a051658c46167a8b1c0b321ed458632684bd0b5e18b2826c42f2099195e2e786568f0b1e14304515f872614f22bac4ff0b0a15d26a3c9f9095e0c0c6a3515d848a08828adc3a70aa9456605c904d8bba413269dcb511872305c19885dd14621c1262acd3b18a9455e6ad8aaaa15342a47c951559a76317a81ed03d1f2543f612490fca2a7176451c5151832a12ca8a7c195096d45360ca8528a29706541105149969a451e2bb8b50a28b019408851438bda12f28a0c2470b3d44fe6138577185144f65068577142144ee8138450a27317642ef8998a26f286c899c577144544962bb89b88c8b026c3224fa380d23e8a88bc5c92249437e2ee9116a19b00ac86f4e25877a3892856d0cd2159375e2e98dd69af7193c6bd46ab8cb21aaa376c04d0dd935960468d649a370c1c80d46e585de1b92687c06b00de346c03680831a1d0fde30b86190252006c1fb81410019449e12e91269bc319346f0513187e60fc421e835908c544be035806d157d19ce3398f94a25b098c153512b8bde4012894c5bd1ff1449e17882e4a24b0b9c17682f31fd5448e009801b070d44862e48554a23f097417882e6a23b132c06a511b8c9e12f288cc04101a5445e21784709b07360c76e4d719ae23b5a88ac4a108bd327e2f385dd0bc6327a853c5ff0bfa0eaa7e4d0a71f91444e8538e30a18b273405c8b9ca14f43148534d3b817234ea887c43d092944362e687192217143400f50578bb2415c31a50fd8cb6167287dc17103f543e60b181bca13b427430350ed8d0e1b040c150eb8862113a81bd0370c6943a635c8706a1cf16f42e582aea1cb072c29450e19ede0f047bb472d8bba1cb423646938bfe0aba1e4c6050d260f22712c3b91c49437e10380768d3f196427946698cd21a7a1a0c72508a50cee1a0833aa1b31cac869c6bf04ed433e2e384b2a15b42b47b750cd876e0ef47b950c587760ef47c150c1840e424a85dc5ed1ff142d617b8220a16302141f4420d841a14f2857d0ed0f9942b61e18f7aa1531dcc36f900ca14f3ddc1e28f7aa14317c484fc6551ff1427633087709c4b0ed4712509b8a0a14a284cc5c70b7611fa349c6930ef5000e1188002a12f1c2c31a4ed58cb6378a2abc6df04ed154e2ab85bb0aa5391e76a812b1c8d42563268ca8a12316ac2d2846ca11f176431a5089a1c6182a6fcc30105b136a66d4860a9bdb37b46f4812b1bf141fe33887cca0df02d422b506b859e1c4239fc24f0e7d41a617e82aea0cb17b4831c64b1ff13ac673680fd1d61418631c870b8e161e3282fc30720360cbc82ec6c30f1d416e36f8272a0b305dc11b81d6a06b0bc431650198a0a1552804c42f2062135c7fa8740a00302d48194ff78bfe1dda7f1d015066105d62e385cb02e93f5e0fd81f504c63f5617982e69f87056411980ec9f7b00cc0334fb9802e)))) (q (q (q (ReplayFast.packedGroup 6 0x4bd61b992f4a5ff13146f052fd8f16466a97dd05d0c6d4be6183871b8e36466a97bc5ef213d0a662f184b508660a6431a52f586e22e52481c57f12054bce2be89daa5e315f44a549af8ac226ba977c5fb0b9a442e285910aa553143495450699fea3e5c21984b508de18e406b906892af12d44ab4cc9896a3322976c5e301b6346c975d02108dd33263b987710e6a3e5c6648488a5d31c948fe47858bb21e12973c2b921eb196c87a51b9a1e646e43c552e58312065c00f52e38bfa06e428583a10aa94b8612785e50db14b7e1648cb4a54f17fc95352dd8af62dda96dc94f0af630c296cc16b03ad4b5e4ba857b19294b5603283d6a5a705246f0497d8afe15dc4be50ab812242aa918c5df24614b462bf857712c946962bf91a4a59f3fd43b85203a4063202966c24f016a09ca915d22b192d4b2e25292c99a8618e2963c5a309114b16167860e83c312ac0f052c39a36404c4b952c1895612bc46052bf8582126a95ec3311a9b353413952bb8dbe1a8295cc2c70e2d4ade25384d8a56b167c0e683d49b2302d46c84feb8c323faa7cdcf9b0c114ace1c98f7aa3fb1d0c3c491fc9af311142e64c298af630a239bc4ab0bb228c439b878b1af240fc08d82fd223d47f62f184af23f90b3616685869fd310cc2538fe8a563371c29344b386fe12ca902c0b524094abe1b584b6a55b0db47ef52ab87460f62954c1b70aa94a9e15e9046a54b1224951c4a509794a862fe83a30aa94a7e2528de0a53b4a742c0857912214a76537929b8af624227f2cfe50c1147a68f485810af225428f4cbd90af624ea6c2d1e91b094a660778692a4f3005400e83849aa317442828d509af310c46bc5265a4f2499294bc19b096d29ee2ef85db14f5259e4b38c78a52b093c2ef8292a52704e47d552918bb6288291fd23f18714a3e94182e4a2d317642ef85db1561442688484a722d14a369468a0b094e27fa946c4af095627d2945c34703960d22944c2e7250709a4135801e8dcb1b94941528791920f84453528586360ba27f5c2e51fd61732941c651063612f2940c5d91b4147c62e8861904d214242e6497f92fe15e42bd894a92ff25fc2c08c0c981747c4605527f8bfa06e42828550a4fb25942c08bf0a4f712d484752798af615e44a0527786f637328dfc433237d49d62ed85df155949ce1048972a30710ec8c1503ba07609da171c2e307e549c6553926f8afa29ba936cc530afe256a935c9111b3620f2934c5830b31499e5a18581125949965fd858112d9498e2bf892ca37712ac8dd5261860e43ca92fc0b12315313625a84ab189949760fa8fc4a4b7108426b5259896a312292bd0e30c11495624f843d08ba34441ac8043070d494e055900ca4a314240c58528a49f10f424f845ca2f718240bb917a831b14240c68528a49b13fc29e524b8bf6173247fc9df00ea23fa171c2e3093e10f40928494a4930cc482e901aa48f15e4535510d8bfa4432922c49f087a490e022804108c5490625587370f1632ec664d03f0236332291fc57b12a548f67f290daa477098c176473f860e1cfa91cc0b508a147f631a91fd09ad48de1b8844e93c715e44f15235848e1aaa919c5850bc218d2918c24f0ed240e2600c1b91801259e2bd8966a45f02d41b2522d992e15f4606522b8af625da914c6590b2d489e059885a85c70b8c1f952258ee602c42ab52239b22115a389c6650e25488625786348a7b0e4c2af853ca43f0e4c29ec6090ef21a3429e521d849e17a4330521b8afe24028afc4ff0b0a457a90ccb51242f15ec49151e7a42e479c2bf8c30a42f253c8d2c57712a145e68d28c3a8d3b1ae434e869b0bc645e290ac97304120cba8bcc42f095e45e2909ca230af6240a908c5fd0555483e0bb8528a41b17c4814520b91e615ec4de520982fa47268e48f92a1df093c877520780e204d2902cd912001480e2bd896aa3ff47fc480857f1431480606d86a78e561a9c07f51ff8aee15ec47f51fd883a47ee2c18596a3f310742c1859ca3ef08dc2cd51f582a613c28f5c17d12e7093c13842e387ba0b8c8f58972a3e718ac06a51eb87ba47aa8f8c5790af625228f7c6530b2d47b684d8553037e166a8f5c2e323bd47a62bd857911e9479e2bb857b129d479611b83eaa3c7477c4b951e185de098c18b82e6980317f4896497392e615fc2be894692e725cc2c08c00981725f42c08c0aa3bf15e42bb857b12853616480858113c100f601e807a85c70bcc17183f1002e01ec6c251dd8af22cda8edc5790aee2f528ecc2370431475e2ad8dd8a3170c1c8c551d5a3a232042be8bfaa3a315e42bb8bf6a32f315464a518fa31e2dda8c8c5790aee300a8c4c21922c308740c9807aa25715f44d851018af215dc59f4fd78af2275a72bc0b91b264702650c5bb0a4d299e0ee875d8eae0882171c3dd05c5195e65984de8923046c06a448f86b20fc21eed19707e10b8e171919107b90b8e17982e30922092432d848f22564142247c3dd05e60b8c1248491194215dc2be865b181a302c05c85d9091e395c537448f862e44021eec2f305c612446508c830c320f746188c9701723f5c55385e50eba325432b848f201a1b8c34d90332306314a3aec0b91cad0f768ea82f305c6124465081f107ba299c8958579180a2ffc05c875c94cf0bcc1718491194207c42bc8a669faf07c418b81251fad) (ReplayFast.packedGroup 6 0x19495553df81d211fa87bd0f712920ade2f982b6a1ef096c159860f21ee2512307cdab23c50ade15b860ea7bb142c1d28554a1ef176c2ad855f128624cc0cc8281050a14a425b92510c5602ac6e3837b013a24ec71990f7127d4f6e21483daa7b3031c230435d833249447d68529050a0d7402180bd003d38ce2e38e33093135d66ba8638a7af1cac39286c3277b1d0c9de53d58b9616fc23e53d3829a0c740f653c785ea4f1a9e8c58319f14f3e0bb93caa1fb160c87e53cd888e11fa9e5c5290a0a4f262c78cf885630ac481753c785621d8a8cbc2f70492196c1a44d0d9a1a409229dc53b0a6a3d4a6bfc5e51afe406a1a9d191232d00c61a9803100211c36023870c8db7024411f84250cce1b6a9e2c01707e14ebe9d78702a21f127c88752a3a54613629e1c2fd25454f0632684bca77f178c6bf90f2a7674ecc15753bd866a4eee8f284dea7731df4361877b0d7213740488334a76f025421b846ea7670bf43c253af8de24dda9d5c0b920194dde12882daa617438c82253098172115a07ec0fd1c1945be24f862c8cf719ec02c514b8cb609242cc514380f60882686cd0d0ee543368be85c9055d42ee17b914aa12b0bd498450318c2a42527d8c089219912fe24e84be9bb30bc4985434380920d0a6c8d16f0f993296123819103b92ace80082511b211c269bb87090ebe0bf42fb84c50c9e37841908a4f1ff2329455947098c9e2a2c2148a5d0e12163455683ad072642ec52e8ab327563dea38ac03500cd1c2638a8a8b22861c246ec8ab30bba193c26484f1093a128454b916314f9376632790ba9a6b0be469a47099f6221a49d7937727661c24252875f1516130454b84330ebe2a2c21485c314ba2ab49d59031259e3762384d3b30ebe2a2c2ee93772286193c2788a6f0c121dcc39284290e1229729d9d3b315664ddc8a1864f0852297453793ab0c161dcc3928709276b05242784709893a128454b870914f94ece7d882cf10d14ec61288a3aa75f0b3c55953ad82ee077c10d4fb19f622acc9bb842914ba3d749d5c55f155a4b4e96985c2a753149c9288dc6a74f02e43e64fb18c9e3ec29d2c2f90c594e8e0218384a6ef4ddc3278596a6ef4ddc8328ab2a6ef4ddc3af8a8b2286193c27b84ef093a12842528a9714fa29bc21993990e4a1cd4875848707f23c2a9ccc5dd20714dde8a1864109dd49d68218ff10f99329693a8ca4a287450c264813b2235450e2f68ab30bee2a2c2eb914314fa10bc30487730e4a11440599398a287175c2f68ab30c121de434585bd0bda2acc2fb8a8b0bea2ab48a1864f08ba0dac09e84ed083a10a49bb8a5ca74302ac88a4ca39946181a9cfc64f0c2a18b29cec251273702c46d051438276138c24e84a114fa2a5c327911b2286175c55991632733053c4345397886202cc801c4512006410a6a6cd4d26914e562c785969b5714146d5539380ca03bc08a53919d1a386407e8ebca68f12ac80d50ada15a389c9a38e30a71f03d41d4847e9ef33e147bc83bd1c5d4e3615481c1055d0a8615085cca717318464584a718f54e2607382aaa70f03bc66285cb19f54e160e182aaa70716f42df80a8a7031ab434c8f8ea6ff17f40dc915aa6fb141c1bc85268e8f078c3a3537b81d6045a9bcc4b70a52141c1c253778abe0f1a9bac381252d4dce09d800c87cb4d641f25371838a0aba9b7c2a5037e14a49b6c5c90b760aa29add35d26b54dae2a485cca6d310c422a53678dbe09dc6c2485d860621729b2c5ff01de11fa9b1d09b0a0a06e48be819b0e7545f62fe855481a3010c0684c4d989a45f4635534da69a2e126bcc5090a5111162228368993f17fc6bc4c5d993e3172758c1fb043d12fe25f80d49bff3ac46ff43e5925a0f7e2bc8920873b0f941ef839ca6c328842af89d4a6bf0de421f8462a6bb16042bd8ae0a6b724742bc8914a6b316042bd8b42a6af052417353558c4a16626eac61712de3752833c2ff133137562218dd49f8f011429343dfa0ce3f1c10083dea61709741414c45988a4c2c62f4cc38bb2330a9a8d3511ce54d4e04a80dea6a33acc07e8e0a801f003c0065075a0ea0aaa338c67104e14d3e171836899ab179466a534d96420bfc55b534b828e02a29a4c30306614d1e1da8e2aa68b0fc424c53438856167a960d2c11d254d065e5857917294cfe2fe896f0b992b2e9948aca94570c0c51551138bfe444a99ec25f04c2007a4b7c2652679257e4b78969094e257a99ec267003d3e6e2ec8f9aa06f176481b4acb95960c34528533b8842137a8bec4af1889304e8be8c128ecf023c3b3533986ee17441d78dc7266f17fc22382670b994cd621984b520614cce31b93330c691a4e0a484d3028e1a4a999d19b060628d42558a32a66317fc823532f81de0a92960d2c11d7d4cb617f887c9827304c25a8c1aa58303f471048cda582233425a88c2a657234c25388caa6530c1c1818a3ca64f05240a382a4a64b1b343c5409f813e02842e65323816a407a990c251049e28d298fcd9921b54c7626380f7090531762ed8c5ca523181c86d9290a63715e445253198bf6154298bc47f028e11e298aca4f111a036c5ae53138b7a1172988c65520554c3e1ab83aaa61b076c6af81d4a0d3178c834530b87c22fa2984c2c319694c1e06d8ebca60b4b941405303860e0cba980c431085e2d5a68bcd170e55)) (q (ReplayFast.packedGroup 6 0x39e2a18c2470b3150be12586aaa1c316fc2e4854e8e8f42f43a34d4d84a23532738c3bd21c1391e7238e70a85b075c84d81bca24316fc890542b864a48ea542c2f7150950a60dc85550b920a9aa13c44309015096312914084db007400d826ca847007c0939288843f01ec10f542185f2064410c52fb86064bec9a4541f84aa02b4139541d8bc6036c183832f225a1c12a0dc303275e4d22a0cc6210b3d038604a80e082c305640b08270a82f177c84689729af7189ca068d7aa82b184c1eb4da3857a368a651c5df1945504e0a79411898e13c2a07c89501622712a06c5af0b6a04f409c847ca81715f45fc54098afa29c29c9c2bd2725501e1838d7ea65711f409e811091b733a466c48cd919a4cac46d54058bfa0abaa01c2c321e91b9609e81370dc9476617f8f8d065e077c8ec54018ca20bdc18f8a84a7ff050c24953fd82e207d2175c1f105d51ce600a8738a7f702ac66853f98bee134425e53f783aa075c03282d0a6af050c9ab53f584a609ca9f9c43b26c945be2e9861722dd4fc6255908ea5d7178c9758638a7df10bc2f190f3095e4baa9f5c62b04394fa6007835900194f9e21d8cc4a7bf334c25093db808611729e9c30d04ae0b62877c0410b62032c09382e69e8f43bc721476385661d8a793cf470a6e3c9a0d8c23103614ce62fd92a927ba007a963c2b9037207528d4c4ab1f2e3ff49638634a26b194419084bca25b1b343688295221b16ac238505da0ba370a87bc2cb1f6543be0958ed0a1db00ac10390ed1f6141a600c80ca81bf025c06f4feb894213c211ec201044608f27e8c3cb22693f2e03a883e9d4f095c16d4d7d803a006c13687189ac705240f6494b90a22134257885a86bf0d7c1d749498836103c26b42978092012c14b494185ee091410c493b8d32197c21a935292130bdc16490f48f4312742608494820f041c333c09b01f1145605a905a884b03bc08b4179a7ce2524212893d0bba43dc47a8179126615842af8943128a3734282909b02ee43bc484937f26fa4d8a0bcd3e71292109449e817912423e543be86c32352145435589408a2b199c4a581790a2a4f9c4a48425127a20cc4908f950efa1b0c3bd86b90d4a1dcc39290f711ea0ec48008331066a24ec11387a1256e24fc24f84630156040c01387a3811a1c7402c47a19296199c28a85c70a4e14744a14515a7ce2524212893d106643dc47a85dd086f02c48e04179a1ee23d49f389490cce109449e81791286174429384b70b8e17242dd81771f2a1dcc36f82d5122a3f4418c8fea82f3092c87b88f527ce25244a58833084a24f42ad89451f2a1dcc36f817912120ae40dc85fd25c6076c0ea803702ee25bc16a82a7062e24520bcd3e71292156c87b88f51ac605fc0bc8515084a24f406d90f711ea093c9f389490bba1e8c3d08f951afa1dc43738297046203b43629231086a10dc3244d63a1ee23d49f391c91291252e33393e7129243dc47a80651296248412582c903b607740bb8d631286156c9f489449ac7092c03282c903ba076c6e68e7d21f1252e9f389490cce43dc47a8d63121247240bb894b096e250a4a5c425127a4f9c4a4866700ca4f6c4a08f951ac624243b88f9724c2252c2ad92d31289358e87b88f5084a24f49f389490cce01947ca877d0d861dcc36f82bd1ac6250c2ad89450bfa06e40ec81db02ee08dc16a832f122a0bf48964d63857a149c94b9251096e17242dd8507003e05dc07382a905fa358a73ec2bd04964f4a333d3e71292199c4a2855b12860dec49d836b084a24f46f9c6731fbd199e87b88f50cce4f9c4a48df312120dec4a1851d239137ce333837506fa17f40dc896f1be624fc73e92d3129539f6212893d27ce252483487711f2937ce1ba837d12de17f42e98617087a127c88685cd1c660274688466786d624ec212893d27ce25249698d0d129510969f38949084a17ec4a2855b128616ec29481770bfe24242eb90f721de23d2212c42521ee23d49f38949126615844a1855f128a4b4c4a585d92136066c0bb8dcd21de470448480ab016206e49b18d1119a620cc9ee843b198a25bc3494425a7ce25249f589450ab6176c4a192511f960e7c2128667128239f46e384471be539f629392970b8e007c6f9c0e908fa129492b466780ca49449ed8dc7088e03a4263847c884b3f2c9f3894927d625142ed855b128643dc47a883327be24ec05a93ef019e0f340008fa924a23a346f98ea7084a39f429281cb2672167c32d82d0884b023c1d8802700b20f743408ea50cce102421253efa1ee23d441993df127602d49f3894922f612da9efd0f711ea4f9c4a4843b06f612dc2308177015647027e5d3e712924fac4a2855b1286494487b93df10664fbc49d843b06f64dd423f8fcb08c14f7e03283d71b8e111c9ef53efa1ee23d405a93e706ca25229f5c3a327d6478a9f6c04503494fae9f3894921ee23d4282909b0aaa05dc9f4c1b9239224229f3c71121ee23d416782bf059620cc4848921049e41944a5830701624af287bd0f71292194c87b8949058e3eca3b2c2c703324f8c14086250eca14a29f1c5c90a5143de87b89090c1e25142ad855f128624cc0cc8fad0a520dac1bd85c927c624ea1aec2c506b94f8e7c987730e4a115c05580b327c60a129f2d33d003e02f41415229885248a29f1c2c510654f861788286a557) (ReplayFast.packedGroup 6 0x37848128a249cb712fc9f2916313a2378450f855f02a227849f28de1143e458c4e883210ebe465c4fd83ad120201fc1c980751cb54136059904ca2c745dc511842927ca196427684ef09421274a5989ef140e28946f08a1f0bb6053c8b18856a96745dc32c842927ca13b424e8a07094227bc51185d922c6512c42b517788524f9432c920d205216e483286ab13f617cc27684ef144a08dc4ca849d067e281c8bb89bca3eb12848fa53a98ba64ea225fc4bf13de12842e98a2527ca1964a5984f0a96b44149a454b38bb219640a889bd0c1236143be8ca70d864d244d444bf897e27841b5865906da0dcc4e88a19085237349ca44bf944a1764a5989fb296a04dc0a784bf10ae458c50354b5944a17649f286590c121dcc39290eb140e127427854b39a1a28929f2d3e5144652cc21489e113a252d44f7836d0992131c5128d0d13f552d6a5985d309c24f9451184a50cb2130c2648149140e0fcc512800d1b0a329c6e989a9137a0474181948ea96719642cb858327ca132451184a5206e28929f2d3e520ca28929f2c6590c5e322450c8d1d0e224f940e58598a7cb10542c74f778cb210a49ca4e2b9c563dda13fc27f019d498e05c812ea05f17ec23f42b58aee498a061c2b527ca030c81754af81722d5214fc24724a206548a684b70b9216ec151942d03ba075c14f94af097952c6110821b05e607eaa57c1430a9a184c10d54ad832a426c2c754ab85ee43d4a54c13b1969529e15e82b3019d4a4e276929309e14b162f892c4a577036c95d54a5823a0bfc8218af91d4d5246a4884bca94710ec668845d00860e1c1ab9316a02b405414954a185fa3a9aa4fc2570ed15276024804702011e3e3c786c3269136666cc9024a9370b046bb5499a8ca1542a4bc5c904ce099495854959e26143c7f680150195524e32994308cdf0c8471a420d8bce3fd4337820ca923194409e8346a91f40fc824c7890de21cd4824548da7fe04a2a45c777074d52264e6948793860dcc4e25485a90a02cc05c8854a90b22e405889eca90719746f14ee3845a08c47714107820e05149fc548185fe0c3459a547f836a4cc28d5c0a12355411e15e9046992f15f42bc8c96a8fb0bdc8b74311a7fe0c4295dc0b101fe4aec806547b8eee0eaa6d6c6231b593e7e22584491f3d4cbe0aa8ef4a08f17ec0dc9047265e03bc2e59167829211f24b1c5810afa258a243c4d922ce121a6b5c4ab1ad61222646cc4d19190d9e1b383f4a753196469852978afa15dc5f8519d83264672651c2ff194546069d49251195e371c94b4c7781d6098c8c044b38a0a12ca633c25b056a332a3a3cc770e8e176c63385c30bbe1d1c548832918ed310e2bd8c428e8f31dc3a385d70c9e13242954c778e8e31daa3cc3a328ef06e42a94c778bb231dca3acc750aee31eaa38c60b01fe504e352877aa34318943159412a227142c1d2854e98ef17642ef8a9b0bb649fc63b47478bba176c2ef85d90b4a175ca388c47153631dca3a8a0b18f646842e88505213637340bb804503724f140c593dd12d2007c4b780f5222609c49c686190dba0bf43a38b049db73d2c79982d71db546862ec91a0a8eb177c2ec8a9b056617642ed8c770bbe2a6c2eb825b037241d2a39c2f903221d8aa38c58d0bb6319c2ed85df152a177462083290ebd3c4e00d80170195394605980b113cd393e87f88569c9b3c4c7288e4d03fe393aa37c5bd0b960aa2715c3b3078238aaa36c24f27354e962ea93a49a4b0dec6928460a8d70b1465254698b763302664c4331991404e809901aa8cf15dc58551f78efa3e6c361858323ee0cba9ccc36b1a1929a62be8a688a2b093c28a9398833b06740648286a8cb17242dd82a6a78b065484d4f2f881a1b1a78bc0fb019e37fa42ec85d10da0c1c186886e9e273c4c79782031e2d3c4e10382011e2501f69e2807c85630bd415853e184ba4f82389c02907821c4a2a6c1fb1faa07d22a2c5450a9a17329b5c54326d5518e7ea816b05d951863bb83a89aaf1c646ab400b801606aa389c08f00b10e661cc87130ac9517e07582a88c8319042c743b38766389c1dd8f7087670ecc1db8e2ca8bb0a0481780410199516e2be89e4a5e315fc9784acd96aa2b349cb8b6aa8b315f4419532da65a20d2a10c43b08f94d361239420a65b15fc6f351cb969a0c0c5734f4795562dec17f8b1695972b2c525830d15892b2e1838303146d21b642e932d1121217642e886c95872b2c9a64a4994920c345614ea385e6472a74ccb53017226fa47bc01500f6086a41ac835016202cc47b4835906a02e44164e3781ee373a71ac64d27f110167a38e6c87fb0ff474c43f987f23a8c1ff8e3687f310141fc8e34a8af19342c74d4f86a2353a1c5c0450715015e0438056a8ab010c069545381ca02a2a28c147289f050c054544d845a1a22a25c14f09dd5126274842a90bf053c278485d90ba217a913c0b9244d34066808598946b0c0c1838a3494570c1c515544795022bbc17f8b54a88b15fc2be8932a57f17cc95f50e9a1d21362667cccf019d510e21792e9a5d2113a925c43b249551061e585269f6f34fc7db543f84960772a1ec1b903b550ee1e5854e9ff710c405984509f1b3e4c7fd8f8c9ae335c4739543986f63494696543786f61daa677c4a119dd50d632d8ccea8670f3c2cf505da0ba346a73cc2030402))) (q (q (ReplayFast.packedGroup 6 0xb6452280b9241a0d9452842d986220c0c12884430c56353405c941b0662046c3818701092a1bc47cb84a514fa0b642b5863aa33f0d2c51e511d81722baa527ca4b0aee293a564cac50aee2b227a3cb7b0aee2e0a265c4430996467c88e44918c4a18ac17b82f305f20dfc188849123ea15dc5a18f4714872f744f28ae514e602e412782ff2579124617b82f906fe0c44179862b236e290c59b89b11576093c05c830d04e61b747cb90bd203643542528490a36f0be41bf82f3062246dc5318987145a02e46a651b7a36e4a16252905ca4ab0c1c2f286250dba1b7c7cb87030c6e0cbc925c583244308dc2cc51f59e8e3012188c4430c5647d4188876b06ea0fc290fc57715c1486e2bb820ca3eb47d4315925508860c428fac62b229e0de48fa50fb9ede33421bfd0fb06fe4df431591f588860fc4188437fa1f6453c1bf844305e618ac7ee848f21550dfe87d818d032a12dc1bf82471b1f01eca5842759b1e09d28e9c3030f093d1e265911d0bee050425e4acb95963d1a87dd0fb0afa15e417c91e523a608328f2c62506952be60978af9222546de221862b01aa52cc249519f8bee04fc23e511386064dda87dc4430c5611742478310a1c7269457391cf162942ee2df85b7217543062df90bb8b8a172c87d50aba91a1262052c0a5025141e62ee8433094e1814967846ca0c3467c63c504f8bbe17645474c6d8aee2efa5efcbdf17ea10846364bdf895e10845ef5023989a31f27b7c0bf018a007a644c4a11911396e2f192209c57174c925423d811208f26a7c08d00b926562d989949a4b19748fa4cc38cb651f2655c5fb2225067617c819c873b41e41ce4c5d857250025d8c5fb27b9287e3018a1e974f127c6554a2588764f7a511c40f215519160098644943f176462e4a198bfe4c72508c2ef2509281e1ab836108c527ee5d38bb9095e2ec24f7c04120451e7e0a681ec80171a64865800b0f3d278602080ca937b022486049a9876a353a1d9c3b31c563dba4cac5bb0b921704a3d485791be20f62bf883c897f4a4c6924333865212f2166c12309010836166864d1432288c25f8a11041a26f419989fb0bba3e543bd86b927764442199ca19144612fc50882cd0666129426c87450eea18242ed8e5a866712fc50882cd0bee08344de8a19144619346f084bd143e0bf42ed86090ef61df435c86c309be479419942cd9432288c25f8a11041a26f451282cd198612bc25589fb140e110c8d78995209e27bc4d4862313c2331442b80b327ae32cc22b840309bd26a625f8a11041a26f450c8a23059a289466184af13f612ac50384431352124a827c4bf142208344de8a1914460b345128cc30956281c24f8cab13530b8c4d4900fa69244148124cc3944a12fc50884d91432330c5114a198ca62862803c4af20c1401617f91b69a0316f48144a19869627ec814820d137a12fc50885ed0be628944ca89d1895e4172484c0db28e1240632894908caf49dc2c742bb99864cea106c20d0576286467c94ad1b09083667c82bb143208348c0801300f6195a106d2d3143e19bc4fd85e70b0627441d68393209e288c2af921f208a169c3b88ff5041a11c42528d8b132a036c42b82c91ea5195e85d8d84857712fc50882bb1446195c4fd8901144a12bc95f921a92030aec511865713f6177425f8a110cb634046c58de1132a287c27d91d70ee61c9480284a7140e15fc480900728fa527c4f789a9206602cc18d890910ad401625f8a110576288c6808de1143e438c8eb4d01894a12fc50882bb1446195c9f289fa8caf195c26886570bee44d232bc657059252ac90d465790ae12fc508824b0576288c51285d90cb634042558a07243612fc508865b28fa470c4f7841d0166195a15dd0050bda17c44fd84bf1422289425782bb2435401e32d842f201d0aee25f8a11200e0aec2f28994a57f289425f8a110bb2401a807c9ef086651f45034e5ba5a6287a166c4a5144a17641664d3b87b61ca41ec42cd9a760b3442b8e5b144640a42f98995028e036c09e8eb29cb712fc5088a25201e396c4de500f897e2844512865b201d0b3669d8a25283a288c32982cd257e26f482e8994a83b12fc50893e5a1c63e52924c1430931425e062837d08c1401e8a591c30b06107484b4d3b93f634ec32d8a25097e2844803900f1445340626c87411f2e3402807d025206e1dec2c186b9201e135a69dc4bf142228944de8e5b1a76288a72dce5b256534ee512902d132a34ec92452b3a04a40dc3bd85830d72166c20e84dca5270dec05f80c5237f32bc29351b784ae36528bbc37508b9458e0dc91b6a1ef0b3c2dc44bf897e43dc8328a22a1ef4f9425f8de1143e458c4e8865922ee157c27890f713f60eb495950f782761d7a72dc237222112fe25f94b6991310ec9498d2c897f12fc8358856897f4f9432c8e5b21ee27bc2e984a1194e12fc5118c89143213c47fc8d1d0b7e3f6409b813b05d943dea5b916313a227841b68e5b144a19642e780b308ae4284391872b1b0a27ec7fe86bb194e04d424e8401237e281a72dc9a9283a26f472d8a230cb243daa0eca2522c6274432c94b9143e178425f8a23214227ec1c992fb0b06166411b941d26222652a5cd2f7296f12fc5115363a6c63732a59c13f190611ea8bbd16313a24f94250849d13de2784503836d21d61a6c3bd9045143e) (ReplayFast.packedGroup 6 0x4fe46164ebf84a21adc3598fef1ffa42f416a848909160b7c21c857102b63eba387c5710e1d102611b84a501aa2e6408e825100e2102426d87430dbe1bc416a93ad05bd10262038b8681171c0c38386b50e6a1ae4098848b09b6022c2044e69a75e0cc2733d3c31cdd2ba6455857911c92af62ff84bc8977224c2bc88a0812b02ac3158cd10129085e17982f901aa00c44d18983134217fc17c82f3042e269c25d90e9046e4acc96989ac897712942558de11359085e17c82f3133a1894733930b15d239ba04ac62b05ee0bcc17c8abd01aa00c40958625097617fc10b89a31342267c218809506d6113c39587250d861d0c26c8d13094a26b4188c8270979025617c82f30c0602541884ae9894a12ac17e84bd1359025617982f9042e267c06a89a1086200c44d18095133a48dc2b0869b0e4a1dec3a1904521b613644d3929f1359025617982f9012a04ac8cf84ba842f02e410b4311a29e438a10bc2f30c560bdc17c8abd025612ec18880ef0156180c9c98ad1042e157c2b08ae9278a438a10bc2f306220af430182f91cde0bf488e936d0aee4534871412b8c560bdc17982f902562af4055862519a2356c8d782fd27f2085a55ec0ab133602e46688abc8257035417b91b105f204ac05c89b5023a10c47344ead895618c2734c2570bbe18243b986f1293e39a416f412b8062035417b91b105f218ac312812a9d5318ac9fd412b815604ac6688b50825702ac2ef86090ef61ae43b986f10af204ac08e8b3a82573a9c86a82fd19a22d2c0958ea5925e1362749c9e90956279a734c56f0419399e17c855b0abe2734730c195048e12dc0c68613296115ce2b989aa9cbb02e453b811d283539462638e369c9f2e944ea90031771360e08e8c2301722822674c331220a436a0d0c1a10a4d327e0ef915296d30c0c6a683310e061c0435a8f97207e410c5044b29823a025a069c01b002e034a577cb150aee2c72566c0f501512b06126824f04a2375c514487da66e375c065887d12dd28be2bb8b3091672ca42b08b62911f0ea484c487d86ae4fca436c2d11ccd068665781a1096d19a62b88b508c630474a474031a34200c22b9c0b915d912ee4c180b9145d085e4d680b915dd04ae5b589c116aa52bc5b440e1830e064c00f40df9fba5152018c2f90062334c06f86250c562894065809b19d204f47d540df8c561894a084031898e00c204bce51116602e4427409590da0c44421403185f2033c25d80d508ce0bcc17b862b0c52187c31281fd236613b42788139027618c443e806b012a3afc6c18049012e037c1f98213042e184c7df8f691e6a3c6c7b2815b0061025630f862905ee0bcc25d91b30c4a18ac27684f1027204ec0fe82f901aa18c443e8fbb27aa11ec067862f10ba0a2c2ff82af193e19a404a8f871d5204ac72e83f304263df479d85731c9d025606a84670c663ab4767812b012a0384730869707e6084c83d8f7f1e7e0b5c7d0487d9f764f5423d862f1dbe3b74319885d1dc217fc1578c9f0cd3152c21483a88c6318ac31284f10276033c3348edf1dba39a43188633016202cc43692fb136519a6315862509e204e423d813b019e119c334811d1ca23a4c181830d136a291c5c2888e8cd321b47498e650cd2025c560811f060e4e02436c0b10166267a334cea9090a3f3c75244bb89aa035423382f905e60bdc315861f0c4a419c26391b309da13c409c813b27f24f547dd886d01623eac0678acd1cd23a4c7328ea909762bbc1b2925489770bfc08e8f8f0cd212ea436c8d310fa047476e886d1bae483c45f5293887634b2204c40708121bfa92ad0a11641419e26380d505f20bcc17b862b0c3e18948d984f1027204ec9fc93d51f762704505885b135a4e5c08e89f31dba375c8334fab88763eac696520fa44e2da2476c8ed16424e5c63e4cb186621c0c38286df0eea32c2820ca0b272e216a5b4d0411b2d24be2528d6e911f483c5b48b53125e4e5c447520f8bb2483c442888310de400e21880b92005483e05890af23eb0d9455e51b38c5618948d951b7a36e02cc05889f0a36f22f405c8858a0cf419c4d6519f81564e4a8b5c16d2531454e11b821a922f245c03b50bf85fe3a9a07ece7501fa3ad20f5c56b03d5035626680d4a027055480985771d31404e067820d21fe39ca74cc0cf1bce39ca6bbc8d511b315dc46c4bdd916e15dc45d4b85857e35da59bc57718190b668e78bdc81ab110c31582d901aa04fc6e74a51a2a6444a521c6290c3e15141574873a95e409474c478f8b06524a31dd16b16e1132e57791cf16411246371837f8d4a1ae408183c509bd0c4605c80b110e50b6618882f905e60bdc0fe82d906fe124431584cb241a18ec127878f148602e41394a438d7e49543be8f9316411e3e57791af15d918ee4d691af1355124655e899b017248341b2892e86ff0b6424882f70c560c441bf82f90c761e3c1868b371362294405c84a520261f323c7c62b09962704a578b55241a0d945c2463b85b21244179862b09960c441bf82f905fe18ec52884a514861e3c68d4a5181aa046c09f90bf1f76483a31dd20d05b20bfc31584cb05f246dc6ad8a2685b30bcc17b82f905b226144c1862b099626649a487050eea4834812899685b30bcc188862505b228bc8e7919e85b30c4431584cb0c4a0b6454091cf06962ada16cc2f70622)) (q (ReplayFast.packedGroup 6 0x1ae409a93f509be101c87643119962089c17981fd0c1640ec3b9877b0d6a1ae409a84d909be00ac044840d080e1f0c37f430194562b5a16fc0bf05f20bcc314861f1afa27bc7b78171043508b656e8579162507ae045803101aa0be417982f70c5618a430f862503d608b44d1899b13420b7c4cf843b19a2117418083311ab61c1c4c186b904264f9a180c2fd053e260c1838f93135a1dec2fb840885bf365c65984d91a261cac25289ad0d8617dc188422d8062035417c808b045a280416f89e906021c8c6cb430185f20354018808b05ee07ac11689b705be28044f48431023a3ff485e8955091242fc252898f06261dcc35a8300862715b46629195088e0c4a2b6c9cb208a40945078de114290c4e1d18a0f23ae46045064301826610044ee42df8062035417c822d1402047417b89b703d618ac314861f0876334405f845d018a0b7c1808773062621f47c9898e862732bc8858a0d23ae283a180c6f10e6a3a9c16d898f0b56362466242df85fa0bfc14f898e845b07ac06a82f905ee180c045862b045a26d416f8301094a2da450585f70ada0c4c387456da86e276c2be8a0286034f9c8d8898c85bf035417c82f7045a26d4045862513ce403c6598a0b09b217dc25284bd05fa356c194898c845b07ac01880d505f20bdc045862504590a7e062843b0bfe4fcc43e83570b9245ac7b7422d823a410c35b86b30d761a4439390bd0e961c1c6cb822d1366136425284ab27ce27044c285f7294212f2116d34906620cd417e82ff045a129414f422d845a4f9c6b78998845b262455e822c853f08dc10bc3eb09b507ae01880d505f20bdc04582f30c4a07ac421884f10a2211408e812f0d761a443a5870726920cc442d82fd1d49084e25284d883d70be417b803101aa0bcc31281eb1346266c4d082130e0a1d1419884d91a260bf42528d6f1359084e17982f903d60bdc4cd80d51342022c3ba86a30e4e3e4c30480ff1b2e085c2ed80d7133e269c21d81e883d700c406a82f905ee022c31281eb136e2804a52811d2086263c35986910bfe3ff485e870706624d2417e8a15097a1294244848b0b560b7c2b8820c83d7035417c82f7011607f40b789b50f621ebc8078a0b03d604d406a82f90426137c3a2877525a618242ed8a0484270be406a840713b507ae35b86bb0d221a8c3a587070206136426f8331066a023c2068301212505be08e90430d6e1acc35d87750d463ff485e874b0c12182ca4e810309b2137c2d185a5078a023c254848d05b60b7c03783fb289904ae21d8cd10ed6425c1ba887d1ede25bc0b79330814f04f49f3409582764fe2045c12b1d5200c406a82f9012a0bcc17b829f014e022c0aa8b291dad022e14f812b05e6035405382f901160bdc04a80ab057a3b646b6811d042626d41898f3105ae39ba053c129014e006c0f54313939215842af8a03278a2812052c0a50282332a14fcea901aa0be4189829f0cd2025a14fc2f90062022c75483130ada04ac2ff809505ee26cc80789f30e1e0a7c96989ec853f0be417b89b30c4a176c2ad911113d608dc14f859e8cd30be4018808b1d520c4c2b6812b0bfe035404a82f7016621143f290410e1e0be433492d310a919a617c82f7108a18942ed855b2222214c11b829f0e6115b64f480b310a10c4e8cf812a845b27cc1818e930c6104ae754803101aa0be404582f7012a04ac4c78989131a2614218811d1ad626642fb822d13221c3c2ad92d3132508b6045812b05f23aa44c480d5131a00c44c78095023a10c46b589990bee18949e289930bb6495c252914d097a05147dd41eb8bfe029409f81431b96050452183a8811702ac3158cd1011502de9bb82df05fa19a460d848a81170bdc04580b916a20254045803101aa0bdc05c8b4b169215b437984390b4604ac52285ff0c4a07f451c811d015a02dc3ec87db04a24ddc16f82fd045a079c60d865f09161b3c37c86a903d61e3484783128de7168c17b811d04a22d4451c857105bd15b617b808b017204ac52285ff012a03545a4811d00622d2c1288625183e1d0c3b98873193e1bcc37b86a9091a2d442b686d925a6294a64fc11d26ee0bf460d84d890e7180c17c82f710e5307e378873526ee122417e8c1b894a12ac25e8b5494a7176c5a7408b9836022c05880b90c5602ac6688a52983702e406a862b0156334404a812b05e60bdc3128a77023a39a472e82fd27f2511a5ccc30319d1294e0559393263643fa3f3c7430e06056e0ad8330811702e404546bd8d7a060a3f2c4ab23a51c3e305877b0d721894737815ba7861362045cc1b01aa18ac0558cd1012a04ac312900f011629dc6128b990bfe056c342c60b1cde1dec17e84098d724a8a0adc55f25a6307a045c0951836403c05680b701aa18ac0558cd102560be431281fd023a39a417e8301193e056c52987e70fca393c2ff84bd094a022c75f8335081204c20adc11d1cd20c042b0815b05aa1b8c36f86910d721c0c098933b066a0224342415b823a39a418082510c4a056c30485a30e1e1c0c9de470f8de21cd416f870f0919056e12887730ef61df435a86f10d721b0c09882df26760cd40ad90ec993f0944305918d0ee61df40bb86b50de21b0c09882df066a01c464f4c1b8c5602ac66880950062035476e80b9023a306a76ec0b9012a00c431580ab19a239a417e8a510c4a) (q (ReplayFast.packedGroup 6 0x2aa21a1c57d17e50b7e12880b109ae4af417f8a98825704ac08e8a9919a20bfc055907e825710ec66880ab15f2115455b886b0bee02fc22e81291f4e11fc09c8ed6811301c4265800901aa479414f80c505f218ac314861f0bfe022409588d127f649d2095c6250162135c3e68d4d0dbe1f9c63e4089857a04aa038c0d505e647940048b0309960a7c233862b0c4a07f4038887b05be16ac127825304aa28f42ff80b1081209dc04485710e0d0226058840904ee1f443e98331066a0bf411385730e861d1435a86a3025e04d407f808900563e3c86183430d2e121c1f186488ae7136468984a5097a2c822b8c6a50d221ae433444098dc61b7c35c87e71a262c8216fc0b10fa209cc95e86e30dbe1a9434886b90e0604d419a8089044e0b7c56a933b09b2040c25480510dfd0b7ea1b8aee80e30bcc8f2800908760a7c17c862b0c52187c668845d00e2093c2048a3c80e318ac66880ab0876117417991e50012132c14f82f90c52187c2b88273147a1b8c8c591710d222c8411b81350bee01c416f457188763344204845c825704ac0b744dba02a0cc226bc0b124e9132e730800923ca0bdc5bc857717010b6e08e90be853f479400482f903d7278c10640c5801200c406a82f923ca03145098a0903d612942558de1144d07ae17c800923ca0bcc06289ab01aa282408e82f7137e19dc4d589bf05fa0c0c2e18a26818b0bdc00491e5018a2e042bc8b44818b00248f282f3018a0b6c0f58a3d2316403414f8b2083d7035417991e500120b6c5818031161a07ac062861f09ae2c8426586e30d72344a265c43b0995135e8f2800905e60b6c0f5843b0c3e031414f84cb84e609346a88aee85b7031400480d523ca132c6a682da8997031493a4489a4ea31aa22ad00d202242fa0f5c0c50062002406a91e505e607ac2fd862509122c345818aed08aa1d0c3f38d1311d907ae062800901aa4794179848916062bb422a8703066207ac26590472651115621886df0e4a09dc22a836b0a42373458a44898f9a1b8c36f86910e0604bc08e934905b731f43e6829f8dbe1c0c0f5cdb50661031600480d523ca0be417980b91d5215cc6c1941b1cd236d461e40b799a230aa045c2ff0dde42fa004c0d5018a02dc0f5800901160a7c16d8da882df10ec0b742db85ee157c2b0848909ae047416d44d7a78a2d8a244c2f71cc22dd216dc2f70c4a4f14969824716f6167c2cc84ab083a160c26b91a90e810a7e06280b7001207ac045803101aa0bdc5b0811d053e157c2b08b6f278a2db214fcb61053e17dc12886250f9a0fac36e85a31ffa42f424493c305b50fae84687cc853f46645b9416f88ba3e9c9f940c583d60024128808b0062035431287cd0dba3ff485e816f018a466485b85a30bae1d1c08e82db157e122424682fd094a15c425e8c8a818b02dc2af862501aa022c0f5800902de1f3435f877d0dba42f47fe8251006242bc81285a30bae1d1c08e82db157e122424682fd094a15c425e80c5190d05be3e686e30d724eec6c840b783d6002404580d507d602dc379816f0f9a1b7c38186e30d721a4431283312692410c09a82fd053e29545dc85ff25450a7e3158625286e4a5c54985ff18ea2fbc25e84071b7d05be0f5808b001202dc3e686e30d220fac06a90430c4a0d943e686df0e061b8c35c83312692364417e8c25046e17dc25e84a509b6107439840b787d607ac04582f7016e0d948a481eb011600243e686dd217a035417b825105f218ac314861f0ed633443798a4f0d9e2d8c0b7811d11120b6c17e829e8de7094481e46cf8afa15dc5a146a980ca109205bc0d505ee0fac0f58009011618ac31280b7286e16965918579166102de1b287cd0dba42f47fe82511692169408e85ff016d16963e686e30d3609446cb903d14890fae0f580090062035417b862b07d616945958b61286e400c5a545a583d60024128808b01aa169408e86a88b4b16940f5808b0012094406a86a98e8e36822d2c1eb011600243e686dd217a094416d82fd22262afc37186911ffa0fac018862b0c4a04cc35494370b4a10044aa848b125e30b2354cbc10bee12f4252848b0ae22efa2d2c1eb011600243e686dd217a094416d82fd22263ff4018862b0c4a50dc5e982d9086217dc95243eb83d60024128808b0062035417b862507d62db4632811d0f9a1b743718ffd217a1a4416d90bf222604cc17e8a9d190a17fc25e84a5091610045fb43eb80620bdc2be8b3d0afa07ac004808b00621f3435f877d23ae2fe40f5808b00121f3436e90bd0aee00c406a80c5023a31a2062c25122260b6c17e85c319150026179803100122b6c2bc8b0a801307ac0458009018a0bcc0f5808b05ee47d2062c2f303d6022c17b83eb018a42a451440c585e6022c0f5861f0c560bdc1f5846703fa0a2c2d28ac70bb647043048da10ee61dec56086b50d4a1ae4334886f19a202fc0628caf159119a608180ff025e04d426f808f004e3e3c20389168b4b187c314862b05ee0bcc1f582f90876334422e804310fa1414564456d887633449f98f6f06ae1172204d3e702920a7a1f5c1eb011600260048311866a444438185a520b5002631282370622002413b86e306271ae41f584de801332c4113851d062618242d282730dc61a4435c813514ae136426f840d080e26f400490ec86271dcc3bd86b50dbe) (ReplayFast.packedGroup 6 0xb5c2b08bd304562cac5938bb916692f4e4e589d51772271a16bcb030cfa0af422681b9183e0b5c3a4467d857a06e42fe8bd285af180c15e85fd037209bc6ce822b0cfa0a946008f49218204fc8718f3105ae3b62115c2bd1b3a06e47948d9f0bfa140c07d828b05fa2cf402f910b26fe45f43bb814504c642ec0a08ebd1e6208ac76c4875a45e2efc4658bd710e930ae9178bbf0afe20da59ec1b9287a076411b8177167930960dc82a5164304e477a4b03889a4b8c0dc85fd057a019428181d925ca03ac88c867382760462075c2bd037203ac15241b1837217f40d886730f2b096c15990748ce705542268e9883634b8c0dc85fd01f60af40328503160606c21a8c67316b106c629783b103622354462879511123e542ee842f0ee61dc43928ff51fbe4b4c4718b21095e2be4184846d27720d420d8c52f0762159433586810ea641f40dc82bd00ca50f40ec823702ee4b4c60f81b10e9328745068bb913f106c603282bd25c60ec40dc85fd0a5e0a2c59e82fd036219f470a874912dd307e5b68b5917722dea60dc2bd00ca4f9c09e842497af14746cc4bd384b603ac1554bc582fe05f411387a2868318248e08da10ee6147c2d5834088a710bc05a85dd1f2a1dcc392845323812efe7ca87730e4a2efa5e1c0b10a3a47025dcc42f095e17f45dc4bbf8a363f7a5dccbb90b92519415582fd01ae4fba5dcc5d90bfa45f42a8838f0b0611b4810908e8a270944217851288a7147c2294ba7857a01940a78424971f030400f4b87943a30d44718983162d2e0613182af027e3f525bcc3751edd2da62fe842d0b8e172c8be82af071e035c2384531889a09bc6f383648a07099c9c445018bb6495a008c5310a06140486f80111f7e03725b0c5fd23722be42c182fd29312d2e7ca877b0d4a177497181b9222208dc0eb804f00c604044b78b4981ae50125a2c8c5245e305259ecd61065d2cc61818f9a96534b744944b2191c646e47cd88c50b0651e243dd1110c1238643bd877d10f6017435c86c30cf2137c26c8331044e3cba248c0b1092209ca58ec1b90bfa2bbe12d90748563096c1588aef162b026c1554b0d83724a820dac1b503120762581d2e503b12be6257903695df4b949e34aed895e4f92571cc2f239e285a05ec2c31bb209747e68189032e2b042ea861923564bbc06080bd04ba0bbc7e682c315af065c7ed8dd9013a0332564c319251d28ae1648a2a958309741618d34861b0c349a384ab023a412255fcabf0276425255fc2f528052af632c8fea957346bc5964ab793f612ac25a8ba894bb15dc52e4a7f81b64efa520c0db096a35fa515c65d1b5d0c061808a410602520455c430186020bfc5158a60814b02941f84a3984a2078c51c4a5384c6051c0a18a45a8c60aba521c1431b1528f616494aa94730f84219811d1ffe123242fc4a10c9a132442f4a31894a4f92514c42d2741289e1598ef4940328045694a159bca1232509c43b25dd283e7c8845e94032f145d5889d139a17749ce46698bda19a2136c26d291527de4e690c506c919ce339900093df3a5474e846b1cc527b686c900093d302e4059884693c709741628d3493874adc3a289bf8bba28c24d9c9b3171d144e289851b0b5926f6a2288448c730b0c17a8245032218e24c2c41d130926de4db8b8f0aee2e4a4dbc57d136715e45e149ad829214aa31cc63903ba04241a6493994c2482449c49a38102168401d8462934302ac9f0499f97464bd45e2499b938602e45c3498f8982193c2784985a03a137a4c1c0b5215d25f6497828692ab10bc2d64935894618b2497c5cb2229245e24f8d0691db427c2de911491a30cc42068091044e22f684985810d1121f6127920490f7023488848738b960a0a437c4a109d921ae80582d0909f128466c4845978615ec49a47e784964d0a3f2d111011a040a3edc37b1ff2188c69447d98ba218648f891748fa7194c68e47d18ba6027c22c89ee82c714240b185288f870ca471a47b18292377419547af888e04f423e4735a91227ac1b689de8ae34a342b88a008e471884314834c8e3b196c2cc470f80ea38e237fc03900cd09d698480b904e91be62ee904e8de7128423244199f22118a1a8c351009a106485146cf8d9e3b042098ec48d9f105c2088ec68d2f3dbc23046778c2e1734224c44b0892007a334c64f223604ec27846498726391a31cc2f91b81168e5c88bd706e22ffa2b9c08d0e3a13d22b8ca15096a27da265d2591909122625584a7175d121e7c98f99233511561718ba68813110c23e43e39c723a0c1008e8685bf39e471c42a192de0a8214fc1cd0b3d084609e84bc834312f442e412b834206346e340d58b7e17242a840c592fa4b5a05bc57f0afa05e2052cf1322610256312943080e3099c10840318062002406a91e5053e0bcc0388b0d0c56025424480ab016d02568018c6a811331e42bc8bf280e301c400491e501aa31e42bb8e6118e501c6038811d23ca00241798ae30af22c72038c29f00e202e400480d523ca0bcc93186b71fde1c9c6cb93a7160501c600480d523ca0a7c179807118462bb408e84d70111022e2f084ab0c71022617980d50012479445e84cb15da022415e80a5053e1894a0d8ed1012a30f2044c08b14fd01c6265800901aa479414f80c505e618ac038808905be04aca1b8cd10156418408e84552812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x373a0d7c0eb0096411c0dc8063245e0b5c0d781d90ba606e414582632182052409e81431dae3b9477e822f1dd106be29781b900962ec4075904700c606bc91782d705d2102a0d7c4670516003c07b813b028233c46938d090da63e3c36481ae881710ec2e985fd0f0211e2174c04b208e4f5414e932e853706e407b82a481d7012c0dc83a328f244842c680eb098e0766266869281d72c342e383a31b95012e14d80eb009622740ec82b1935e26e20ecc1d9009603ac44e89c71f2a1dc47fa887503720ac42ec89c70bfa160c7cd82fd06062da4115861904c62e04a02813f05d20bb431493fc845726742b089a480970a6c075822b03b20d4402581b90aa219f481287711fea3e5c31d85d90bfa3e6c93d82fd11662da424e8493092a102c09f90cc8aa3129433e90368683050424a422b81d607640dc822b0682154433ec58305611546812877b0d4a17647cd82fd0aa21e0c44b85611189154681b84a51f360c0c17e90250ef61a943b88f970bb209bc93d85510f0619f42b0887108aa226233ec87708aa233a2a8d1591f360bf4812877b0d4a17643c18437a63622ea1a0c063116a02c465882fd0bba3e54a098782856306e42fe905501aa1542115c22b01d703ac0ec829b009648d444e91fe81d70ac40ec829b009648d40758795068217648e78b4d1246220c0be843686832d544488b5f16f624c4a57817d13d90ac60ec829b009603ac214834105fa0ac48fb9024868319f42ec81b903b20a6c02580eb204a1dec35287951196213c3c183411189232e0ec829b009603ac0dc867d0f2a40943bd86a50bb24564427c78317b919f60ec829b009603ac158c3b10f2a19f4158479588521964437813d109d19f67ca877b0d4a17742268341117e02c48888cb102062f148e0434181720d02226c8e3209a30d2158c8cb245e3062075c2bd01d6019409d8145022d0a6e15c824b29564b1ca1e829b1cfa357a14dc037057206e42fe92e305620a6c0d241d98652170a025c1b90bfa012c0ec867d145e1e544e3844d13a928be57788748cfb076402581b9057a19f443a89c716c227564e585611419271e4e3856113f127164e2856113d521d64ea85611439076602581d9113a44f20ecc04b03b22274106857713f1076643a804b03b228bc90d8aef85664cba517ca1d113b0acc58e41d9a5c617f40dc82bd0a0601940ec92e5230a083231dcb590ac22c9a153cb6d0ac22caa025c04b054e2d642bb8b5c854f0a9c025863b10eb06e422642a79e8e012e153804b10ea22745178c490ac22ea2517c5d9145e15845e18896945f40943bd86b917564cec5f1489da04a1dec35285d90372113444e856118d922760dc88d501624e6c65880ff049a0bf45a4444da04a1dc47fa8f970bb246e472d84af05fa113243ac04b113a21d445acc570ac22eba44ecc850ac22f0243ac2a700963e543bd85dd00c62f0c5e3867381620dfa16bcba50ac230d2031c8e30ac2228a025c2d7054e018c812877d0d86209c1d88155009619ca3c1c0b1273603fc1268b488ce740943bd86a50ee61b7c2ec852f051619cc5e186958aee2322339c565118a1d4c058941f0d2a038c07f404ba04a1dec35287711fea3e5c2ec92e30762012c2fe81b90a5e2da4339878310ea174c6bb88b50b0622740078263280a173409f9116916b17647fa81b928ee03541c7940501ae11c42d5939a913b3e6c181946690eb529c45a80b11ce51e0e2b288d50cd602c434091c102061f943c146738372396c257844d8b0651dc06a838f280a035c2394063854e018c17e8cb106621c143ba8f950162232a031d2e3054e06e4226804f00c625bca0280d70ce619147ca877b0d4a04043a4c57711d5113622682a702aa1bec33986450ba606e42fe85dd1f2a44443b98771046e1b7c7fa81d716d205dc13882d50b560934a0285cd01ae04fc23784a5221e445c58289c3161d19ce4718c5716961774058917a8c8b15dc630445384a205dc671444d809645e216bd32f054f0a9c16b8351089a1584517444d81d60bf45968b6d16b212bc879878d0d72496c59f4351966a15845bd42d7857a0194a1e8247056b0ad459442a7854e08ae11580ea854f03ac17e82bd03720194a1e81d9046e05dc19787030dbe09dc0558672809706e42fe844d05ae012c15c824b29564b1ca1e80370536069412d82f505561914a2e429b84ca06c618e82a680974b4c0d8804b06a20a6c15989af0e910d4602581b105ae114c81287730e4a0d442b0887f20022c9a1a8c3511111114e2298b7a809706c4025829b056608342bb8749943a28344e689f9204a1a743bd429b836206e42fe8aef17a615843a4404b83620b5c0dc85fd160640943be86c3009621d417e829b1f360cbc2c190c90aa315442a985b3291521d65818bb910ea45646244875889a2d14812877b245e1a7444e404b85ae2c0c812877d0d861dcc36f81b90a5e0a2c794804b02c206bc865887505fa2cf47cd8785065e3ef420d8fa31ca521d616b8b03204a1dc47fa81b90bfa50a41528c011e920e3c06b88750606437c5794b03977e48bc47141b1a5a606c2229c89108a62d7a0d8c1b105ae2c0c159921b037217f443a832317712efe9178bbf11952ee643a8b8118552c0e2fe81b9184a2c0c12d90d096070b5c226901285af03ac18e92d3160619f407582bd0372) (ReplayFast.packedGroup 6 0x3052057c0fb0186176c14591cf015e12bc26c87430e8a1d0439286d11f2e0372057c08f13f251cc11d401181f6023c04980c3051608e40578011143a51cc91540af8516023c061809301f608e4008808f015e51cc04780bb0606352411dc9590b022f8a05dd473011e24642bd8b12815f351c4d240118bb608ec58b8825104630d462b825106ca10bc7ca80bb015e1dcc3b887691fea004211dd00f15ce2bcc257842f0e5a2be211cc0930186023c4418b7b16b212bc2804093811e08e41318093190a309c14c88d50476283415981691bb20bc40cb818901565174695840f18c908ee9178c26812708ec11c82630186176c047809311c630d49178609143a1dcc159816905e21c940cb818928ba3fec2078c748127112411d82390186176c2af808f096211d413184670516133430487730ef61c9435286b909be144c1598dd905e202aca2e80ff0206115c04980e320da1c4a289c7b3012113361318853056605a41788737032e0624a2e840f119d12c629884759006024445b4449847608e4131808f11062dec5a691cf13720acc0b482f1032e062439b8b6328ba103e00d8323284508ee14c8239811e220c11c8b07190a403c5b642398186176c2af808f1106103c2248b7b104a208c5c3925728e6182488889770ef6160411d82390d72137c20686888893176c2af84750892403c3e58090889312c443b885306063ab496488cf094a1122258d00f15ce48bc43b44758bb6220c4448ac5169a260c4dc94731651112615985ff0812096c07a813f23e65172207c0c30abe023c441804b12622f1c5698b2d0606103c4e68c671d5a05040a48bb3284e348c266440f973a09bc4fb40c3811e012c6498c7f01862bb462840c38186174c047804b081e2c441318619192631fc4418b750ff217fc1bf88dd0892409450b877b056605a46ec86a5031202ac06081550206355c04883c31de11126441804b16ea1fe4812877b0ce602421bfc5d318364f9c9f984750751030e047804b081e2c4413186191926176463f8883185e473c50b82b302d237641789473032e0624055873712e231bc224837f0186407c628437f96ea176440e87f911ba4094659911124ae16043bd84df047608e4258837f0d11030e2ff85d50186319c3bb82fd259633fa207c08f0096220c5ba900f19250c3e2c08bfe811f012c2ad82350ab6012ca05808f0ac2156c025840f0ff20244187440f811e156c441804b111624ac2ec8bc2861f15f4455408f8ab6012c04782358afa302208ec4490901023e025855b2816248c047811d0bb2012c14c8065057a03ec2b0855b061e12bc07d87f91f2a2be470c87850ef64ee411a804700ba1ae433c89490d8d0c3e3fc880b10f50a6615e85ff18ed0476441804b0ab615dc5be408f9246156c0258931011e321c025855b1052220c5bf8a1f00ca0af407d87f90ac221ea047c9231262012c2ad808f204a1df4361877b0d7204748078b08823b33cc9a48af4811f220c49182bd00ca24c42b0855b00962b1c5b78b5b0a262d3c047813d26f5023e56384af0fbe1fe44ce8e2f16ca18c408e9109061e0a64207808f0afa1a22289c5d90ab6220c0258513125715fc4dd947312552676887813f026e045a498c065057a109409d813d270d248e025855b0ac2220c5978bbd12462f22396c5330e5922f62ec9111046e1aaa048d0250ef61a94a4e877d0d861ae42ec84d909be444419884b101220c2445e4923a04a1df4361877b0d72176426c857f09be444419884b10afa0c2436d48cb8ede088245ac2ef062e4b9a459c65b0b2643c244ec2b9049605440f64883863a33e402582b9049607b409e8d8b0b1d21c621d8482909f2f1c2af8c928997132c6324787887a127c855809d09311e0e8a585831f360bf40a89196899b110c2668dca8f0325dc03a8c048da7174c2e6861d08bd19f632c886e80c301841be83d68c6f46f4213450d86ea0da2237c5d31f224cfa153cc97054d037606e8e5a88170dac7ef40dda06610bc7ef93b708da11bc06e8fc113510d4664b8c04854f0b644f2429b9826423a117cb6d27e22d8a115c65909c2165a0ecc0c9171d06c628685c70a163dbc22f41af88760e1c23040eb8a9603dc81740d5a7b6117a025c5fd0372012c5d880d50572092c0ea943d006e25bc0d840d5809606e407581af113a0ac406a85830b1a21d48078f9b04560bf411740d58372154c06a804b01d622740d785fd0536102c9698874835f4b4c02580eb037217f40d7835103b206bc153804b208e03ac23b8351204a1dc47cb85d903722ec42c1863705fa003c33e88b3234e1a4c2e9843b144a4a4c4b7912325dd1a4e5928561169919f61f88786854f03ac1a885fd0372012c15381d981aa154c20581d88c7717642558fe48aa3188c2cc44779112158443f42a781d60a9c02590250ee23e5c2c1903727e2129445984431c6d06be0d784770096131c14d4477835e012c82380eb03722ec42c184771f360bf4181822f0aa248bc24a91cb0ac22b42117c263045d1546438856110ed11de0318477092b28941c3929288ef48bc16b440b894a11dc9d9429b8536012a0d7c04b037206bc2a980d50bfa0a6c23b82e982920aba14dc1b903b34c642e38e36835f012c0dc8583035e3e6c17e81d9045f03dca0241d98096160c81b84a51f360bf42e5829b053a)) (q (ReplayFast.packedGroup 6 0xaaa06ec0f701b903ae07586768d5315e42bd81788cef012c32c801126c64e52075c011096e012c9b19379007214a431880df06d60d6c7d48a190cee0af4075897e8cef2c849b6810f027637fc1bf4513863a2272087c14f021d03ae33b902481bb17fc075404b81ba012c0089181002649447c8837b0a26039c7d6839508c1144e06e804b0022525c8c0801b24ee0dec00992511f2233042dd84b7271a459c289427f80ca0af40ee40dd80223984025801104fe03740aa8a270375144e25b8dd1039e144a33bc773061e1b42289c527096e37442dd93848377361408ad1cf23d10376025801100ca0af406e8247032a077206ec04b0022460407382bd00ca037408a81bb022d045602580112302037428982bd00ca039c00d841d1ba204541b580ab0da21d0c26f92648a27039c15e85ff0f5e1aa2248c6d1207109fe8c094970572092c9e5831d21ea39f40f6827f027204dca3780a881bb012c008918100264944a4b85d11b9a17f484d8505037249fc9e28b0d06d619dc2488fb52032160ca2085131aa210b406e897e855b371c8df4005847e001415686d68da31c9422b91e88d1318243b9872508ae47047eb820c8cf70f4408c8139022916962278431085e27d42d58274889f412c22745138c3642c42cf4491879a070c80c40dda04a40dc3b98d0b1825017e26689e480970044025805f0a0218c42d280dd26c212443f68bc917821fbc2ed81b48923157c28988e7190e1d143ba8cad092118c692882b304b606647d68529050a141c0ec93a28b4b004402f804b0a02055492886310b4a19ec344937d26ea3e4400f86730da2226c3f587e91396009c5d446d1a04a1dec35c87730d6a136404884af112d1a26344889b173648bc4e54689819e40943b986b5012222544f48e7281d70d6c075847f0a4e0d5c23a467ba04a1dcc35a8bbd0122227a318c01100be012c280815524a2157c318937d26ea3e4400f867307563c1403383bd1c1519ce2ff938e8c63055406794851ce5140632d87e680bf004492882bd00be4df49ba8f911ede25bc00f80e70a0202a2289c55f190e4cec6044501826e044a200c4d909be344c5ef405f802214c4025805f26c20b6428985790abe2f3202fc0110a62012c02f82bd0a0218c433980170a0e149c8a68d1f06ae02047ab8f511ca614cc2009037171212bc5c646738c620eac7a885330b1e3d7a318cb9f239e273a02fc011057a140402f85070a4e0d5c7a883b908563d6202fc3ab1ea20ed41de8f4d1c32017c1c2450186b60af4077936501d614041ab85268a63096c1ae4513a39e30da280c35b08ea4db417e8785094a0ea467e44cd8af2083223ac5270e9e14a21cac09b019601041ca43ef8bfe10ec36943378cb60bf419b92691f350e5625b8529070232ba1bfc37f0abe22e442a9159118d0dfe423889722b22252187c8350af6440a0ddc1bb0b1e166a0ddc13b26dd03ae283888e81bb2dfc2af8b34809700442fe8dcd21361414022804b01ba4df48ad81bb0386000423740dda6c60042025c0111b9a426c02285050ba2411c025937d087637541f7933f0c364d0c03381b92161012e1c2835b176203ac65540118022196402580b78bf20ca426484bc809703741bf8011016e12842e986591106012c301879508ea12c4427830f28e6091c65385991402160c2af8394896310ec72840dd86fe02dc008888300960374236884f08ea12842e98659061e091c65385990b060e542af89b6872b2cc4588430f861e157c422437f8ac2156c05b801100961e541ca40dd89422e9c0b740b7816e00441bf92351106012c258846d165222f406e44b1816e00441bf8429246a2e9c25884cd0566140417e86591ca61e048fd8f9a8a03096c1598ba70852196467d80f528ba18ac46d44cd9bce033c71c84cd11fe48bc4a7807517a913364548075107512c62d090a507b511b6214900b0e5232e205bc01106fe48d405b437f88da0dfc2af89b286ff012c236837e88eb2dd42af8b2c88db1584025855b072b15f45c843098af22ffa008c309002208e205dc579115100460088309017617e4326839508ea11b462944758bf21934236857917c511b67ca877b0efa112635c86c302b5103e8e78d68872b1f0c00840bb861202ea1bfcae328e60c3e18789708613156c02582998afa15dc603408f9fda4cda013cf950efa1b0c19883090ef61a943b88ff50ee61b7c2ed80b12736507c08187e523824fd42d580270cf61c341ca84b908d90046047801104732fdc2bc8c80818734445bc924e8023030c2ed855f011e220c0088b7b104a208c0dac6090efa1b0c3bd86b909b2137c46891108123295c04840118022220c0aa81b50186176c02586090ef61df435c86c306621364319858f1e21004602582990c320044131837f057a06d4061808f0bb6157c57680fb1012201c11c8baa853306d415e80c30bb6157c04780fb201e2b4c3e587c90473019443d41b5811e02ee4418b3f012715e45bb4011811e00440498c49184e4564506947324050046049808f002202ec06ec44d18ad02ee04780c30126004405d855f15da202404888c48177220c4448b4d16b202be2578db70dc21362008c08f012600440578c35011e030c2af8bc700ca315c13182bd22b228746ec82f128e606d44df80ab0d6e04bc08d925c815f023c04980af15da) (ReplayFast.packedGroup 6 0x12c928909b02ee37341b592d3002209d4142830d8df218243b987251fbe110c547428580221be422785ab01e109d69698619213605dc6e680450a0a17442fd91750e3209344bf80f1a04a338c6c240638096018c32c92d3213605dc6e6836b00220a1407886f904ea472410684431a1a15ec47c40f19b9a14142fd80f080c7012c969830d0022426c0bb8dcd06d6018c37c83330b0609d41f18443889e472421789fe87c7121c8e4920a866f15ec10643338b3206fc19940638656373428285d10bf64fa403143338b2e3f442a9430d80964f148f4804b278a196c025909b1b9a4b4c2e8830d05de3b540cc824b1b5a184ca248fd901be32d496f928b039e051419b922726a20f8c420430d8096426c0bb8dcd06d600440cc827505af47246c2428584ea0a148e4820c850b15ec8e4890511fa23ec18688f084eb0a1451d827504190a162bd890711de09d6128827481e3174430b80639afa11d2025d2d30022012c078833300c62f1c5d58a591572452ca558583066e2be48cb81511775018e19980f100960044031828514f20b5c60a8693048e0c1c24391b90b0635746134285809603c4199828518ae11348e7840910e90a1602580f10666018c14280110df218243b9872508864ab48d78b3e888746bc5ac428580222a1c1428f9488130be415842858ee61c949568a6a80c7018c14290250ee61dec39286b908110a1617b82850cb6004453c86390885018e32d8a3d0c72018a204d1c3083a52ac17b8285066e465c26f8151189236dc46a43338ac226da078c33301e21ca4298922a81e32afc078439586562b2c7a440f18666012c00886f901e247fc30487730dbe4eac96d40bd83c63e32031c01118ae0b5c43a80630a2a2aaa025d2d3072a012c2ea80bd001217ec0c88247269a08847de81d7036e4204842825d27c200ec8d58545262d0e5605e800900960ac62ea819113c60b149a690c10501012e1ca804b05ae21d4031840900220ac455544098022158453082b18bbe093c6d3404b872a02f402582b10812110e2ec88b728da27aa204c2b1204a091c3bd86b908121d144dc84870b0616642cd8659083a137c4ea4409a04a1dcc3bd86b90e4a17ec8a591c32956160c20e83371bce40dc8cb8d97094a04e40a884df08123192158c011048e176400485fb0c0626444328a79016a469c8e08a9302ee110c1108fbd03ba075c16883372296465c2a58139027a120a025c395017a158481287730dbe18c402589c51b362252025c6310e6e46bc23b82b1016a012a39bd0250ef61ae42b091c3083a137c3c18c6c872b0e5416b91cf10e918c62b0801114b90e561ca8737235e02f41ca86310e6e2d341588745a04a1dcc36f93aa8e6f00444c886c9a39e29e2318c00905090e5605e8009002215841428a5d235e40943b986df0d264eac1584285a956092432d8337029a0d2205ec0bd066648aa05ec28506660e5405e8630872b2afc00880f1072a1b22394c01101e11b2649491b112310e562bd8b7723622c4a142c28510ea48ac008856112710a161428395066618c21cac2fd27a23e6a199c56128890a161ca8285288a0cca1cac285072918c600880f10a6346bc59443958ac20cce8ff801101e2093c2ec8de71b410a1607d852f00220ccc0739445139a0a1452c433381f614bc008856101ce03c48ff8285a04a1dc43738f970ee61b7c233824f239209cc594919b19aa3f849a986c91f8503c6487857b154d039e164824b0f3d012e12792808023004402580f101ce0dec2fc864d292e12dc194938d028e12f2073c0111cc20044078863101ce012c2fc86150ba24dd49be925112de007c7c8872d0b9a0ccc2928461072a0a12199d25103ea19342fc84b70a625144199453188b60274818942b05f50a16194938c81e3012c07882b3002206642fc825b050a14c47d68043019a026c39440f1809602dc025832900960044078864d0bf212f439b804b01ce03c4396932f0c9a072c9a14737a92e051c9c6472d85721c4e18f8d8b049604f40f646e18eba075a078c04b0652012c00885290b92171c37091810e2603c48c0864d0bf2513c25e4713802202ac7308d8506ca47a2370c04b0c9a17e425e81470096004429486e10b9219342fc82af038a4d0a370c64d0bf212f40a3936c81cf012c07380b78c9e02da073c2bd0096004438986e10336062c2fc9497055a039c394c32905511b8602586e100211c4e02580110dc2193415e85f90e260ca499384bc8e2706fc9a146e1857a17e429485c90652517a368c50520320d5c8ad4179a6b205e42bc892c8cef111c339451386f601946638dd0896349440cd801e853b3e4407540f78142034206ecb5f16d6270c5b9404b8022012c06e86ab0852525c07b8659272903de8c085fd213606e40e580f681bb004473080dc81d73dbc88a40dd8022012c06e8631053a4df4289937524a23e44075801f222a19640fa83f11ede1c5404e84b10b1e0c8c2cc82fb037e42c49d444b1801e48ec17d93a8853b49449be9375003e25bc7c885130a5217042dd93a905f60c8c14e911486ff1aa4603858112f10a7604d809d148903ae28284b126fd03760088e610022012c9b180eb0cb20374828410f853a1db206ec011033618c40df81cd0396037433b852701be2c8408782a506fe04ec78b46778b9216ec65780f781e2))) (q (q (ReplayFast.packedGroup 6 0x4aac1d192d5282a0854a2a919d044219ec0e09338858748d412382f72296470ca55865b05860b5c17a81fb0c320c648cb88b3027a3f5417185cb0b6e120449a42f5802a061c8a142d785ee45844a04261864e04820d1c20f1d4505e66f38e8c82430bcc00d801302424a22091c30d04e904562c7914a81e709ac22380f3024202a2048c123012200cc1669265002204540198091024619340d191e31982171c130837f0b7618243bd877d089205e2130c2611c690b3621484c90cf909862fb814504c1068e0198123012219348f18cc106f616ec25b8321226a04f4945862b1a51048e048864d022a00cc8f1812308521a7c355918108da004c26484ed1a7613bc31581cd03a204ec09c81370ea24e0c25e418f839a0f6a091c0910066478c8c0801b07e249440fa8011022a048c0d1818f094640c417d81991f5a14a41b585c70b760b341bf80110c121dcc8f481790e4a123c8758a8323622bc2166c0f304c3134423e41a384d60c9c09082ec831f112c26782cc8247478c019809105ae06ec30a8261286a0bd425184cf226a16ec29485270346063c13e8377055a0fc409142f58c9a0c8430a826105ea50d46d98ccd12020d1c25181a3019a16f409b801b07191a7e21484c50ebe04ec2774693864e38d233ac0110bbe176c53d91cf13250dfe2ed837e84c3172412f826125610b5e08a803300221a4a048c033022a3ddc0484235846a324a048c97f0066045434f801122d2478c1bd8fad096e05dc33a84bf002218243b986b500660ec40bc926505ae1aa404888688e5309ac394469f8d3e00cc8f191e92302494413591cf1b0a1ca6178819924ba02749f0469f92fe19d4008811522d205e48d786090efa1b0c00886a9269228ea349c065059218e233ac115279118e612581dd21f2076a1c6c65b07e2120409e838c8c630df41ba933c8abf17ec1d1853188764c5a28ac149028a11ea08ac60f0229123e3928fdf23d1048e7cf812326961202243c11b235a4f82241c483121e15dc48844838af615fc553447984ba0bc40b4847902823f6a23cc25d05e205a47ec82e4836315442cd845f08ca06c42de943a822b361401991e324ee0452120d0b90481113e1648dbc8847242c2bf8a78858b0be49a68191048e3e2c11081d703aa0b147de437f8bba177c54443098b0215e44bc40bd980e02f453640338612398401989b6861300cc07340bd928a2d0405e8ade806700cc7308308806700cc2af837e866702e491143098abe15840198309191d00ce19993c5006626da20fc1f11d450cce01980e685631e1c68840e781ce24cc2bc893681cf15ec2c08b92818f19d494a40a586f2097c0ec404b9f261df4361877b0d72177c19883052222137c211841f212500ce05293c50096174c05280330942196465392d30022031c19582470b32160c22786f90106039c0c381931f2205dc0088561159644540558f9b238221d2073c04b0942196400892d30ba6329c19582470106113c30180e70561020e9d2934d01060032158c33305a252c40db81d481cf091c25080e7003a005c6c740e7874e039c95487392625039ea588f6f0c261192063c659009612842e98cc31ba60fcc0068151276900ce05293c5014a00cc0c880a500660be402585d301ce186412e93e1033a031c123934d044207c47de8f9103ae151430990ac81e3174c50940e7814a00cc17c8247269a0ac411090811f7a075a019c0e70ac20294969804b002203c423c86f90c121dcc3b886df1f2e00cc0bb8483238202ac2478583090e423c11784a508a9121e4b98aaa845f3e6c847822f060e121a247c18703263e44123855108bd120e0088991137221d44ea9261138d00ce052801101ce11e407882f3048e012c3018219044207c419984830065121e8dd8a9c80670e9c7b780331f221136941844d003d00ce01f8033085639c47128e23077e38a2241c01700f511e6052804b0bf6091ca5184018c464d0a199c2d11f7a0772078c0a501ce1584969801115960ccc2c18f9b01e10cce123842b0b3503c6008915716f5039e07380a481d707ec03d821c81cf10ac8e140a58096478c84d8401014a3f640cc937d1b9a0e0400892d30c06196484d80e7066603c494186190942174c92884b11f2203ac9b582d102424c341768593029204ec34f40f186560bec00793a881cf37341c0937d21364b4c28285fb0876334c3e887d906564fa2052c40123c636ac84d804b0ba61284a418dcd02ee11d424780e7014a0b5c969801101e22a3c4cc8a9b147e29cc4898a39156903c684d8177002203c435493b11b090296250843d27fe0292073cd250292039a23ac659089f131c6444401a3c6426c0cc85010c0610040aa801105a23bd2200d1e3009610049be8dcd07024a0c84d925109623dbc7c8844d8242514a200d1e3213606648f1909b02ee0b5c8f192d300221404025844f08ea00448f192d30a02012c227844d0bb211e42c1926502f24ccc69f840088f3012c9be83a7085647b2226cdcd091e113223ac01125a60cac282909b02ee4df423a447788561cca23ac00f1c560934078444f94e61604489444d887a127c92484928887492c98143e38bbe51b41f188de814b128421e80a509310f8e2ef946d0175018e0678e388097012c9e28062850b11e40a3902e84eb27cc8e48a8080c747a40258dab00c6) (ReplayFast.packedGroup 6 0x11b61918a528833187c20c40f788b203da170c2e12175001e0268006889b026449d44498be2528a220c5eb225910fe2ef946c8833189466743ff8af226c21d1c22f072b180c168838d80063d721a0c659194d0c9e021875085eb02ac08142e3800629f448488ba85af1d7c262814527a908be3078247045e183c0c893e105f2232a135c3f10f0d097e69a825f03f64d32130c37106de2292117c22f0c1d08c609d90f48363037469641698006052e0aa8f0e824707649728288823b2dc462590051615045e06d910d1b29045656b8168820f10fc98240dd86fa0dd40ec8f9122290246983808781f2199c220911480c3295c0da40578c1244443b982370d6a481c1104055833612ca019c2f7048a28aa016cdd1087e34b2010c1190136045a005c8e310ca0c1c4444003802202440308185000500261bd84b68007024403082470006167ca2b859a80070244030800305ee091c08e8114800700cc0489235048e018401085d30022180c73081b10246064c0c38f910006187c3158009054e117c04a8fed013602740aa809f0c0218f431f814a800700840488603002200cc03082470362048c0c981871f2200f42c8918922de3e2c2c781fb07e6098407083750006076c03280cb08c1000e0108033012203841ba832700c200447c581870326091c0fe83b10c060b440e780fb01ba041c321826b00aa015c0058023010e09d40018eae801708c47038e031bee37f4016828f00161a1a02bce3b1c8237a46b2800280ab38fc02b82271aca08fc36b8dfb218e015202bcf251c26015c791426b812207f401983b104d509d611287a284d738047228efb1df2015e1ff80568363024401980611cc2091c01085d30022180c2cc855126aa186c326821905ea46240c98f91054e3e2c22f80951fda0b4404f81db0c020f443b540dd9f2211841ba844c80c302441238061284a037423681b103221d5c24041b1812200cc0309425048e037423691c30022180c01e827481bb00cc0488061284a091c01080dd03224d3412e819d1b9208840f8801f0eae0e841ba83d481bb024412380610b36160c2cf8623006650948e1923525a6008400886030362064c0c38f910abe1be4153826b02424d5c17e83410c123e6c3be86c301b90a9e7c880950196007c1ba8418812b025422f41b1a7ee299c2a5886a80c302440d8822f00c20bdc12382d705ea07ea117c2f9054d018600881b101224b4c1958033246a00843018061032600f40c38f9108da18ac004845f012a05540658f130cce02741f8814b0f0e134a04ad1771edd0186123827527ee02540db854b296201ec3ab806105a207720d8c0330122091c01082f30362452c16b8ac106320bd4459838d0a9a08842e5807b007e1dbc23041b181220bcc12380210362064412e819d228506c600880330042024412382f305ea06c40c9838d027605140a482e3072a08ba06ec33101b90e567c89145017e3dbc88583a10a190e360c98f9105e60484070910b07420dd41b483f3018643bc48b41b1848e00443018a6704424fdc168807b0ede01842a581b0861b0e8c99c42c3a376132a153c247032208849a685d521821dbc14340a98b8e17242dd80a9028e051425e429985321afc3be86090537177c2ed8aa485330b544b98a3684334fdc7c58218823b0c8416b82f5232e1b940fd402180220244730802125a604740c2c24705f206149a642858eae075a08ec091048e00cc73080210c9a167c20e92d3246a0472091d3f71f1623dc0de411d8cea0472010c09100660b0c010812284eb420c9fb422f8c060b44114d235265d06167c581910dc105761d185fb0509048e0488247030a048c2ea82f9269a0644860815c82470244301801105a2048c04a80090b061be434f851d07290616048824705e6048c12e819102bb232c14341238066024491a81550c06091c00882d1019e299c0bb812304ea489c73641238bb2004430182d10246146c2bb91030d11048e06781551bce39b2010c033012248d412380210b1e166c20e801122d20476304877b0d720a6426f8238804302441c6824705e60bd4019923500ca51ac161830d004205dc0c9815d0b0600440919037094a0b8c0c281250239061600886f90c121dc47cb822f0536146c2d2415d804200cc048838d05e60c34123923500ca51ac2cd8551030a05dc008815d0247048c28d8350830b142c1d080d30a9e154c87085bd03824d5c33d934e82bb05dc17983f101c2112409082fd0f0a15c472b8c12804300cc04882c3071a0bcc186824700ca51ac07d81d7044201ec01f801700420fc40ae854b2829057629780110df218243b987710dce0a9c04882470aa2075c0d3803303fa0ec40ae8185045111260928449092e172c9ab42299e3a3c5470782290f4506161d8851b0aca19ac340805b1c210576008851d0aca1d5433181850306094c0ae8769085a1124354930116991aa67f086c88893049424c438d8122091c224838d0122091c2adc58f26a91126019809108920b0c123838d0066024400886f900ca51ac04a85830ab605dc34fc69f1f360a9a34fc011159615f428d85770d122f6405c820c8ab7024404a803300ca091c0eb81b70a965054a584481a106075a236c24720ed112e10e818703f51126048824700120e3617a834783f6462214cc55b05310c36032946b048e)) (q (ReplayFast.packedGroup 6 0x16e013800300b603740acc5df0c0a1dcc1ff86df2756477206ed2770a25016e0138003056a03740fe83b101f601941238eab1c623d14012805b011a090a061c0c304d2107a06ec0ab0bbe000c30387730dbe037208bc43d268903762bb900d137102ee2bb88528147455461840818b7a446a013c027010202ec73081168103020401381688103009c730811c804f020405181590302009c8f180dd23620a6206ec1990a52141c9288fad01ba4e8c9f040278006009c23a814a833b25b499d89468303028c040926682b3028c00185df010218143b986df03a5028e040802701460e540ac81910062000c2ef86050efa1b0c8d7833105fa38d461d88eb0166015a0acc0270bbe0204051839502b2398400186050efa1b0c6e1922c82b310ec9a681910baa00c430a85f702e2015c05593e103f5028e0408e61231d02062ef83950102066425b836b1cc2028c00181590af615e48f48491016620ca0acc1990a52141c928857b0af2328c0ec93e11229028e0408e61012315ec1ef4081872a477c1178184805b0edc70d4027804e00b40408a7d10d241345454081872a08bc1bf802d004e000c30287730e4a02040488c17119202cc22b836b1f5902461ca80810332000c117837f005a18143b886e7004e02449578df28123066400188bb16a2401424b8aea810300b4048926d005a024442b8003072a08bc1bf8605004e1dcc048808123cd0246013802d072a08bc001837f0c0a028c0ac800306fe18143bd86a50ee6064417c8247269a3e2c0eb8f2d009e0244766828d051e3db40c082e111920bd41434181885e036c3b488e509f6237a0acc00306fe18143b886e7032222ec60b900515d64f8405582e281471dcc3928b51111a36dc5ae409181f204fc0a280a300321532016c02d012215e45324091800600b41ca822f033a05641bf86050ee61c94048848282b309bc0fe8191048e4d347c58f211e5a3d140ac822503561b14331857703010676016802702eb15e4531402d805a02ec730857b0af224f206ec729230102ee1ca822f030a478a016c027072a08bc0168f930ee61c940018437012210bc7c987730bbe02ec06e8257293e427427e88dc81bb15dc43b40bb9f261dcc3928577206602ac2bd93e1032220ea048c40b1f59020e2bd882c805b000c06d802d1d9902063928db680c315e459c402d82723c3a013c081004e0dec3018003074600b40aa8090804f020c04083b107460dfc00186050ee602ec0da87bd0f762ab44348a8b1cde0bf40308aa10e122ad4807802714760834893848304ba34d40ce81f101ba05d2030c6b500c106d6041811d8aee491a05dc083149d024677b8fad05a1020e00180810106180c1d1802d02aa3bdc1688199001100b61bd802d096e073c7ae40838106477c04083b107460dfc048811d16ee237c410881f017606d4640411d81060ad41d1837f0102020c04883b1000618143be86c30ef61a9419a8331060a20f400180db12120404012857f0f4502ee043800301b63b32048c3b1101a203c5ae91af036a31841668c4a810702ec30180030746020408e808305a20dfc30287730dbe077c04881551ded024604883e310a5077e4fc8d9b118902ee2bb811c81070be40c88dc901f2020c0ef85771112036c0f1408383220be404185770176372407c80db03f2055475a41f992fa02ac484408387620dfc30287730d6a020c2bb880700c2312208ec11d0c060b441148080823b0be40c88dc901f2047498a81e381060554759411d874602040c881e305f20dfc00186050efa1b0c3b88ff50dce1dcc35a808323620474055833105fa07e208ed3e1050e21e408e8fe90c62245c58041f98006242443c9187223d078e1bf80030c0a1dcc35a8b5d1cde328c17e8af7090e447a0bac1911a5a00b47c881c903e205d20efc57716b1074e106926b0b02132a040c0030102180c1688f5c8103074c040929c82d315e494d411794de02f62c089108103000c0a5811702d2074c1d1837f0006181404080bd0af22c8a05ec4a103320e8c00186590a5249442e0899519520bc42bc80bd157607e44908b3903c60e4c79c40818efa1b0c2bc84a10332000c32c93750a52020492885c119520bc40fc8ca3122a0cd411b8e4c822f000c0a5816903a6039c0cc83a306fe000c30287711fea1b9c0ef82c516ba223498a8393022e11cc23882fd094a169c29e85830c66086c5c142c58332000c29485c127520bc46518299a6ba24720efc00318b223945be9005092e2c620b4c16903a6120c0e991df03bd086e327855883bf074c15a8003194639bc30893a905e224742bf8b1283a7398430182c505a24cbc16283a306fe174c32c84a1194e074c0ef821b0af20a642bb886485330dfc9ce8a2c843726442be898683bf0834434939d1475074e30185d30942196465389b7058a0b441d1837f000618143b886e70966074c0bb8577053226944fc89b9200a214a0e9c5d30942196465381d3087e15dc43b91b11111074e3028579048e1dec35287790d1a142c27f850d034e074c0278fbd0436077c8928f8d108639bc14781008a1b14fc1c989d88a1726ec65189a68967000c30287730dbe083425990a9016215f445642c587460b12041c2f90ba619642508ca7273e0cac04144cb887e22b2259c8df1b3608321b0c3ab06c2117224bc9a11211) (ReplayFast.packedGroup 6 0x2940c48197010a3e440d84085814a064423c8043014a2afc0c48191032e1c4404281cd01ba0a0c0608f91020d03060528191008606240cb8711010a073406e82830182048c21d8375073e493c98b85bb07e6111206ec5cb04f2056422f83d122c9021606e82830baa07647c88375043241c404283d6820f0cac0ec8375249e117426986231f66009c56181e51ed5037613c863102b1029605280cd848e299a052c0430502172466091e28087077c021825d1a6a11e2021cca5045e010c14185bf014a032632a849a814b2afc02180a527220372052c32b0272028e0138ac31ddd010e05280430332028c25b4043814a03340218711157e0cac4db802715863d9471083c31ed9029611780a5125e0a0a052c22f09422afc19580c10192041c22e80a5070e0d640068d590483009c195823f95863d22052c0a515fd041e2e58106845f2afc99740dd804e0372114c3a92159037606e88e88437441c63a41f189a607c210cc375073e0f5a0fcc57b193507c60f28f5a810b0e841af83630c0202142e641e5989a323481184a718c5078e2bb88e083bf357c03380350511074e7d38fc8810b00341f4839d037e02120dac65b048106ae2ca84f6833f3f2439d8124833b0fe41fe8e96824b04940ce83bf078238c20cece2d07863e0a0c0cbe9181e12d45f94169a0a626020acc87308c104967b98f71078a389a021c0430711033600d8017019903762bd883e818f2adc4fd84891781030e6db80b3240102f67aa8f2b0a6e3d82051c32705110246657896f1bad017621e811706b2126202dc5dd2499015e0f28df8805f17e49e04027805e009c53780bd1cc200bc0139270805f009c0b48e61023a009e051802700b600bc106805d0bbe009c00180c3282e181c3b9877d0dbe1b0c02b82090b024c0c048885f1819015e017820d049e000c2ef8057216e02aca0b817700ba028c05c80dd12a10176051818100b9030e02b802f24cd01760178057014608342ef80030c0e093c85b80ab0ee61b7c4b9817724ce1dec35c805d0412444202ed1cf12a201740ce80e68147478c02bc12500ad019624e898e80af00bc02b8e610bbe000c30387730dbe08349d580a280af01942ef80570006181c3b986df005e083480680ab282e05dc12785d30942344488a842d01ba177c00186070ee61bc43b483410a2e2c4c16d8c7080cb39840324091a7562f62032c05700ca0244017805700ca00c4001820d282e05dc2ef86070ee21b9c12782970efa1b0c3b986b503fa180c5fd833122da370c17e8237018e30342e18219172502462ef80030c0e1df436183311b860bf471a8c9680cb00bc10685df00ae000c30387730dbe07f4048857d00ca4eac61840918bbe000c30387710dce093c14b877d0d861dec35c87730d6a2fec5f3833122da136426f8305018e12b436d4065804e00bc02b85df0006181c3bd86b90afa3204629933b23624adc4db8b13018631c202bce61231e00be02b802f004e01940ac80910bbe000c303877d0d861dc47cb865912fe057e221919a81230244032ce610bbe019400186070efa1b0c017802700ae05642bc85771b8630120acc4c5289610a42fb92ff0ebe18546bd82d728c21452032c02708120194001815880cb015c23a802e80af00bc00181ab1f261dec3be86b90d86015c93284d91b8639bc252815f12fd015e0d5802f000601940da85791f261dcc37880310efa1b0c0cf91d90bbe370c737805705fa02ac9f08e3515c906d601781ab1f261df4361877b0d72000c2bb857923a213646e18e6f094a057c60240659cc201920afc2fd0bee4f02032c1ab000601940fe85791f261df4361877b0d721dcc2ef81b50aee2fbc5fb87f70fea0cc48b684d9060a137c254815e836b1b7c68880ab201a47320d5c0911cc24402025c49f286d00be017804b0303016c01341258812009a017d1e3005e06042bb91b10249060602589e3004d04962bc8adc80bb0dec867846080970174092804b00ba177c00186070ee6505c0bb857b0af212dc730836b091e24f2025c05d009604967308d84809701742ef80030c0e1dcc36f9417201a05dc055804b01bb44542e38528809700bc001941702ee017400485df0c0e1dc4373824f052e15ec2bc80dd17c21fc40258b8881bb177c01785790006505c0bb805d21360024303877101ba04945fc8bed09fe0586219921c824b15e42bd85df0c0e1dc4373824f052e1dec35c87730d6a136452b84a700962e2a06ec5df005e000ca0b817700ba002430387730dbe4034055849f26be045c08d80dd0bbe181c3b986f1217e1dc4373824f0af215ec14b8acf0f8a012c56d40dd893e049408b406580ca473202ed1cd00ba01968e791da80bb478c02e802f0ba612841a085df0006181c3b986df0aee019406e91b1134903768068a29246101962bc85770ade3e3456e405d805e017403285770af626f43d3896b0f4a012a032c05d005e07f403240c794ae012a032c5790aee26dc8e887f50fee012a02ec02f0006009c07d83b100ca478c0fe82470bbe38c47a2808d00ba19fc336823f060a089406391cc805f009c880805b005d02b69be829c80b70d740cc93e2805f016c88083ff0a22000c2ef86050ef21a343b986df0ee225cc0bb909b201a00bc2bd857916461f5c59c8b4109fe0e4c90e80ad0a7e10d432381610d79)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad47ea82210236471a16dc1df0afa056c019857705b6303432685f900b61f0c5f3405b80b63e5216dc5770afa056c008803321b61df436182e485b30d048f141df85b215f40ef815a85b309e425085d30afa056c00880330122436c3be86c30aee478c5a18341056509e6021857d243615dc8e78bd883bf15dc05b8c0c82f302e413b8521204d056e013803380664b4c0ad803318ba077a0adc09104f2478a093ca0d11aa366c54e40338006049c019809106a100ce0bc8127006602440ad8bf703be02446618bef095648f482b841d21f90a3635a80b102e604d20adc0330122049c021828d02b61332146c24b0cb600cc048812721b616043bd831312d50a0620e84de824f000c0938281051a15f451e88b1087e29cc15c94aa851b0a04048823e8503436c3b986df0aee15f40ef8a3d008652ac15c8280824f05e4021803328b6010c86d87710afa0c7c7cb865b04962774661812682f305e401982c9049636f423b417982f20a3415c801100860244a55832682f30a3415c809105b2010c067817885b3010c146801106b24a443b986b50afa21244eb831f0166481c8ae428d80060b6c021809105b2379c854828d14f10b662bb857d05b2436c3b986df05010b6e0018043227200cc04886070ee61dec35a86b9243628344ef8de705b6137a1acc24b258d0c9e996828d23cd0c7e2bf857d11e900ce12581df05ee457491a80331f7a0c7c18c8480863f19740a88348862f117c06a845d2246032a117c511045d045e24f81168613006c33b43058c56106217cd4690fb50bd621d916685e3012422642d780861c82158ca4323c10a162f1900684f325047c5824b050a45720efc09123c505ae164879e82b708e42078cc302b615e484484ab17dd056e13c8c70824f276c9f891f90c75033696881de8123426c02b405f8b76140c6574057819a015c048864d0006182c3be86c30ef61ae42fc816b1cc2017c1f2409180ae02dc066405f82b6499202dc77d0d861dec35c8bfb02b62d0a02bc2b1001205ac0018091143e18143bd86b9024e015c16b805b06d6017c5fe8c09172e0e4c83c924f17e9017e2bc840309be322a02dca1f0c0a1dec35c82d70ef21a2c02f8c0d18122d1c3ff8801172e15ec1e3805b144645b202fc579193a2f347c48c8a80af049c04882b1001205ac066828b0086000c17884b7143e18143bc868d0d161dcc37886df06d6017c6068ae513ca2fac6048b47172e0b543e6825109fe0f1c1c980b100ae14fc3b383c880bf4c3c1b58a1f0c0a1de434587730dbe017c2bc8c61193a2f3458f83c707261f341fd80ab1a223ed47ba42f1824e0ac425085d1068225fa172cb4305674d2457041279cc2010c0b580030122287c158800907ca14a425b86050ee23fd43bc868d0ee61bc41c08caf024e127c719805d02360acc9ad412781ce049c17882e4824f0c242bc858112b64cd44b2405d824e0172178c57b127a457c4a242e5980e2fc499a8be68123033429482b10012024425b42e388761a5a048c5c101210b1e250816f058d0b6e203813485af2fac627933b175d0b3606f811080c301845ae42b3860629446828f9d0ad60832158ce610377010c0dd427f8006080e15e8f5c82d70acc0048203019a010c001824b057207740b587572169080e15980cd049609fa0b5c2b903aa01fc0b58202812310ec1bc867307020de4048426b85623444927835904d5080e0678f3d1e42397c755820310690ace12582b2850f0a1c48b42b3819a0acc9e584771b160c7c0f6865109ca167a162c43b19a2035416242c799a6289421d82c59e2619cc06542b5862e07ea159c2b901990a760218d848533091484342978dbe494a147c0b9051b364c89d8604851319746b184f0850f3c4c13540cd804e033425b85291af2092c3998507285a00e41e88384850718ac27840cd804e12dc84d824b001249440de80cd05920752140c20d14de366c45642798956422212ecbdb00ea254a121c71903b3059c3bf419183222a342f38aae832317a42f58c5a8313257403a8be88087010c178825d032251cc0c487628323090c0ec40438322010c1218b1d03b1090e969804283af00fc758419180860acc0ec8abf0b8619342c687b0830b08dc64c40cd8dfe075a060c1c30549010e0c280cd008640b406040dd81ba267a066d2b9018306140608c0b03220be4066418584860acc0c242698af223a212fce47077a37b2121c2c70182302a0a0c141028612f2120c01f2356026c23e421985be39da0c4c18903310306060821900223d7211fd2f1245506b60d6811e84332afc159802683b308640ec40a5814a28d452442199cc22afc0138043058e0864117d19118a9086601381f9a32232520efc96317dd076602182c7157e065a0ccc1f5033106c65e58b9507c22eda0ccc2e502823f12042c0851c3a0ef47b1408587860ed470f4043957e010c178832b010a18947d94197804e302a0acc1f912f504562bb8c9a820f16f42dd8368814b2c3c5b982ff1545010e02180a513c611e2052c25f0149037606e810718650296052876523c5029655f811503320292091cae500ea247a08acabf0502009c2e485290189041e1b68371180503761b7837117b5029601380c48087010c052825d1a6a0452052c22f0b720292060cabf004d029655f8240810b009c11f40438086) (ReplayFast.packedGroup 6 0x17242dd85091f5214ac09d8139026e15341f282ed037a0d5206ec6590b2e426c32c80dd086e19042764437a136163c29485bb0cb2084221ac24b083f19642cc909b0b1e132409d8d1922350f6e32c84e909c6063c2ce43d99f9622ba06ec4e301b90c8e191923a87a7175481a43c784960c840f640bb8086262a031d1b700c500ee01d91b48107083405d820d1cc2020a1e0c20d010608342bb825d10a50d8e2cf81cd0a4e4ad41b183c686d3171c2928462803b007400b81a486bb30a44a68e61227d0d5608a8ac306a902f6794853b01790d567938f4a868b4924269431da50e2302180c1e50416086a173c0cf0196028422e42db8086032a15ac565080e159a156cced19d618b2152c2b506890a7e02189ea84bb065404841eb93d2503a0e9c43101721c7a0c2c6c30d760cd40c2813482b31adc3488fef0e0e0b6c13b411582b2398408a8c90834302c41b48d9a833f0ae469c419d9bce082c8db412583a604920c7c04301bb063c0ce865901ba00cc2cf886f2896033c0e58e8c831f19640c780dd00660a7c43781a1008a067a0d0c65901ba00cc14f8124833b1964437818f133615e40f540dd833a068406e41eb841a02e45d041a18cb2167c0e585b881bb06740bb818f0cb213b424e886f03d6144406e825d054a2fcc0d08bda854b15f40f5425da26607ae0f5865910de06740bb818f09da12741528301033a05dc32c886f04ba196443784ed093a063c173831d033a0ab43958d96863b308c5f9836d176d0b9e0ce865909da127443782e7184602e4156872b08ad0b9e32c886f033a0b9c180c0b917b615e41ae42e782ee0ab4395936904bb09dc3718691026a065412e42ad82ee434a152c0dd18e630cc0d0c431017245ca0cec18f0cb221bc0d08d1d096e4de484d8fa7033906860c7865909da18ac43784ef0b060e0c1aa824b034240b48358ff90b72419409c80cf0b7e0744092813702760b9c1e083012581068632c818f10de0e0c06e944b019e46dc74d419d80723f249a0418fa8961964276818f0066127443784ef019e0684355923504960f4c1ed807f026e04e47e781c703a204ec2dc82a5236e21b40ce8e8b1d1e12145f941a18cb221bc067818f00661aac0d083d903a216e41d041a189de1964355824b027604e491a886f019e063c0198357079a1bac18e939105a207148738dcf1a76426c8f1418f8cb213b4315886f09de1aac0c780452896033c0e683d906ae04dc1c5942f0316072c09c813b055a4e449b792891e924e0c0d0418f831e1aaa20cc4af0e16396a208c3b10759103e429840b8afa212216fc0432435086616f82188813005483444078022082a201c5ef09350a4e2f28293264a406a1ffc6df0e4a0ffa18dc2ef063619441a4813714210ffe13985ab24710ff65c4857917590fe616594aa87d32f3c599830315a90f962dd85c926e24db21ead28305d90b0e02182fa809b013403784112115075e02281d68437086c1618c56878f0ebc1ea43b5878e0ed41e18e0482cb059402181a487c70b2469c43df895e350c72d426d84da0e9a1e4c5371de5086e161821a878f3bfc1de8e028783228c43092f910fd0d661ac83aa877f3c4c065896f16290e8e1338ff285cb0ae438982e4874346dc74641b58c5606d21cec6231ae50e5625084f2871300cc062433985ee0ce48c442e1a7e60e7c7b7421d85c20872189c267062503262f980c8863b20fc45780cf236e01fc38742e5863a0b921bfc58504190de62fe8dcd03721b421b4cff102690d7605c8c3885bf38e416f82071cfd0d667898a0685cb092c172855b21e90ad610e822102ca0ad21a8c37113ad0c9e133809b064d05c60b8821e864f06e4908431f84ca51fa189c44715990b960f6813922c502567c8809485b30dac2914239848a113a105c0430006486c2be803302ee15dca0b8a6e82bf118c0adc0410e5e032a02dc73927d900ce02180330122016c0498b3f02be2fdc4ef815b0022082c6028239064e2f8a146c4a505fa00ba11cc0930122016c4ef820b180a1f0c0ad420b82b60044019809100b6024c59f85d921b62e648b6877315ba098c1728943051a082410588a9057a01fc725415f8086024402d809313be056c049809100b6057c05b8c0482bf00cc048805b01262cfc0af8a6b0022436ca5a8add04722f8c8ac8bd50ba6128416c42398122057c535801121b652d456e86190efa1b0c3b986df047209dc16d894300624ea41478bd485b7082419a415f82be02ac05c823917aa2f8c6888bef096a41720afd00d0dba1b7c7cb87030cb2057a11cc0ab0172334c5ea40938086056c2c085790126016c0488313063e0b6c6298c9704720c94518802e85b70244019805b16ee0b6c02d809112d62bb44ac431f812200cc02d809302b60044189857916ee0c7c6298c9704720c9e2fc864d1cce4f9218fd0db296a2c1c5768af2862715e404983130c32016c04891a318a6478c8ac82f3275230c2189c09102b60c4c05b8c96862717642bc815b0626004402d80910c0e52d4589431380b600cc0488b768127024c019802700b602442bc91e305b61f0c1a842db80062e64589826305c9024e019809100b6024a0efc76f1d61016e0ad82db04c6077c2be8011006602442bb91e316860b94606864d0d2617e402d8be685cb0bcc2ec90db19d245b43b982fd046e)) (q (ReplayFast.packedGroup 6 0x11416b41998ca645020c8c6ab085216e497b81d11a75037e02182d0810b021406f8876810b3984417857b10f1017e1738464809b516402684a10a2209bc18b85bd213d013632a851104de12ec1fc8383205a091ca4990a10b3e01343158415075a42b47de919d00cd01368508511070612ec13085cf0682013442e832b1ece017c1f38085075a151c13640f9876a03e20c7c0db1cc9061615e831e830318ac9ab416b85e606120b4ca7f0b564bb20a9c9b71cc2039a0a6c14d078d04a63c7919a82430ae45424119841e4142075c01304920bdc09080ea82270a3c1ae410f832a1f4a07ed13d1cc20cdc47e408182ee00ca032c065098204dc09d80810f4103e67838f01076e383206fc57710f103260218082815b032442d80ad081e008407c40c990b6212406480fd01be216490d8853004249dc4a5810e81bf212417c80de819303244288021081d032642d88470816214c210811310b2194c1a5884d019210641bf885482270aec42340f9a41a03e207ed20d015903e642588510c5e21344a5842f01f203f4329811310a64ba41b98848822721348fe87251fbe0dac6e684b710aa0d8c106841d0b0a106207ec85901fa043e42a800306fe415a07ec8592436214c42693991b9903e6425884d0c5e252c42888470d3a1dec07c902510b103e634e878d1cb6160c20a8855201210748f740df8afa214a064c5050bde14a46e686530da2070420140ad87822162051c8b50415018e1bd84a119de0104173405f8b2610a43ab80671abe0054a58404d8cb2033c26480b70cd213c40a8802705a20e82010c021093a018c66c8021009a0f7424e84c30925013621e835a80430134031865901be10547f580df2622196406f81530a52044c051810f01fa17440108fb5015a03241c2834f01f204a4850860300be01340318511008604640b4816b0ac61d4c8398181077a37c46fa86ed1bd506061c784bb0732296c06d86ce82d714dc735416987fa0ef46f88def0a6e05aa07ec0df02a614a432c841501fa043e81590f881fb028c06f811302a602b402f802121423ed42e880c901fa105407c812907fa0ef4087831d118e14dc70b410f8146037c0898153015a00847da85d1021e03260648145001903f609480df0042105407e839315d2043e055805f00c64d4207ec0a30156008402f806326a212ea07cc12902a602b40898fb501be4284010805f0146013403185d1073610540c788ed019203f40c0810f02d203e47c0410f87262ba207cc46b1d9103267ee90a101f203242f9810e830303f44648579114d04a606f90a1014604a420a83ad1ef504a606f841501be054c29481132142008402f80a3009a018c32c83ad031e23b40c08fdd24f2010c27890651ff218ac30985bf03d6097c09481990b1e068c2cc418f804201340318659008604620c0c0df2142028c1d68ea082d7316462083e117c905a644c88a107c2224a0a9cfe701bd044e06f86591a29037e08980df0042010c03180cf236e39ca06fc091032a010c010804d00c6196406f81199fd6033a089c04d00c62af206fc0030cb20084031804d09e2128402a8eaa81a70af40cb40218cb2008405685bb1ff20084056804d0146196400b85bb0b92018c278862b002a128402f80d3012212dc30993a30222046416482bd01be39840cc40df827e051425e8ac31b01034e0cd8020815b3f1c29440218042149c32c804d00c613c425080a300f6017c02180df022204fc6b84021809a196403184f10942028c9bc862b00be13e42dd85070a1214142928ff9075242b48c980210086072c51582bd004e297c5d18bb713a606440e940218042007a02fc0a3009a018c2e8865900be14a425b85c10b9216ec01c8feb0ed9017e02680630cb20a0c0ca90a5015a073c031805f022604fc202405f814600dc32c81cd008602b40e785b9009a018c27884a11456070c06980df1b9a149c1d4805f028f009c08a8f2907923bda056c0a3009a018c32c8d5f0a5212dc283803905460e541c2407582d201d40c040a3809a10a403c405580860c3a026c06324a2013491486ab285e48d40fa84c90b1e426c6e692f700aa06fc0e583770286052499383d50145013626483f30cb205240068143009a494402180630ba239840fa80ad0b1e051c2cc822b0356439417d85c905d9051e0318ef4815b131c928804d00c6426c6e6841506f2051c77a819b00860b440e780ad05990136263925107e6018c288901704964f2c67c84e1007a066c0ca82890292163c0b5806703ea07042978dcd1fa23c3c00185631dd63bf47848f051dc61b2c6b2804c81bb436c9b3877280c704f403c83dd01ba04ec03140dd8ba24dcc27540798cb2063c2cb406380c6054c03c8043086901e6031832302a60f92031c15101ba065416180dd0cb218ac27684291abe09ec03c83dd001a0c8c2e883d3194e3f6409b813905da48ec2e585b1004e44549c883d900c509ee19180dd04f60cf420f82d1086b494473081f505f604dc91d441f867a0c8c15e83e5804e398460543238cb210548328fe70b72439482840dd8cb2347406e414f85f632a206ec14f0ba2107c06e833f00860b44123852924a207d42e083e509d604dc19182fa87cb037420f833f00860b4484d86590b2e02dc2c740dd87ca010c06e43e5886a107c84d86590b2613940488529096e) (ReplayFast.packedGroup 6 0x1eb416e93d3056e00da060c06b00da341406040d5808a02fc89780c18af21f1205fc01b00de01b437a868f017b15d420a87f8808b0bcc00d802b017a194c690849d1032295c35a91fd008902f600d85790aee043c3fb40a7816a462a03dc0b506b901161a5880e806f1ee418187b6806301ac03690bd00621f7440b8d050f8d00c685e8ffd00d601bc0368cbb091a32dc3ea402b87ee343a00fcd3700371ff42bc882a80330064177831921e9006600d92d3049606d400f94ab0b0e196c07d859f0546373401581d5261a00dc00e8429079e06941f8801925520c342de8345092607c2015c01f01f600aa00fc01b049603ec0ee81db036633e42a48543003e43d40f6862902724e4404f89e0803f04ec77a401b8496196c2cc801b0c721c4c2c7401b849603ec00f832d0496161ca5581f70062429400d81c31e52011419090f50e620f3c7ae85371ea101160e1824b0cb6167c1e7858f017900c607d8d5f01f6092c00fc02b03a9006e08a80031e8239547998db9044608f448d89790dae1b540f390cb216603b479481c31e32024c7d84017806200346548448801b157c00b866f0019005e9e4800da41a003c006837b002d00360218cf50876003400d80410196026c789801f001e1dac311834b01be4a4c12385b10abe453c022876f27d63e2c8bf80df02aa3e9498b847b0bee0604195835504162b2c77740458ed6188c8a0401f8ed6091c67a801b0c46157c3b793eb0cde046200dc24719ea00c4465400d801a1dac67a924f07e602fc311843b27b2425c00d823907c60384082839f020e11fa00dc00d0ed6188c6c3914f002b003c00b400d803600541bd843b212e003401885d302e200cc2f8835280370dd487d801506ea10ec84b803108b6087c06a80f303f5005e0138352802b00341ba843b212e174c00a8167003e3dbc074814f2655005600a80e9017e4e0c0a1847b026e0f34088401586ea0382009c01f25060baa006c00f0c2a186430b861d0ed63ed4006832b087605742c78298801f10ec2ff80171cc201ec00a800f0036011405385c100261b4a053c07b0ba6005c7308015001e006c2ff843b02ce090c0f480f51aad006e3b58cf50c3a01046eb80ef0876029c0f4400f801e005403d8e61002e17fc21d85d3003603046eb82432526010ca4a8463048e1002060c043058e055406081cf0df503066af81b28037003c55f801b0c36067c09d81208037005403d8e61002e17fc21d85d31bae090ca4a801a811f36940e7839a803701ec018843b08c6188c00d400f80f6064c21d80170ba6003c6a98e61070e005403d80c105b60c9c0e5808e818310ec00b85d3001e354c73081ae80370ae4122803d0549003e03d843b0c3a490c060800f003603c40d981c101822ec400740f183864ce2007c5c10bfe003c0a481ef10e103061d2800f029210ec03d861d2486170400b85ff0da6061c1204015802e4fcc9f3801501e20e9406093f30876174c2a292a681e34fcc2e9816f075218747fb4015802a061417040ef8086525200ace61002e17fc018843b0ba633440dc8cf507de18741be80f701e2005206accf506fa007a060c149001d01ee730807b0379029e07a82da80f7005c2ff843b0ba6055c03d80ef29360b04155861b02da15b203dc15719a210ec06a81630027010c00980ca802b143c0ec801502e1005e2e4807b22a2005c03d8162802f005c13282630062029c0e380ef057a10943ab81df0182073410e41c7814e16c40dec03306a5029e67a807b814e01ec132826300623ac4123844a814f0994131803103ad005e1318265014e005c01881d705c633d42d881de814f171401885d3037a34c40e380a702a9071e0de8263057242ec19c8a84837b099c12d81bd19a6139c9f380ca837b196c31182650ada0552060c1cf018106e61ba8cf4836f09c407e4183976e12ec4e984d715a9023e07a8267087617fc9e6845d0c3a375c04783090a821542047c43b08ba187407a85d303d2023a0b1c76b02af188c5c2414f879a4f3207bc013062617fc22380f5028611f2009c14f002603dc02180cf2872428400c923527da0e220a7c5ff04ce03d4223814f08fa05249c6414f802603d42ff93cd079a03dc02180cf06f6053c15c943e829f174c0aa86fb0bfe03d422381e90745004e07b80f504ce006c00980190bfe010c067845b04820b140dc82e881ef0af413380f519f6006c00980190bfe052412040a18c9a010c30a84a3029d017e008860a80570b940154035833a337c670862c805700ac0e490f500560724a54402b80be06f417b82ef03e600d40e381c90086070c69b832d002a055c0b18067214a18940508e39043239ec7428e811d2200ac11e86d70d82060c28f859f07a23a22050c62b033a08c4232405f836e00d431580a10392010c0e1805e8143119401c8a0e80bf426c69b819d1d1900d60e381c9008600d410780a1073a1c8c32d834d0c3e0c1402f840901ee0a8c0de936b197d07c61c681f0814300d4021822b0142032a115c1c7045618ac182845d04630a8c398422b839208c2107c03500863f4a0fac1f51e260ea20fac531019d07ae1d5930f1f7107861c58dd083a703ec06d839308223b0c3338ea0837f02e461b41ab827608420d1c1ab034606fc2bd8636837f255c4b041ab92be15ec9c541a3895e12ac62181e08337))) (q (q (ReplayFast.packedGroup 6 0x34740e58fb28143194c2cc841520ca163a037cbe50af23162004ce610012009a00dd2190036451c0ca8b4c8037006c5a9914701222d3200dd147169a2d440879216802f010c004802724250026037872d00120084194802f099e0282004c00901ee38d426881452841002607b8017020a034c01084bf02aa49dc326937d075e3304004837b00864dd48c08141015200046e881c3077e051a00bc0170c9a00849a1401781ee19349be801724ee0dec00483af256a19342c989ad0a59005e00b864d004203dc21585970b1a1854073801b26fa3dbc28485270fa214a200dc7150249005e00d801701ee01fc32681410809006e32680f70355005e32680f703a206ac9be92d30752008421580170766039a00bc3810396034c0828017022214a40728cae802f4df406f83791a2207ac0e581d107ea12dc04885a1022a006c9a8813f002e3c22082d06301ef17b406985f9032d034e069837b01eb008428040d3a49e0c84650864d0042084467c90170b2610ac06981ed096e149c814800106d103ce02189f281e3065491f401380261cf2003c013000d03be00982f081db004c38640eb80260e5a074c01307d9038600986c681ab004c32f40c780261bf2016cf4f005a3d4a060c42f095e35d2035d48706de0d42034c57b152d015e317803da0ca0192011c065004600f48329060807b398401e85ed181500f6730902912cd008e034802301824b4c02b804313924b4c5da85db02ee472452a82b100d5008e034901700d233e403480c1018e0c8432880331fb200f496980030046084478740238b2616ec2fc852721f20f447968f3d1e8a397c7188201004609d2069c3210ca218ac2518349198216ec10840c7831a0c84075812a81831cb405fc20b017901a603a804300d2027e26689da80d3027c03440bd817a2fba04fc081013d02f62bc8c70813f0944001918c80fb010c9794075804e01be19285f908da00ba036d1cf184101ae00186070ee61b7c16a8069960215e456c406580ca01a48358c7c80d301ac034896880d715ec63d406984ba51d2032c0431416234c0328c7d00d22dac058806d0c161dcc36f8d9b0f9a01ac54d406d80ca000c63e406b916a2c12034c06518fa010c4698a0b016210fc1888a9b0022182c6d4903b0efa2c140bb820902d625a200cc2cb003101969068c4711a6010c505902d25762a6a022c0b507fd00ee01d841b008a04e478840458076106c767403b809e07f401d80451d76019475c820103fe38f48388eb6808b00ec209804502723c22022c4170826320c02240659fb24b62022c1fd1eea3d0c0228e59040e080478f8fd91e6d01160fe807c807f14bc15a403b8b2610347658593081a04e47854037a36e00440ce40318b564baa015c0fd264206da00fc8e90042078a00dc269115d00060ca80010592034a000c1cf04fa3c4c2d8875b0082008400080cf08123e44293924f05ce188c315801b0a0a16ec6e8847d027a0bd40e082af2516037a00dc3670a0a16ec0e78229111e006c0d58f0f000606c4784401b818e134c7c28f7d000606c2000c1cf000209f4067845b0a4a10240108041019602742e98f13013e006c1bd8525032a073c7c885d31346007c2fa85f90c9a40c41ac80df1bc60cf408b8f0f1c92000c0c4811503060e4c782401f9f22174c00f8ed501be05548538f0f07ba004424c815303ca134c7bc401f9f22045c00f846f0a02037a00fc4d31346174c1ac860105720a840aa8f0f1c923bf400180751ef20fa200dc37b0ba617ec18480df067611da00bcc450c9206c2009c0130006340c30540138026007c018879300861eb400d80170d6e3fbc6cd902d0f71005e009801f00621e4c02187ad00d202c403581328027004c015801700861e6a00bc02b0026006c00f806904de00dc00b879102aa02c40d0879d057e01ac0348e431da200ec7364017802600ac52b86910e0e006c16780170f3a370c38b87a8806f00ac009801b006e43dc3c840378056004c00d806b00d202c409686b71fde366c816879c806341ac00d402b803641ac015857b0f2d00ae021801b0056295c81686910f561c1c6e190650f6900ae0358069016205640964017a05a006a009c0d5006e01ac03780690062205c009803f1009004e00d80130062206c32a8037102e00ac035806f00d2128400b881108662852018c01300621fcc2bc8818807f10c450a403180d601a401887610d7604c2018c01b00de01b401080bd104215f43fd4013803e00dc00d806b00de01a40218045102e1f8c3da8a570d6e1acc3488a151fde3ff40188707085a10c4219848b05e6201440884a50be2003c8c1847d0f7e04fc0d0900d12e60cd43cc80ab02ee08dc67a80e904420d5c01f8012808b00dc00d806b00de295c3598ffd197620542bb810f102500de01b80c1017e030400d801f008601943d680fd14ae1a4438388270089030600d8653006e035406087d505e6006c52b916f0d6e201439380b920660d2c40840d5a0ca006a060c2d304d60304035806901aa010c03280fd238a0d7206ac03700d601a440280d50dee1a4458d80be81ab00dc89780be818301ac0368a570d6642f489782dd05fa00dc00d8045017f010c3da404594ae1aec3a582130c9500de00f806b00da011401b87cf0fc22bec6824037808a006c00f806b00da02fc06a80c10f82) (ReplayFast.packedGroup 6 0x11c81680a11525014601c8153001e008c021902d085226349428078808f00e4011800f0112195492f902b007e15fc486403f8072054c91a800e807300e404480590162003c26a8747007e011c8e08cb12222182421f939d273605dc11387730ee21dec129825501261ad47fa86a5293a040c07f90ed00a2014c096811f0d5a1ac4357869901aa0c2c07480e307220c5425c9090808f003c00b802116c500fe00784d50e8e0164058820b0ac2017c1f587730ef61ad436f857f0aae1a94a0f817702fe024c0818053026a04bc03b81ad0d0500f6010922f183900e601c800f007a00fc0238cd307624bdc0f58056808f00fc007803d094200e41d8804301f64bdc023835900af4c4481485ed00ca497c5418a9507263dec2ae80211525011e2f881f4807f003c01c80b1002e4bdc5b290a1205a2d5c0e98a46807b00e4058804301f6003c00b80cf007e3a3415f803d148e21f48508b56807b003c8508043007e00e405880fb019e3a3415f80471506497c01e4047808a1a84058810300a203fca4e83b11b6e2acc90280d90e56094c35d9263023e1ab406a834f07220e9c750403f81f6010c06780390162003c8508c111d1a39cc15f8139031e29da01cd02d008600e44fa80fb001e263406d803f010e008420a8a03140a1574766403f81f6279c04b86a71b6d00e6850800f8086003c023803f01fa015c0328039131a274490689f4807f003c816800f00ae0194033800f00d22a44431803f241a2a0a01fc0b1007d01a60338065008e003c92f905d241a2332033d06b001d011e0078017008e41ac4424047802e00e4523800f008626d495d920d16ad00e6816800f801e005c5b385791675003e0078c690af22fb2007c039001e011a01cd061001f003c017ce6124fa14442bd8038801f00bc0078b010aee2bf2007c01700ea016406680650006005c01380670aee01b400784272111019e00b802700be1dec35c91cf183a003c6798c3e80b3010c04f402f808600bc504801700b2009a017c25100ce05dc16a86e30dbe1ae43818069269219c403282fd05fe2a64109802e80d30b5435f877d002e017c01340678112024405f805980be1df4361877b0d7252d426c8331051a019200bc2e5002d01060108afc802f005c020805904162a4c0018081282d016600b8d3718e634dc1a14017802e34dc023ce6112cd005e02a80411cc2000c00b8069121901060218d371412082c5018e61066e23ea00cc043003100fe25785e3257633cc964874305fa1ad436f812f026a09cc3e6811b02e609345198fd5121900e62bc893f1cc22fba01bd1e305e601d401b805f0ee23e5c3ba82630072475401d8cc924824fc431d856907f62f9a01dcc97166e301201cd297017900de00386030066186400a843b0bfe0b5c0cd804108c100d61458026805300e40814007806e00a46ce8007006a18840e494331ace377c2d985af0b9e37142aa80c48073011435040379a7a00a46ce80070b9e174c2ea810d039e04240338fbd007246dc01a86290442189c2e886210b9e0ab466d8cdd19ca38e428f820712e900a60018dde804b40dc001820b21123212003c007027a34f2003ccbd000e054c0128dc5077a377a012c00702a632f401b80df1fa2503469e4007807600a41d88cbd008e00d42e885d30baa376c6c68db11b8a0234113841701c219e41eb82151a9e016400380fb004a11ac69e80d10272335a014c029007704ec69e40299b62037c1e58dbb1bbe00d46c68cbd0052037c01d8ddb0c4216bc25e85b508fa10a41d886270ba2174c2ea808d044e13d42b980ed0cfe07f42098665007e03941af8d550926147c10d403b828a00ec09c8d40807700ec09c8d2e8077037c65e803501ae0ec407880291b1a023411387a3007603b2078c3cb027234ca06fc0352831031629b8114806f36ec1e18dde806b17442e785d30baa031401a8d45019e00dc6734035818a037c2d785b7027604e4154803481bf03140e285cf067e037c2d785b7027204ec15740c58496031401380031b4503162e785d1048e031201ac6270ba218a431085cf0ba617540678034802f4f3ca0b4009801241946194009808603c402f87730dbe1c94004801701ee05e410640f78aee002200bc05501ee03c402f877d0d86006c1ae8335046e0cc417e877b0d72193401784a5042d002600180430012005c08289ea802f03dc0048017239e041a082c05501ee005c08991cf020a006a083c0550086000c07e89b9020b1934342400980aa002207bc0b701e1005e2fc801701e301540134017802e17b42fc8a710afa03dc55440178bda005c2dd8bdb0afa03c46194017820e005c12785bb020a149c294836b02ee345c7ef41078bee17b45f4857918bd04162f6835281e303c429440f78b76453460540178bda010c4f885f713fa17e44cb85f5022a175c2dd80f7020a286c293820d06d613fc4aa801704ae092c18d89aa820b010c2f6890301ef17b402185bb229a44da072c01d03c1015602a80e5099203940a880f701ca194427840f781ca000c12583db1e1d039612580e501cf000c1648f5c81cb19442cf80430e5a082c969829b000618143b986df024e1dec35c828081a7000c0198177282e02a608e8aa680ab0154164814c80ab034c02a8043019e000c755405581a6398402a408b9f6e022a050c0a10ca6)) (q (ReplayFast.packedGroup 6 0x562f18d4b2065004621785e30cc1003e9068004800f00c46bf400380063c0c78680351c11000e001803b007a3832001ce05006e3c1a000c001082a000a000c0150002000c9e280108007001c007837b0005003e003801d1cc20042003c0210032194c8948d3700960124028800713a2010c69b800f0afa4aec8358880801f34dc89540078ca601545b7804320d603f4443824f09f6008c1458d9b0afe1b7449386e702c23654007800701490156021906b01fa236412783071482365400786e9052e117a028d06b0092012c00c80230086014495d945a80a3008c3a44049809601241be865322520d2c0118019004201bc3228653069634dc0308051008641ac07e925f11850146329834b1a6e0184183841d008641ac045800f08be032c04e928500a1012e69b865306960064010804a80a712bc183816880970284011841d008641ac02580531372287407e89f9060e0a12029c0232576018492f8c568097008c46288e31112274446a40498ca60d2c050802300320a2c010841d008641ac15180490096014c02a88c511c6002c056888911aa093c25782932586417c0d3905880ab008c02a89b9143a03f44fc830724c200cc06d84410f1501562f48023049e4aec0308c57060e136c29a92f880a701bc6498c7f142e23745ba84af049e036ca03404b801a01bc011804b11ce4aec510404b80962dbc07e925f11ad012e25784dd0e861d0436f8f971a36222c6cd8046803340b469b801880930b2c31c401980420064024865306960284011841d00962aac54384af09ba1d047cb9233154d012e010801920d60124329834b00463ea420e81550afa299453984190a663c12024c0a114d22a7200cc021205a2a7c0118ab10ca60d2c03784af083a41ac4338019149a13743a0874b1f2e1b0c72d924b0669011e02189ba804310a402390f7008e195489480430942008418b40478042007600e800d000100f61dc815280770eec0a9403980a6054a01bc3c502a500d61de815280670e4c0a9400f893e003a016c49d001d00260048c3480270124009402ba05a0012013c0f902a5009605091e2804741940024001800207e200ec00102290056000822e800b000400280118002302a006c55d02a50016730835280070d4c000c033002a0014006805f0ee23e5c01080110086000c00e86590002016402d8495004600e40478d5f001e4ea401682fb039601d42cc8583008e49ec11f4023800a09fc0064015800a1e5402c400d80560162002c00500460044101800c800b00140008011029601640028011057a00549be818b26ea3e442588071026e3bda00ac00500be1dcc36f8177015609dc02b40058002009a001c025002a01640198193030e091c0018005012a18ac1a34005802a48d400081550066091c1d8803503fa3bdc77681c1039e3b9c706822504ea02340024025802a48d40008027002a00cc0c98187032a01640218037249e127c02e82a6802b00040128075007a009405b80250066065401e805f0ee600542fc86df02ee041c16a822c804b00ec0258025000d012e00080590066065401e84a1093e00da012c033032a000402c803d00be1dec35c80430cb200dc22a821323a900360a58001801a000402a8059116a33e432b803c801b039c0008059116a00f402580550c06018c661800d22960c042c1802480c7092c019804302b6019403185830e39019602180010066007417781651591018e02c8001116a00f402580550c0600cc922837d19ea0c0481b823e8097000402c88b500571e5401e400185ca016401e800100c650e48f1400180aa00f403180650056016404890d702ee000c0218603009633dca34807f0156000486e918101ba395404d812305ea3b6a015c06500b200f425f80550df2016401e8065000618143b986df012205dc1bd80630086405c143802b083a25fc0d1923c80cb478c031c05500770974021803302ee00ea02cc0590376398400a8d6880b3016405c805680b30d9402bc043002a468c730829c808f005411d403b800600548d1803b263e08b200ac57d002a15dc5a180a3008d0056196801500ea011e023921e802b0054288803a808f0b7c105803308a6017a00ac015080e436c3be86c30aee0aca00ac279008e186417993a9080e09e42888603008e0cb400a90db0ef61ae42bb8be719e62fea028d10f001d011e28891e280830db40a9403f8eb23652003c007194d00b60a99293074e00b201ec02701ea008e0118026807310f424f803300b6057a011c0230416034a011cabf0416468a00fc24f060e19c200bc20527a5003e0118089001e43dc0118017001e007c01c80a1119d00e62bf80170086020c011800f003e20e491a804c805f0dc40a94023805e016401191cf183a15f45e840238086003c011820b00be00443b9803302ee4bcc36f874d0aae09c405585a905b21bca011c00f008600fc0078021001e128400380bf00be1dcc36f800f006605dc16a80cd0682010200bc00f008603ec01c8153002e008c01e803302ee018c05f8a03244a017a01ec023002e003c01e8023001e010c01fc0211405008e03e80170416017c3b986df0162020413b4017802e0224011803f01422d8a01fc0170086008c4da80b1007e249401c8153001e02240be82770dc6483434d8b571b6e1e5400d4023811200e4011805124be) (q (ReplayFast.packedGroup 6 0x12006c04f00aa0054004800d0022003c0378003015e010c000c01d00f631fc0028001002d004600e8009001a003c00d803d00ca23740088019019100360048043000a008c0068013001e01bc21784510e561afc806802b1561006e01e88d6802b001c02a842900290066025824f060e17942be88a7095e01b406085192585005e8c5804a8017010c005400980860022003c043003a00f40034001800200d200ac04d00ad004e00081be8023000445c400d800230da003c001001a0e0c00280cf000e00bc000800701723a6a006c001000e0034000803d019e379c1c18e9a801b0004004804100aa168a005c001003600240028055007a00ac032806310fa005a004c0030012002c00a802f000a093c199400b80120054002800b00060004006804d012213ec2f4824f004600f4009806b008e004491a86dd23d60162009c00d085e13ec2f48013085e093c011803d0b5a0dcc458401380264b8497e400d809a024401e8694801700040048015007a001400180b5259a1b8c34d801f20de033c028851b1ce9002600080150046013400e802b007a0014048800b001a21f4004400d98ae0034030400b91c601c400580130e35002600d800d00110056011801d005600140258aab002600640008023005600745558a79007a219405a804d01222a1c9918a9d085200b400a40198002008c015801d00962aac02f800514f200f443280b500261784026852f008a1a8438187430f1218d425280cf066a03fc11b80d70b3e107426f8a9d011a2a1c1d6838314d601044f7400d80264be2002c001007a006400e8383000a021c00080cf003a01f47b98e9b1bce0034a424019803a000401e802b0106008c007801f01fa00644f9803713fd006600c80fd0056009405d89f9060e15fc47c89850041009600c803d010603f4015805313220f7c2bf8583011e23ba00fc081012200ca00cc01900ba00742bf80688033007c07e80190046023c03385830832005a00fc01d00d2009400f9235001a015401840258002006c1b98074803f0004288803d0106006c91a80cf070602cc74f4019883a0082002c0010075000e0038001809a0224000803d0006010c25080188003000c000842b007d000e0008049009a007c2cf4001804a00e400280270002000a013c025000a009a012c00f1a760014012809500021172002c095004a117422f8005012500fe026803e803f009402683d1003d00fe024859e80030004787401f81161172009c583011e007401584830026010c1bf4013803e004c27d824f0bc20c1c7f18cd501ae417419884a50e061da42168469012e01fc23e401f802616142be807680271614009801d00f1005e007806080270074183805b049e16242c585e1002e0b4c01f85390352007c66a80851fde1b644b9900d02f6026c82f832f0e061ad492f8469013203bc07580130d5a10e408f80730261026e02d80851fde49ca042c3070135007e183801e807f0c1c1278fe1003f1ba436686df0e0a485200bc3070dde016c00f803d007e005c042403f80b6007c183824f0b06005c04e804d244200fa04ec00f15e5016e2c1809d003a023c02d409d8b06027c04e807f060e093c2f08fe31fc2335429c80d720ba129419887030ed210b423e409f849e160c00e8307007a023c41d8fe31b29027600e808f12b1025e2c1809724be018204dc7050661025e00e804d0c5e018401e8043011e02b4462883702fa166411b873e800b0014012845f012b16f4043400586ea003c02a83af012e00141e8809480930744024409782160122002c04901260dd4002810b1da610a40284093803a024a04ac051027a19f2049c049008611640858025062d012e024804b0aee49ba036c04d2885011e27d804d00c201b400d842f0ed247f2016c081094a12d401640318062011a005c0310015001617c800481230d2c002408fa9260012046d0a10009022e8948004811318340024087a0520012040c655000901fe2f8800480fb17bc002407b80622dba03cc03116ed01860188060803700c400d407780622d0a03ac031136101c6018888880db00c4443406b80622242034c0311371019e01889c080cb00c444540638062293202fc0311495017601888f280b700c44944059806220c202bc005069634ea02ac415000901460188154805b00b4276404d8ca60012024c711000900f6835800480730094007930f06c1006600c8004800f00f40158007007200c41ae801b13a233cc3a08f971cb6160c00280a12926108a01cc023000a41ac0158a81007a22fc95d80f2800f00140039065008627cc0158a81007a43dc95d88be800f001487b803d08ce001c019c1910009001e002802b007a02840038033116e15fc0264033806200ac00d925f02ea29f2003c0310086178c00d898901060c1c06d80071b8612e438287010d461b342208f9702020a541488033233600e412c8233018d00f60028049007a00c4002801b00a2015492f80a10011015600280a1182a4b1445b4051800a028414f404b857e001201ec03d001e008c60c403da34a001401e8049801e40b453a403d8062001400d8dc30e023e5c094403b80d61cd201bc0af0186266201ac07b01f900c669b8004805302d40144025806200940024031800a188c7fc90650bde163ca4940218332001200ec0a1000900660508d01062d) (ReplayFast.packedGroup 2 0x2a80090086001c00f800300460014000801a800b007411a400380460024001803d0086003402a88e68007000c021800c8007002c0218005001e0044001803d0031003600680050052000a008c02b0022007405440118006004c00580a70021004e02a8009003a00f446e40118086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31561 : (runProg 6 (evenMask 217) (s31561,get4 s31561 0) p31561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s31561 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4551 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,Z5390,Z1079,Z1079⟩,⟨(R u54 Z1934 54),(R (R Z5739 u102 102) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3069,(R Z6784 u16 16),Z3069,Z3069⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R Z4827 u102 102),(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨Z1336,Z5472,Z1336,Z1336⟩,⟨(R Z2240 u108 108),(R Z5839 u117 117),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3359,(R Z7108 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5204 u117 117),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1555,(R Z5562 u117 117),Z1555,Z1555⟩,⟨(R u57 Z2521 57),Z6216,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R (R Z7466 u16 16) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z886 u20 20),Z5312,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1758,(R Z5648 u117 117),Z1758,Z1758⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6488 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3868,(R Z7840 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z35,(R Z4679 u117 117),Z35,Z35⟩,⟨(R Z1128 u118 118),Z5411,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2041,(R Z5764 u117 117),Z2041,Z2041⟩,⟨(R u126 Z3200 126),(R (R Z6852 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4845 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R Z5490 u117 117),Z1374,Z1374⟩,⟨(R u126 Z2386 126),(R Z5871 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3433,(R (R Z7154 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z637 79),(R Z5236 u102 102),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1589 79),Z5586,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u54 Z2579 54),(R Z6288 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3696,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z909,Z5332,Z909,Z909⟩,⟨Z1794,(R Z5668 u117 117),Z1794,Z1794⟩,⟨(R u57 Z2939 57),(R Z6560 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4209 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5431,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),Z5791,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3257,(R Z6935 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z476,Z4868,Z476,Z476⟩,⟨Z1430,Z5513,Z1430,Z1430⟩,⟨Z2430,Z6020,Z2430,Z2430⟩,⟨Z3491,Z7272,Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5261 u102 102),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1650,(R Z5603 u102 102),Z1650,Z1650⟩,⟨Z2651,(R Z6338 u16 16),Z2651,Z2651⟩,⟨Z3758,(R (R Z7695 u28 28) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u84 Z998 84),Z5351,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,Z5692,Z1831,Z1831⟩,⟨(R u121 Z2958 121),Z6632,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4371⟩⟩,⟨⟨⟨Z182,Z4801,Z182,Z182⟩,⟨(R u121 Z1271 121),Z5453,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u108 108),(R Z5813 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3318,(R (R Z7033 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z517,Z4892,Z517,Z517⟩,⟨Z1484,(R (R Z5538 u102 102) u117 117),Z1484,Z1484⟩,⟨Z2482,(R Z6132 u28 28),Z2482,Z2482⟩,⟨Z3566,(R (R Z7394 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z825 1),Z5285,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5625,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z6416,Z2680,Z2680⟩,⟨Z3809,(R (R Z7768 u28 28) u116 116),Z3809,Z3809⟩⟩,⟨⟨Z1025,(R (R Z5369 u102 102) u117 117),Z1025,Z1025⟩,⟨Z1879,(R Z5718 u102 102),Z1879,Z1879⟩,⟨(R u57 Z3029 57),(R (R Z6700 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4599,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u54 Z1089 54),Z5395,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1981 7),(R Z5746 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6788 u16 16),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4832,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1340,Z5476,Z1340,Z1340⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5848 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,(R Z7129 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z583,(R Z5211 u102 102),Z583,Z583⟩,⟨Z1562,Z5567,Z1562,Z1562⟩,⟨(R u121 Z2542 121),(R Z6236 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R (R (R Z7475 u16 16) u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u84 Z892 84),Z5317,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1762,(R Z5654 u102 102),Z1762,Z1762⟩,⟨Z2842,Z6508,Z2842,Z2842⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4705,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z5418,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2073 120),(R Z5770 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3206 126),Z6864,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R Z4853 u102 102),Z436,Z436⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨Z2403,(R Z5972 u16 16),Z2403,Z2403⟩,⟨Z3441,(R (R Z7167 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5241,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u79 Z1598 79),Z5590,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6304 u16 16),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3713,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z932,(R Z5336 u117 117),Z932,Z932⟩,⟨(R (R Z1814 u67 67) u103 103),Z5673,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2946 57),Z6572,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4251⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4788 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),Z5436,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2126 121),Z5796,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3261,(R (R (R Z6942 u16 16) u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z486,(R Z4872 u117 117),Z486,Z486⟩,⟨(R u84 Z1437 84),(R Z5517 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u79 Z2437 79),Z6040,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3503,(R Z7281 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5266 u102 102),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1656,Z5609,Z1656,Z1656⟩,⟨Z2657,(R Z6348 u16 16),Z2657,Z2657⟩,⟨Z3763,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z1004 84),Z5355,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1842 u44 44),Z5701,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2962 121),(R Z6648 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4397⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4809 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5457 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,(R Z5819 u117 117),Z2202,Z2202⟩,⟨Z3323,(R (R Z7064 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z523,(R Z4899 u117 117),Z523,Z523⟩,⟨Z1497,Z5546,Z1497,Z1497⟩,⟨Z2495,Z6160,Z2495,Z2495⟩,⟨Z3574,(R (R (R Z7430 u16 16) u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),Z5291,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5630,Z1706,Z1706⟩,⟨(R u54 Z2722 54),Z6440,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3835,(R (R Z7783 u44 44) u108 108),Z3835,Z3835⟩⟩,⟨⟨Z1044,Z5375,Z1044,Z1044⟩,⟨Z1894,(R Z5723 u102 102),Z1894,Z1894⟩,⟨(R u57 Z3033 57),(R Z6716 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5399 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z5753,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u108 108),(R (R Z6802 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z344 7),Z4837,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),Z5481,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2330,Z5855,Z2330,Z2330⟩,⟨Z3388,(R (R Z7135 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z594 u108 108),(R Z5218 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1571,Z5572,Z1571,Z1571⟩,⟨Z2560,Z6252,Z2560,Z2560⟩,⟨Z3647,(R (R (R Z7485 u16 16) u44 44) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z901 84),Z5321,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1767,(R Z5658 u102 102),Z1767,Z1767⟩,⟨(R u120 Z2912 120),Z6524,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4771,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z5422,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5775 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3230,(R (R (R Z6879 u44 44) u108 108) u116 116),Z3230,Z3230⟩⟩,⟨⟨(R u14 Z452 14),(R Z4858 u102 102),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1421,Z5502,Z1421,Z1421⟩,⟨Z2409,Z5988,Z2409,Z2409⟩,⟨Z3447,(R (R Z7192 u16 16) u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z5246,(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5594 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2616,(R Z6316 u16 16),Z2616,Z2616⟩,⟨Z3722,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨(R Z942 u20 20),(R Z5341 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,Z5680,Z1818,Z1818⟩,⟨(R u121 Z2950 121),(R (R Z6586 u44 44) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4283⟩⟩,⟨⟨⟨Z156,Z4792,Z156,Z156⟩,⟨(R u57 Z1242 57),Z5441,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5802,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3294 126),(R Z6990 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z490,Z4881,Z490,Z490⟩,⟨Z1443,Z5522,Z1443,Z1443⟩,⟨(R u79 Z2446 79),Z6056,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3524,(R (R Z7297 u16 16) u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z794 79),(R Z5273 u117 117),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u1 Z1663 1),(R Z5613 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),(R Z6364 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3789,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5359 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1857,(R Z5709 u102 102),Z1857,Z1857⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6664,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4413⟩⟩,⟨⟨⟨Z247,Z4814,Z247,Z247⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5462 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),(R Z5824 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,(R Z7075 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z531 79),Z5194,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u126 Z1533 126),Z5551,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2503 u108 108),(R Z6176 u16 16),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3591,(R (R Z7445 u16 16) u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),Z5298,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5634 u117 117),Z1726,Z1726⟩,⟨(R u54 Z2729 54),(R Z6456 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3858,(R (R Z7808 u44 44) u108 108),Z3858,Z3858⟩⟩,⟨⟨Z1054,Z5380,Z1054,Z1054⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R Z5728 u102 102) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z3047 121),Z6742,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4519 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4659 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u118 118),(R Z5404 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1996 7),Z5760,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4841,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1366 u28 28),Z5486,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2346,Z5862,Z2346,Z2346⟩,⟨Z3425,Z7147,Z3425,Z3425⟩⟩,⟨⟨(R Z598 u108 108),Z5229,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u79 Z1582 79),(R Z5577 u117 117),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2570,Z6268,Z2570,Z2570⟩,⟨Z3658,(R (R Z7529 u28 28) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u84 Z905 84),Z5326,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,Z5664,Z1788,Z1788⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6544 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4047⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1184,Z5426,Z1184,Z1184⟩,⟨(R u57 Z2100 57),(R Z5784 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6897 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4863,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u84 Z1425 84),Z5509,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2418,Z6004,Z2418,Z2418⟩,⟨Z3456,(R (R Z7234 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5257,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1640,(R Z5599 u102 102),Z1640,Z1640⟩,⟨Z2626,(R Z6328 u16 16),Z2626,Z2626⟩,⟨Z3739,(R Z7671 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u84 Z952 84),Z5346,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1824,Z5686,Z1824,Z1824⟩,⟨(R u121 Z2954 121),Z6600,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4319⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4797,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1250 57),Z5448,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,(R Z5807 u117 117),Z2171,Z2171⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7018 u44 44) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z497,(R Z4885 u117 117),Z497,Z497⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5534 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z6112 u16 16),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3550,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),Z5279,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5619,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6400,Z2665,Z2665⟩,⟨Z3799,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3799,Z3799⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5364 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5713 u102 102) u117 117),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z3019 57),(R Z6684 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4429⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z4822 u117 117),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1322,Z5467,Z1322,Z1322⟩,⟨(R Z2236 u108 108),(R Z5833 u117 117),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩,⟨⟨(R Z543 u67 67),Z5199,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u126 Z1544 126),Z5558,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,(R Z6196 u28 28),Z2507,Z2507⟩,⟨Z3609,(R Z7453 u16 16),Z3609,Z3609⟩⟩,⟨⟨Z873,(R Z5303 u117 117),Z873,Z873⟩,⟨Z1746,Z5641,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6472,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3862,(R (R Z7827 u44 44) u108 108),Z3862,Z3862⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5384,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1925,(R Z5733 u102 102),Z1925,Z1925⟩,⟨(R u121 Z3057 121),(R Z6764 u16 16),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4535 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4567,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z5391,Z1082,Z1082⟩,⟨(R u54 Z1936 54),(R Z5741 u102 102),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3071,(R Z6785 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),Z4828,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1337,Z5473,Z1337,Z1337⟩,⟨Z2241,Z5841,Z2241,Z2241⟩,⟨Z3372,(R (R Z7114 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z5206,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1557,Z5564,Z1557,Z1557⟩,⟨(R u57 Z2522 57),Z6224,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,(R Z7469 u16 16),Z3615,Z3615⟩⟩,⟨⟨(R Z887 u20 20),Z5313,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1759 u102 102),(R Z5649 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2825,Z6492,Z2825,Z2825⟩,⟨Z3875,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R Z5413 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,Z5766,Z2048,Z2048⟩,⟨(R u126 Z3202 126),Z6856,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4848,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z5493,Z1384,Z1384⟩,⟨(R (R Z2396 u78 78) u102 102),Z5956,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3434,Z7158,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z638 79),Z5237,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1591 79),(R Z5587 u102 102),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2584 u58 58),Z6292,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3707,Z7580,Z3707,Z3707⟩⟩,⟨⟨Z910,Z5333,Z910,Z910⟩,⟨Z1799,Z5670,Z1799,Z1799⟩,⟨(R u57 Z2940 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4785,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5432 u102 102),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),(R Z5792 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3258,(R (R Z6936 u16 16) u28 28),Z3258,Z3258⟩⟩,⟨⟨Z480,Z4869,Z480,Z480⟩,⟨(R u84 Z1431 84),Z5514,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u79 Z2431 79),(R Z6024 u116 116),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3498,(R (R Z7274 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5262 u102 102),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1653,(R (R Z5604 u102 102) u117 117),Z1653,Z1653⟩,⟨Z2652,(R Z6340 u16 16),Z2652,Z2652⟩,⟨Z3759,(R (R Z7714 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u84 Z999 84),(R Z5352 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1834,(R Z5694 u117 117),Z1834,Z1834⟩,⟨(R u121 Z2959 121),Z6636,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4377 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4805,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1274 121),(R Z5454 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,Z5816,Z2187,Z2187⟩,⟨Z3319,Z7045,Z3319,Z3319⟩⟩,⟨⟨(R Z519 u15 15),Z4893,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1487,(R Z5540 u102 102),Z1487,Z1487⟩,⟨Z2484,Z6136,Z2484,Z2484⟩,⟨Z3569,(R Z7411 u16 16),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),Z5286,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5626,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6424,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3823,Z7769,Z3823,Z3823⟩⟩,⟨⟨Z1032,(R Z5371 u102 102),Z1032,Z1032⟩,⟨Z1882,(R Z5719 u102 102),Z1882,Z1882⟩,⟨(R u57 Z3030 57),(R Z6704 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4601,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u54 Z1092 54),Z5396,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1984 7),(R (R Z5748 u102 102) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z6789 u16 16) u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4833,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5477 u117 117),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5849 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,(R Z7131 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z584,Z5212,Z584,Z584⟩,⟨Z1564,(R Z5568 u117 117),Z1564,Z1564⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R (R (R Z7479 u16 16) u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u84 Z894 84),Z5318,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1763 u102 102),(R Z5655 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2843,Z6512,Z2843,Z2843⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4715 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),Z5419,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5772,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3209 126),(R (R Z6865 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z440,(R Z4854 u102 102),Z440,Z440⟩,⟨Z1391,Z5498,Z1391,Z1391⟩,⟨Z2404,Z5976,Z2404,Z2404⟩,⟨Z3443,(R (R (R Z7168 u44 44) u108 108) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z657 14),Z5242,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1601 u87 87),Z5591,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R Z2611 u118 118),(R Z6308 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3715,(R Z7596 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z938 u20 20),Z5338,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1815 u67 67),Z5674,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z2947 57),Z6576,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5437,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2128 121),(R Z5798 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),(R Z6949 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4875,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1438 84),Z5519,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2439,(R Z6044 u16 16),Z2439,Z2439⟩,⟨Z3505,(R (R Z7283 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z754 79),(R Z5267 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1657,Z5610,Z1657,Z1657⟩,⟨Z2658,Z6352,Z2658,Z2658⟩,⟨Z3764,(R (R Z7739 u28 28) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u84 Z1007 84),Z5356,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1845,(R Z5703 u117 117),Z1845,Z1845⟩,⟨(R u121 Z2963 121),Z6652,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4811,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5458 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z5821,Z2207,Z2207⟩,⟨Z3325,(R Z7069 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z525 79),(R Z4900 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1498,(R Z5547 u117 117),Z1498,Z1498⟩,⟨Z2500,(R Z6162 u116 116),Z2500,Z2500⟩,⟨Z3575,(R (R (R Z7440 u16 16) u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),Z5292,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5631,Z1712,Z1712⟩,⟨(R u54 Z2723 54),(R Z6444 u116 116),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3837,(R (R Z7791 u44 44) u108 108),Z3837,Z3837⟩⟩,⟨⟨Z1046,Z5376,Z1046,Z1046⟩,⟨Z1895,(R Z5724 u102 102),Z1895,Z1895⟩,⟨(R u57 Z3034 57),Z6731,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4627,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z5401,Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z5754,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6807,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z387,(R Z4838 u102 102),Z387,Z387⟩,⟨(R Z1363 u28 28),Z5482,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨Z3390,(R (R Z7141 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z595 u108 108),Z5221,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1578 u15 15),(R Z5573 u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u54 Z2561 54),(R Z6256 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3649,(R Z7510 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z902 84),Z5322,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R (R Z5659 u102 102) u117 117),Z1773,Z1773⟩,⟨(R u120 Z2914 120),(R Z6528 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4773 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),Z5423,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5777,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,Z6893,Z3231,Z3231⟩⟩,⟨⟨(R u14 Z453 14),Z4860,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u84 Z1422 84),(R Z5504 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2412,(R Z5992 u28 28),Z2412,Z2412⟩,⟨Z3451,(R (R (R Z7198 u16 16) u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5247 u102 102),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5596,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2619,(R Z6318 u16 16),Z2619,Z2619⟩,⟨Z3733,(R (R Z7650 u28 28) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z943,Z5342,Z943,Z943⟩,⟨Z1819,Z5681,Z1819,Z1819⟩,⟨(R u121 Z2951 121),(R (R Z6588 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4291⟩⟩,⟨⟨⟨Z159,Z4793,Z159,Z159⟩,⟨(R u57 Z1244 57),Z5444,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5803 u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z491 u78 78),Z4882,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1447,Z5526,Z1447,Z1447⟩,⟨(R Z2448 u103 103),Z6060,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3545,(R Z7298 u16 16),Z3545,Z3545⟩⟩,⟨⟨Z803,Z5275,Z803,Z803⟩,⟨(R u1 Z1666 1),Z5615,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u116 116),Z6368,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3793,(R (R Z7752 u28 28) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u84 Z1017 84),Z5361,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5710 u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4415⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4816,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5463 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2214 u44 44),Z5826,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3337,(R (R (R Z7078 u16 16) u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z532 79),Z5195,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u126 Z1535 126),Z5553,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2504,Z6184,Z2504,Z2504⟩,⟨Z3593,(R (R Z7446 u16 16) u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R Z5299 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5637,Z1729,Z1729⟩,⟨Z2735,Z6460,Z2735,Z2735⟩,⟨Z3859,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5381,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5730 u102 102),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z3048 121),(R (R Z6744 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4527 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1125 u118 118),Z5406,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),Z5761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3195 126),(R (R Z6846 u28 28) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4842,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,Z5487,Z1368,Z1368⟩,⟨Z2347,(R Z5864 u117 117),Z2347,Z2347⟩,⟨Z3427,(R (R Z7148 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z599,Z5230,Z599,Z599⟩,⟨Z1583,Z5580,Z1583,Z1583⟩,⟨(R u54 Z2572 54),Z6272,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3663,(R (R Z7535 u44 44) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z906 84),Z5327,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1790,Z5665,Z1790,Z1790⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6548 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1196,(R Z5427 u117 117),Z1196,Z1196⟩,⟨(R u121 Z2112 121),(R Z5785 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6902 u16 16),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z460,(R Z4864 u117 117),Z460,Z460⟩,⟨Z1427,(R Z5510 u102 102),Z1427,Z1427⟩,⟨(R Z2424 u15 15),Z6008,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3458,(R (R Z7244 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5258 u102 102),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1643,(R Z5600 u102 102),Z1643,Z1643⟩,⟨Z2632,(R Z6332 u16 16),Z2632,Z2632⟩,⟨Z3754,(R (R Z7682 u44 44) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z958,Z5347,Z958,Z958⟩,⟨Z1825,Z5687,Z1825,Z1825⟩,⟨(R u121 Z2955 121),(R (R Z6614 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4353 u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4798,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u121 Z1265 121),Z5449,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7020 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z503,Z4888,Z503,Z503⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5535 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6114,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3551,(R (R Z7360 u28 28) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z817 1),(R Z5281 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5620,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6404,Z2668,Z2668⟩,⟨Z3800,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3800,Z3800⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5365 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5715 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z3020 57),(R (R Z6690 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4431⟩⟩,⟨⟨⟨(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),Z4824,(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102)⟩,⟨Z1325,Z5468,Z1325,Z1325⟩,⟨(R Z2237 u108 108),(R Z5834 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3352,(R Z7085 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z546,Z5200,Z546,Z546⟩,⟨(R Z1547 u78 78),Z5559,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u57 Z2509 57),Z6200,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7455 u16 16),Z3610,Z3610⟩⟩,⟨⟨Z881,Z5305,Z881,Z881⟩,⟨Z1752,Z5642,Z1752,Z1752⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6476,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3863,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3863,Z3863⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5386 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u54 Z1927 54),(R (R Z5734 u102 102) u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z3058 121),(R Z6780 u16 16),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4539 u102 102) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4587,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u54 Z1083 54),Z5392,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1937,(R Z5742 u102 102),Z1937,Z1937⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6786 u16 16),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4830,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1338,Z5474,Z1338,Z1338⟩,⟨Z2310,Z5842,Z2310,Z2310⟩,⟨Z3373,(R Z7118 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z573,Z5207,Z573,Z573⟩,⟨Z1558,Z5565,Z1558,Z1558⟩,⟨(R u121 Z2535 121),(R Z6228 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R (R (R Z7470 u16 16) u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z890 u20 20),Z5314,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1760 u102 102),Z5652,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2836,(R Z6496 u28 28),Z2836,Z2836⟩,⟨Z3880,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R Z5414 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z5767,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3203 126),Z6858,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4849 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨Z2401,Z5964,Z2401,Z2401⟩,⟨Z3437,(R (R Z7159 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z641 79),Z5239,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1592,Z5588,Z1592,Z1592⟩,⟨Z2596,(R Z6296 u16 16),Z2596,Z2596⟩,⟨Z3708,Z7582,Z3708,Z3708⟩⟩,⟨⟨Z915,Z5334,Z915,Z915⟩,⟨Z1805,Z5671,Z1805,Z1805⟩,⟨(R u57 Z2941 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4229⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1219 84),Z5433,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2123 121),Z5794,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3259,(R Z6937 u16 16),Z3259,Z3259⟩⟩,⟨⟨Z481,Z4870,Z481,Z481⟩,⟨(R u84 Z1434 84),Z5515,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2433,Z6028,Z2433,Z2433⟩,⟨Z3500,Z7275,Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5263 u102 102),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1654,(R Z5606 u102 102),Z1654,Z1654⟩,⟨Z2655,(R (R Z6342 u16 16) u116 116),Z2655,Z2655⟩,⟨Z3760,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u84 Z1001 84),Z5353,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1837,Z5696,Z1837,Z1837⟩,⟨(R u121 Z2960 121),(R (R Z6638 u44 44) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4379 u102 102)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4807,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1276 121),(R Z5455 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u108 108),Z5817,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,(R (R Z7049 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z520 79),(R Z4894 u117 117),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1495,(R Z5541 u102 102),Z1495,Z1495⟩,⟨Z2489,Z6138,Z2489,Z2489⟩,⟨Z3570,(R (R (R Z7419 u16 16) u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),(R Z5288 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5627,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6428,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3830,(R (R Z7772 u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨Z1038,(R Z5372 u102 102),Z1038,Z1038⟩,⟨Z1885,(R Z5720 u102 102),Z1885,Z1885⟩,⟨(R u57 Z3031 57),Z6708,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4605 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u54 Z1095 54),Z5397,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1986 7),(R (R Z5749 u102 102) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6791 u16 16) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4834 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,Z5479,Z1355,Z1355⟩,⟨(R (R Z2320 u46 46) u61 61),Z5852,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z589,Z5214,Z589,Z589⟩,⟨Z1566,Z5570,Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R (R Z7481 u16 16) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z897,Z5319,Z897,Z897⟩,⟨(R Z1764 u102 102),(R Z5656 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2856 120),(R (R Z6518 u44 44) u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4768,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R Z5420 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5773,Z2083,Z2083⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z6874 u44 44) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4855 u102 102) u117 117),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1392,(R Z5499 u117 117),Z1392,Z1392⟩,⟨Z2406,Z5980,Z2406,Z2406⟩,⟨Z3445,(R (R Z7169 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z5243 u117 117),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6312 u16 16) u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3716,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z940 u20 20),Z5339,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5676 u117 117),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6580,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4790,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z5438,Z1235,Z1235⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6957 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4876,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1439,Z5520,Z1439,Z1439⟩,⟨(R u79 Z2440 79),Z6048,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3519,(R (R (R Z7288 u44 44) u108 108) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z790 79),Z5270,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1658,Z5611,Z1658,Z1658⟩,⟨Z2659,Z6356,Z2659,Z2659⟩,⟨Z3776,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u84 Z1008 84),Z5357,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1848,(R Z5704 u117 117),Z1848,Z1848⟩,⟨(R u121 Z2964 121),Z6656,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4812,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1282,(R Z5459 u102 102),Z1282,Z1282⟩,⟨(R Z2210 u44 44),Z5822,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,(R (R Z7072 u16 16) u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z526 79),Z4903,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1499,Z5549,Z1499,Z1499⟩,⟨(R Z2501 u108 108),(R Z6164 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3579,(R (R Z7442 u16 16) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R Z5294 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z5632,Z1723,Z1723⟩,⟨(R u54 Z2725 54),Z6448,(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3840,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3840,Z3840⟩⟩,⟨⟨Z1047,Z5377,Z1047,Z1047⟩,⟨Z1897,(R Z5725 u102 102),Z1897,Z1897⟩,⟨(R u121 Z3045 121),(R Z6733 u16 16),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4635 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5402,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5755,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4839,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),Z5483,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2344,(R Z5858 u117 117),Z2344,Z2344⟩,⟨Z3422,Z7145,Z3422,Z3422⟩⟩,⟨⟨(R Z596 u108 108),(R Z5224 u102 102),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1579 u15 15),Z5575,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2564,Z6260,Z2564,Z2564⟩,⟨Z3651,Z7514,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z903 84),(R Z5323 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,(R Z5661 u102 102),Z1779,Z1779⟩,⟨(R u120 Z2924 120),Z6532,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),Z5424,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),Z5778,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6895,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z456,Z4861,Z456,Z456⟩,⟨Z1423,(R Z5505 u117 117),Z1423,Z1423⟩,⟨Z2413,Z5996,Z2413,Z2413⟩,⟨Z3452,(R (R Z7200 u16 16) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z5252,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5597,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z6320 u16 16),Z2620,Z2620⟩,⟨Z3735,(R (R Z7656 u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u84 Z945 84),Z5344,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1821,Z5682,Z1821,Z1821⟩,⟨(R u121 Z2952 121),Z6592,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4311⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4794,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1245 57),Z5446,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5805,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3302 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z492 u78 78),Z4883,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1458,Z5530,Z1458,Z1458⟩,⟨Z2454,Z6092,Z2454,Z2454⟩,⟨Z3546,(R Z7300 u16 16),Z3546,Z3546⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z5277,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R u1 Z1672 1),Z5616,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),Z6378,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3794,(R Z7753 u28 28),Z3794,Z3794⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5362,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1867 u116 116),(R Z5711 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6672,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4419⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4817,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5464,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2232,Z5827,Z2232,Z2232⟩,⟨Z3339,(R (R Z7080 u16 16) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z535,(R Z5197 u102 102),Z535,Z535⟩,⟨(R u126 Z1539 126),Z5554,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2505 u108 108),Z6188,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3594,(R (R (R (R Z7449 u16 16) u28 28) u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z859,Z5301,Z859,Z859⟩,⟨Z1740,Z5638,Z1740,Z1740⟩,⟨(R Z2745 u61 61),Z6464,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3860,(R (R Z7819 u44 44) u108 108),Z3860,Z3860⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5382,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z5731 u102 102),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z3055 121),Z6745,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4529 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4673,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u118 118),Z5407,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,Z5762,Z2030,Z2030⟩,⟨(R u126 Z3198 126),Z6848,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4843,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,Z5488,Z1370,Z1370⟩,⟨(R u126 Z2377 126),(R Z5865 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z7149,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z609 14),(R Z5231 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u79 Z1585 79),(R Z5582 u117 117),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u54 Z2573 54),Z6276,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3689,Z7545,Z3689,Z3689⟩⟩,⟨⟨Z907,Z5328,Z907,Z907⟩,⟨Z1791,Z5666,Z1791,Z1791⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4780 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1203 u20 20),Z5429,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),Z5788,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3254,(R (R Z6913 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨Z469,Z4866,Z469,Z469⟩,⟨(R u84 Z1428 84),Z5511,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2427 u15 15),(R (R Z6014 u44 44) u108 108),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3488,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5259 u102 102),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1644,(R Z5601 u102 102),Z1644,Z1644⟩,⟨Z2634,(R (R (R Z6334 u16 16) u44 44) u108 108),Z2634,Z2634⟩,⟨Z3756,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5348 u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1828,Z5688,Z1828,Z1828⟩,⟨(R u121 Z2956 121),Z6620,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4799,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 Z1268 121),(R Z5450 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2183 u108 108),Z5810,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3306 126),(R (R Z7031 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z514 u15 15),Z4889,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5536 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6126,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3563,(R (R Z7366 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z821 1),Z5283,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1695 65),(R Z5621 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,Z6408,Z2669,Z2669⟩,⟨Z3805,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5366 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1871,(R Z5716 u102 102),Z1871,Z1871⟩,⟨(R u57 Z3021 57),(R (R Z6692 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4439⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4825,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1328,(R Z5469 u117 117),Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z5837,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3353,(R (R Z7091 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z548,Z5201,Z548,Z548⟩,⟨Z1553,Z5560,Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6208,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R (R (R Z7457 u16 16) u44 44) u108 108),Z3611,Z3611⟩⟩,⟨⟨Z882,(R Z5308 u117 117),Z882,Z882⟩,⟨Z1753,(R Z5643 u117 117),Z1753,Z1753⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6480 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3864,(R (R Z7837 u44 44) u108 108),Z3864,Z3864⟩⟩,⟨⟨Z1076,Z5388,Z1076,Z1076⟩,⟨Z1928,(R Z5737 u102 102),Z1928,Z1928⟩,⟨(R u121 Z3059 121),(R Z6782 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4547 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4597,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R Z5393 u117 117),Z1088,Z1088⟩,⟨(R u54 Z1940 54),(R (R Z5743 u102 102) u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6787 u16 16),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4831,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1339,Z5475,Z1339,Z1339⟩,⟨(R (R Z2316 u46 46) u61 61),Z5846,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3375,(R (R Z7124 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z575,Z5208,Z575,Z575⟩,⟨Z1560,Z5566,Z1560,Z1560⟩,⟨(R u121 Z2541 121),Z6232,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,(R (R Z7472 u16 16) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u84 Z891 84),(R Z5316 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1761 u102 102),(R Z5653 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2839,Z6500,Z2839,Z2839⟩,⟨Z3881,(R (R Z7850 u44 44) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4695 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z5417,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),Z5768,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3205 126),(R (R Z6859 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4850 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5495 u117 117),Z1389,Z1389⟩,⟨Z2402,Z5968,Z2402,Z2402⟩,⟨Z3439,(R (R Z7163 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z644,Z5240,Z644,Z644⟩,⟨(R u79 Z1595 79),Z5589,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6300 u16 16),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3710,(R Z7588 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z917,Z5335,Z917,Z917⟩,⟨(R (R Z1813 u67 67) u103 103),Z5672,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u57 Z2945 57),(R Z6568 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5435,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2125 121),Z5795,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3260,(R Z6939 u16 16),Z3260,Z3260⟩⟩,⟨⟨Z482,Z4871,Z482,Z482⟩,⟨(R u84 Z1435 84),Z5516,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u79 Z2434 79),Z6036,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3501,Z7280,Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5264 u102 102) u117 117),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1655,(R Z5607 u102 102),Z1655,Z1655⟩,⟨Z2656,(R (R Z6344 u16 16) u116 116),Z2656,Z2656⟩,⟨Z3762,(R Z7734 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u84 Z1002 84),Z5354,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1839 u44 44),Z5697,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2961 121),Z6644,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4391⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4808,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u121 Z1277 121),(R Z5456 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z5818,Z2189,Z2189⟩,⟨Z3322,(R Z7058 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z522,Z4897,Z522,Z522⟩,⟨Z1496,Z5545,Z1496,Z1496⟩,⟨Z2490,(R (R Z6154 u44 44) u108 108),Z2490,Z2490⟩,⟨Z3572,(R (R Z7421 u16 16) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5628 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z6434 u44 44) u108 108),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3833,(R Z7774 u116 116),Z3833,Z3833⟩⟩,⟨⟨Z1041,Z5374,Z1041,Z1041⟩,⟨Z1888,(R (R Z5721 u102 102) u117 117),Z1888,Z1888⟩,⟨(R u57 Z3032 57),(R Z6712 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4607 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,Z5398,Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z5752 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u116 116),Z6798,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4836,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨Z2326,(R Z5853 u117 117),Z2326,Z2326⟩,⟨Z3386,(R Z7134 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z593,Z5216,Z593,Z593⟩,⟨Z1568,Z5571,Z1568,Z1568⟩,⟨(R Z2556 u117 117),Z6248,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R (R (R (R Z7484 u16 16) u44 44) u108 108) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z899,Z5320,Z899,Z899⟩,⟨Z1765,(R Z5657 u102 102),Z1765,Z1765⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z6520 u44 44) u108 108),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4770,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),Z5421,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z5774,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,(R (R Z6878 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z450,(R Z4857 u102 102),Z450,Z450⟩,⟨Z1393,Z5501,Z1393,Z1393⟩,⟨Z2407,Z5984,Z2407,Z2407⟩,⟨Z3446,(R Z7191 u16 16),Z3446,Z3446⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),Z5245,(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5593,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6314 u16 16),Z2613,Z2613⟩,⟨Z3719,(R Z7641 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R Z941 u20 20),Z5340,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5679,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2949 121),Z6584,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4281⟩⟩,⟨⟨⟨Z141,Z4791,Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z5439 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5801,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3293 126),(R Z6980 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z489 u78 78),Z4877,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u84 Z1440 84),(R Z5521 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u79 Z2443 79),Z6052,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3521,(R (R Z7289 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z791 79),Z5271,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1659,Z5612,Z1659,Z1659⟩,⟨(R Z2660 u116 116),Z6360,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3784,(R (R Z7746 u28 28) u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u84 Z1010 84),Z5358,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,Z5707,Z1851,Z1851⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6660 u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4813,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,(R (R Z5460 u102 102) u117 117),Z1288,Z1288⟩,⟨(R Z2212 u44 44),Z5823,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,(R Z7073 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z529,Z5193,Z529,Z529⟩,⟨(R u126 Z1530 126),Z5550,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2502 u108 108),Z6172,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3589,(R (R Z7444 u16 16) u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),Z5297,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z5633,Z1724,Z1724⟩,⟨(R u54 Z2726 54),Z6452,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3854,(R (R Z7799 u44 44) u108 108),Z3854,Z3854⟩⟩,⟨⟨Z1049,(R Z5378 u117 117),Z1049,Z1049⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5726 u102 102),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z3046 121),Z6735,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,Z5403,Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R Z5757 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6812,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4840,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z5484 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2345,(R Z5859 u117 117),Z2345,Z2345⟩,⟨Z3424,Z7146,Z3424,Z3424⟩⟩,⟨⟨(R Z597 u108 108),Z5227,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1580,Z5576,Z1580,Z1580⟩,⟨(R u54 Z2567 54),Z6264,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3656,(R Z7520 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u84 Z904 84),Z5325,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,(R Z5662 u102 102),Z1787,Z1787⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6536 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z5425,Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z5782,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6896,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z457 14),Z4862,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1424,Z5508,Z1424,Z1424⟩,⟨Z2415,Z6000,Z2415,Z2415⟩,⟨Z3454,(R (R Z7211 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5254 u117 117),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1637,(R Z5598 u102 102),Z1637,Z1637⟩,⟨Z2623,(R Z6324 u16 16),Z2623,Z2623⟩,⟨Z3737,(R (R Z7669 u44 44) u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u84 Z947 84),Z5345,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R u121 Z2953 121),(R Z6596 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4315⟩⟩,⟨⟨⟨Z163,(R Z4795 u117 117),Z163,Z163⟩,⟨(R u57 Z1248 57),Z5447,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5806,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3303 126),(R (R Z7005 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,Z4884,Z493,Z493⟩,⟨Z1461,Z5531,Z1461,Z1461⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6102,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3547,(R (R (R Z7303 u16 16) u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z811,Z5278,Z811,Z811⟩,⟨(R u65 Z1689 65),Z5617,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u116 116),Z6392,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3795,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3795,Z3795⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5363 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5712 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3018,Z6680,Z3018,Z3018⟩,(R Z4427 u102 102)⟩⟩,⟨⟨⟨Z270,Z4820,Z270,Z270⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5465,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2233,Z5831,Z2233,Z2233⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z538 79),Z5198,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u126 Z1541 126),(R Z5555 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2506 u108 108),Z6192,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3595,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z864,Z5302,Z864,Z864⟩,⟨Z1741,(R Z5639 u117 117),Z1741,Z1741⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6468,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3861,(R (R Z7823 u44 44) u108 108),Z3861,Z3861⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5383,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5732 u102 102),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3056 121),(R Z6749 u16 16),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4531 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4677 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1127 u118 118),(R Z5408 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2035,Z5763,Z2035,Z2035⟩,⟨(R u126 Z3199 126),Z6849,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4844,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5489,Z1372,Z1372⟩,⟨(R u126 Z2380 126),Z5868,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7150 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z625 u15 15),Z5234,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1586,(R Z5583 u117 117),Z1586,Z1586⟩,⟨Z2576,Z6284,Z2576,Z2576⟩,⟨Z3691,(R (R Z7548 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z908,Z5330,Z908,Z908⟩,⟨Z1793,Z5667,Z1793,Z1793⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4197⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5430,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),Z5790,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3255,(R Z6933 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z470,Z4867,Z470,Z470⟩,⟨(R u84 Z1429 84),Z5512,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2428,(R (R Z6016 u44 44) u108 108),Z2428,Z2428⟩,⟨Z3489,(R (R Z7261 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5260 u102 102),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1649,(R Z5602 u102 102),Z1649,Z1649⟩,⟨Z2637,(R (R (R Z6336 u16 16) u44 44) u108 108),Z2637,Z2637⟩,⟨Z3757,(R (R Z7684 u44 44) u108 108),Z3757,Z3757⟩⟩,⟨⟨(R u84 Z997 84),Z5350,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1830,(R Z5689 u117 117),Z1830,Z1830⟩,⟨(R u121 Z2957 121),Z6628,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4367⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4800,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1270 121),Z5452,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u108 108),(R Z5812 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3317,(R (R (R Z7032 u44 44) u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z515 u15 15),(R Z4890 u117 117),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5537 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6130 u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3564,(R (R Z7392 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),Z5284,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5624,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,(R Z6412 u28 28),Z2674,Z2674⟩,⟨Z3806,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3806,Z3806⟩⟩,⟨⟨Z1023,(R Z5367 u102 102),Z1023,Z1023⟩,⟨Z1876,(R Z5717 u102 102),Z1876,Z1876⟩,⟨(R u57 Z3022 57),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4449⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),Z4826,(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102)⟩,⟨Z1331,Z5471,Z1331,Z1331⟩,⟨(R Z2239 u108 108),Z5838,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z5202,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1554,Z5561,Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z6212,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z7461 u16 16),Z3613,Z3613⟩⟩,⟨⟨Z884,(R Z5309 u117 117),Z884,Z884⟩,⟨Z1754,Z5646,Z1754,Z1754⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6484,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3866,(R (R Z7839 u44 44) u108 108),Z3866,Z3866⟩⟩,⟨⟨Z1077,Z5389,Z1077,Z1077⟩,⟨Z1931,(R Z5738 u102 102),Z1931,Z1931⟩,⟨(R u121 Z3060 121),(R (R Z6783 u16 16) u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4549 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31561 ok31561)
