import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29439 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 55528894275589) (lf 1008926169741606923) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197744825) (lf 954865381221695546) (lf 141300197744825) (lf 141300197744825)) (node (lf 134155788370084) (lf 7305676339897124077576) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 13490135177) (lf 810742494416699403) (lf 13490135177) (lf 13490135177)) (node (lf 24741897609229) (lf 864793393237590074) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023109831) (lf 9371900862525073948744) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248936113) (lf 7453367388276404027404) (lf 17248936113) (lf 17248936113))) (node (node (lf 14161207443) (lf 963870384875814966) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 8412535047308448284716) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 8412697199984778100822) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884026638398) (lf 7453277323980437848090) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120409073868947) (lf 981894678989979720) (lf 120409073868947) (lf 120409073868947)) (node (lf 9150449853405433594008) (lf 1116991671688069172) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1810651) (lf 134700912672800) (lf 1810651) (lf 1810651)) (node (lf 3277089) (lf 7453376411968333201450) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1117015860944044043) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 9371972912422530613306) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 7305793433487435923464) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774698310208405636) (lf 963864884028997643) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846773498580074636) (lf 109961363947592) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490512069) (lf 9371972920119112007752) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 7453277320681902964756) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 864793392365174842) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 7896107278036934131756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151127) (lf 9371972933313251541088) (lf 5839151127) (lf 5839151127)) (node (lf 2105593) (lf 909815092638990368) (lf 2105593) (lf 2105593))) (node (node (lf 990879889287708812) (lf 119852807847947) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 855787295844221082) (lf 8264979114614571089974) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 134703463465030) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 999903583229689918) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 94568200896523) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 1144050653854679160) (lf 11879637157) (lf 11879637157)) (node (lf 55531042086981) (lf 1144019866924712000) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621361843598295112) (lf 8781325796003048243212) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1695879) (lf 837768496066019380) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 963886878691082324) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 1026940568519524428) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 7453223278585886048278) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 1116994971229945914) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8412670155297269645356) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167561) (lf 1103490769484300296) (lf 5839167561) (lf 5839167561)) (node (lf 3383707) (lf 7453340379872779288612) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293649) (lf 963886877550231636) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823350956091) (lf 9150485880549023481910) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 6272523563778688778248) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 8191264200311683235902) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 119856968712199) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 98966247669812) (lf 32438613270563) (lf 32438613270563)) (node (lf 56629748359235) (lf 9371981922920320254016) (lf 56629748359235) (lf 56629748359235)) (node (lf 1648378493358686254) (lf 6494019602851450667020) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187977) (lf 1116991672695062580) (lf 1187977) (lf 1187977)) (node (lf 1450157) (lf 1026943870544150624) (lf 1450157) (lf 1450157)) (node (lf 1646737) (lf 8486466160781729382484) (lf 1646737) (lf 1646737)) (node (lf 140754200477940) (lf 7453367393773962166294) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 101715631349897) (lf 1008911876090232843) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107974297) (lf 9371981911925203976236) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275482) (lf 1103478675795738646) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 7453376409769309945894) (lf 3195157) (lf 3195157))) (node (node (lf 6644097059) (lf 1144030862041055243) (lf 6644097059) (lf 6644097059)) (node (lf 140200551866543) (lf 9371972910223507357750) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789635) (lf 7305604282303086018568) (lf 15369789635) (lf 15369789635)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3342697) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 1117012562409111563) (lf 15369281699) (lf 15369281699)) (node (lf 106115557171361) (lf 1026922976333365306) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273482311) (lf 7453277314084833198088) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 221195) (lf 837764092583575563) (lf 221195) (lf 221195)) (node (lf 3288703013) (lf 1008908581313708090) (lf 3288703013) (lf 3288703013)) (node (lf 8486466157489772093574) (lf 8486466154184659615816) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 974947) (lf 8191264172823892541452) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1008906378532012043) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 8264979109117012951084) (lf 12282388627) (lf 12282388627)) (node (lf 5704933397) (lf 9371954913417183887446) (lf 5704933397) (lf 5704933397)) (node (lf 141304358756543) (lf 7453376403172240179226) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684894363) (lf 1035937874518523976) (lf 12684894363) (lf 12684894363)) (node (lf 1414164371814629418) (lf 8412670159695316156468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 134701315325990) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 8781559999676346351658) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 1144037459983581280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624729795) (lf 7822320312737077985344) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 7453376393276635529224) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647185) (lf 1008900883591462956) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 1026930676404617288) (lf 4228259887) (lf 4228259887)) (node (lf 110514207752328) (lf 963886874261880908) (lf 110514207752328) (lf 110514207752328)) (node (lf 1108019663920054450) (lf 7453376399873705295892) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12147925125) (lf 102263910137914) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 9150621013826612281444) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105537) (lf 7453232293481722200100) (lf 2105537) (lf 2105537))) (node (node (lf 990895282853150860) (lf 125353386082380) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953559227) (lf 864791189114060854) (lf 12953559227) (lf 12953559227)) (node (lf 123710025162959) (lf 1103489673596534846) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 999907981276201030) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 100065759780918) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 837764098891923500) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182403) (lf 9150539929242110165056) (lf 125908377182403) (lf 125908377182403)) (node (lf 15235375275) (lf 828747003226963980) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 98961147199499) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 1035944472729141332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827023) (lf 1035951066443415628) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 8191102048734865047574) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026202252887867526) (lf 1144016569262653498) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 8412679162496524402732) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885321) (lf 1103466580496564236) (lf 8120885321) (lf 8120885321)) (node (lf 3260681) (lf 6494019617145101828134) (lf 3260681) (lf 3260681))) (node (node (lf 12953329817) (lf 1008922871206674443) (lf 12953329817) (lf 12953329817)) (node (lf 34638576148527) (lf 1026920777310109750) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821471) (lf 7453115184498247565320) (lf 17248821471) (lf 17248821471)) (node (lf 3211583) (lf 8191246189211708604484) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1237127) (lf 125354526932999) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 1026919681288339508) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630151012419) (lf 981894675969966152) (lf 56630151012419) (lf 56630151012419)) (node (lf 2089199) (lf 8191120057635816423436) (lf 2089199) (lf 2089199))) (node (node (lf 1204243) (lf 837769590141796363) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 1035953268822163556) (lf 12953460881) (lf 12953460881)) (node (lf 5839167571) (lf 8412697198885266473044) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 909809595080851478) (lf 2105589) (lf 2105589))) (node (node (lf 828746454143238280) (lf 1026926277485690944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184567) (lf 864790089602433076) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350219) (lf 1103490770423824406) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 8781559997477323096102) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 1008923973335646294) (lf 11476967587) (lf 11476967587)) (node (lf 1144019871287689390) (lf 864793388137316410) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15504007331) (lf 7453205256490795139080) (lf 15504007331) (lf 15504007331)) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 1144034161448697946) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545760) (lf 8412670162993851039802) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 65427989127239) (lf 909828288926007304) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1269899) (lf 900814492534374444) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 900825488791502912) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 8412697192288196706376) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 7305586274501646270484) (lf 679987) (lf 679987))) (node (node (lf 1243039678052057092) (lf 1026920779927552054) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1482805) (lf 7822284272944942678060) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 9150621006130030886998) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153061708850118878) (lf 7453250305681208459296) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10805747853) (lf 1144024265575612488) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559979) (lf 8412724202890844700724) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 134701583761450) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 855780693203468336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 1117018059967332359) (lf 11745419427) (lf 11745419427)) (node (lf 15235375299) (lf 9150485886046581620800) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 8191264170624869285896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 1026915282369413164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 116558433779788) (lf 7449468971) (lf 7449468971)) (node (lf 14698504387) (lf 1035944469373550668) (lf 14698504387) (lf 14698504387)) (node (lf 2007221) (lf 7305604289999667413014) (lf 2007221) (lf 2007221))) (node (node (lf 7822230218758660702340) (lf 963872583899070522) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65425170161703) (lf 1008900880974053420) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 1103458883646619656) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 7453250307880231714852) (lf 3219847) (lf 3219847))) (node (node (lf 6375612447) (lf 126450682920971) (lf 6375612447) (lf 6375612447)) (node (lf 12953559221) (lf 8412580088802280210486) (lf 12953559221) (lf 12953559221)) (node (lf 140202699612375) (lf 1103490773510832196) (lf 140202699612375) (lf 140202699612375)) (node (lf 3506485) (lf 1071967774337515594) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 105563317952576) (lf 10000375941) (lf 10000375941)) (node (lf 12416491657) (lf 954857689203769388) (lf 12416491657) (lf 12416491657)) (node (lf 125908377182341) (lf 8412697187890150195264) (lf 125908377182341) (lf 125908377182341)) (node (lf 15168258218) (lf 8781343810401557757964) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288473609) (lf 954862086377865268) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381430828) (lf 1008923974476496982) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040714443) (lf 1117018059967332428) (lf 16040714443) (lf 16040714443)) (node (lf 17114783959) (lf 7453277321781414592534) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122774184073) (lf 105558217064459) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 9150566939844758159404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967241) (lf 1103469879568367636) (lf 8120967241) (lf 8120967241)) (node (lf 3244301) (lf 891813892429758502) (lf 3244301) (lf 3244301))) (node (node (lf 15101075617) (lf 1026937269984591883) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405495) (lf 8412670160794827784246) (lf 106115691405495) (lf 106115691405495)) (node (lf 17248821409) (lf 666607518621007880) (lf 17248821409) (lf 17248821409)) (node (lf 3408193) (lf 909835983359918150) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188959098322862084) (lf 126454038847590) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550774955) (lf 100065759297590) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 1117002666804346952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 7453277316283856453644) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 900819985864507403) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1144040759390879846) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 9371954912317672259668) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 6272631660065350516762) (lf 2007229) (lf 2007229))) (node (node (lf 32437673615379) (lf 1144019867529101376) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526453) (lf 8265042163909842763828) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 1103492969715548186) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 792726999885283370) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 1026938369496236043) (lf 12013854883) (lf 12013854883)) (node (lf 35738356162593) (lf 8412580091001303466042) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139264549) (lf 7453223270889304653832) (lf 57731139264549) (lf 57731139264549)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 1026943869671735392) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294659) (lf 9371909862027747311674) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 7305766411889671651336) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9887797105876965343236) (lf 94567328743468) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 846773498580123812) (lf 1008911879848591424) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7047028805) (lf 9150593976835685220424) (lf 7047028805) (lf 7047028805)) (node (lf 2007251) (lf 7453223277486374420500) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 1116992772475125814) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 8412580083304722071596) (lf 169328347742228) (lf 169328347742228)) (node (lf 9003002017000365523092) (lf 9150612001129799385178) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067257) (lf 855771897110446112) (lf 17249067257) (lf 17249067257))) (node (node (lf 14832377997) (lf 116557561364556) (lf 14832377997) (lf 14832377997)) (node (lf 105015911276699) (lf 7379535399074901999670) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 1103503966308384816) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 909823888732012592) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 1144039658134208523) (lf 15503581351) (lf 15503581351)) (node (lf 55530505150531) (lf 981890277923455040) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500738633) (lf 7453151215494289850380) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 1116987274916986924) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 125354526933068) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 1026938369496236108) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 8191075027137100775446) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 1008908580441292858) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578646) (lf 1144008871808434220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108003719927611542) (lf 1103472077786349576) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 7453277329477995986980) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 136347495530507) (lf 4228112407) (lf 4228112407)) (node (lf 1548469) (lf 7822320307239519846454) (lf 1548469) (lf 1548469)) (node (lf 1144037465621479638) (lf 134703462809670) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3424567) (lf 7453367415764194721854) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 10201169931) (lf 13221666949) (lf 13221666949)) (node (lf 101166211170440) (lf 1026915283241828396) (lf 101166211170440) (lf 101166211170440)) (node (lf 8412670170696942895236) (lf 8486529200181396406336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 630829) (lf 7453223273088327909388) (lf 630829) (lf 630829))) (node (node (lf 11879456909) (lf 1008905281637974068) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1008926173499752538) (lf 11879702701) (lf 11879702701)) (node (lf 15101190345) (lf 1144050653250650188) (lf 15101190345) (lf 15101190345)) (node (lf 16577650871) (lf 101165136936982) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462601) (lf 963875882433953856) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 9371954890327439704108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 1103490770289606676) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 1071957877524906022) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 1117009264881107028) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117047) (lf 9371909859828724056118) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913024067) (lf 8191029983444245594120) (lf 6913024067) (lf 6913024067)) (lf 3547567))) (node (node (node (lf 1188989885118226438) (lf 136349643530360) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1417261) (lf 1026920780799967286) (lf 1417261) (lf 1417261)) (node (lf 118211393167559) (lf 8265096218100487585864) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114718439) (lf 7305766414088694906892) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 100064886882358) (lf 12013707411) (lf 12013707411)) (node (lf 3959840803) (lf 8264952087519248678956) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 7453232287984164061210) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404369013426501148682) (lf 954873081225707592) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 136901614280857) (lf 963869282075770932) (lf 136901614280857) (lf 136901614280857)) (node (lf 990912328639266970) (lf 1103486373048336416) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293467) (lf 101166479114282) (lf 3293467) (lf 3293467))) (node (node (lf 1351717) (lf 1117010364661170262) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 7896107285733515526202) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 7453232278088559411208) (lf 57731139018789) (lf 57731139018789)) (lf 3342687))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 1008926172627337306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691323553) (lf 963872580610654266) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099004218327990436) (lf 7453250292487068925960) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7379382255801213173892) (lf 810742500255236140) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 900822190256619578) (lf 3020251173) (lf 3020251173)) (node (lf 7896134315035445444742) (lf 8043744296414825070664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958065) (lf 7453376395475658784780) (lf 1958065) (lf 1958065))) (node (node (lf 12013756563) (lf 981884783385329718) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 837764093791649836) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 8412724221582542372950) (lf 14698569923) (lf 14698569923)) (node (lf 141304358953183) (lf 909828290133966874) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 981886983751221386) (lf 1008916276754251848) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 1144013269854945332) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1103492970386636836) (lf 15101305045) (lf 15101305045)) (node (lf 3293473) (lf 891806191687614506) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1117015862219309152) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 9150620990736868098106) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 7453367386077380771848) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139275) (lf 963864887586111532) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 954873082366558280) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 9150620998433449492552) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 891813891221798932) (lf 1859795) (lf 1859795))) (node (node (lf 14295441557) (lf 900822189115768890) (lf 14295441557) (lf 14295441557)) (node (lf 9002857885867424759956) (lf 8265042159511796252716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376054855) (lf 9150621011627589025888) (lf 6376054855) (lf 6376054855)) (node (lf 17249018081) (lf 8781559994178788212768) (lf 17249018081) (lf 17249018081))) (node (node (lf 990895282853200020) (lf 123151745384455) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 855787295844155546) (lf 8412553067204515938358) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195735) (lf 134703731900490) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 104465953521726) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 94568201674796) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 1144050653250650123) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115941660810297348) (lf 7896161332227578953792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040878283) (lf 6051225687487578062860) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695919) (lf 864790088797028363) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 981901277200597076) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 1117012562409111628) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 828753600967917590) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 1116994970222805003) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120885333) (lf 1103492968507588616) (lf 8120885333) (lf 8120885333)) (node (lf 3178761) (lf 7453376408669798318116) (lf 3178761) (lf 3178761))) (node (node (lf 1297071879269629968) (lf 963886877818667092) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356211759) (lf 9371846809433940754486) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338081) (lf 7010393326728413020168) (lf 6510338081) (lf 6510338081)) (node (lf 3440955) (lf 909831585313407038) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 119856969113690) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 954862087250280500) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 47834058006599) (lf 9372062987713613070400) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648386740299874350) (lf 7010528436916257636364) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 11879587985) (lf 1116991671687872523) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 1035951069798908000) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843345) (lf 9150548947436481200212) (lf 1843345) (lf 1843345)) (node (lf 1153058410315284664) (lf 7453376400973216923670) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6789122479188201341064) (lf 1008911878976176192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297269) (lf 9372062976718496792620) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224209946) (lf 134702523662358) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 8191246172719034187814) (lf 3227925) (lf 3227925))) (node (node (lf 3422904355) (lf 981902375571374166) (lf 3422904355) (lf 3422904355)) (node (lf 140200551833775) (lf 9371981917422762115126) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789603) (lf 7453178234893030866952) (lf 15369789603) (lf 15369789603)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3244399) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 1117012563684425818) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115288670369) (lf 1116994970222952506) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273482279) (lf 792708308187611144) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 352267) (lf 837764098019508268) (lf 352267) (lf 352267)) (node (lf 3288702989) (lf 1026922979823222842) (lf 3288702989) (lf 3288702989)) (node (lf 8486466157489704943750) (lf 9150548940839411433544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974931) (lf 909804097522712588) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 1008906381418037302) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 8412553061706957799468) (lf 12550824099) (lf 12550824099)) (node (lf 5704818709) (lf 8486529212276024311894) (lf 5704818709) (lf 5704818709)) (node (lf 140204310388927) (lf 909811794104107034) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403094669) (lf 1035937874786959432) (lf 10403094669) (lf 10403094669)) (node (lf 1414164371814629402) (lf 9150539922645040398388) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 1103478677137915946) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 909828291610361904) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1035953267681312868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161600707) (lf 7896107289032050409536) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 8191246156226359771144) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253963) (lf 1008900880973791243) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 1035937875659374664) (lf 7449485359) (lf 7449485359)) (node (lf 1663051) (lf 981901273039798348) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 891794097059708948) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 954865384644313146) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 954857684640301100) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 9371981942711529554020) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 6494019616045590200356) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846491) (lf 125351037075467) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 7822284278442500816950) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 1103492972131467326) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391797) (lf 108864000032838) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 100065759813686) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 864785696656195628) (lf 12416508041) (lf 12416508041)) (node (lf 125908377215173) (lf 8265105220901695832128) (lf 125908377215173) (lf 125908377215173)) (node (lf 15973761226) (lf 7010456379322219577356) (lf 15973761226) (lf 15973761226))) (node (node (lf 2214731789) (lf 98965375254580) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1117009266021957716) (lf 1450033) (lf 1450033)) (node (lf 1958095) (lf 1117015860944044108) (lf 1958095) (lf 1958095)) (node (lf 16712130775) (lf 6494019608349008805910) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386017198214) (lf 900825487650652224) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 8486466138791496826924) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510256201) (lf 1103478675124649996) (lf 6510256201) (lf 6510256201)) (node (lf 3293449) (lf 7453250308979743342630) (lf 3293449) (lf 3293449))) (node (node (lf 15100813465) (lf 1008922874092453972) (lf 15100813465) (lf 15100813465)) (node (lf 34638576148511) (lf 1116992771199696950) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321377) (lf 630578721601978376) (lf 15101321377) (lf 15101321377)) (node (lf 3309887) (lf 891820485338775620) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 125354527219812) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 1116991673835913268) (lf 11745468587) (lf 11745468587)) (node (lf 56630687948871) (lf 1008916274136842312) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958095) (lf 765688909446594572) (lf 1958095) (lf 1958095))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 1543675923) (lf 1543675923)) (node (lf 1581233) (lf 1117018062114979940) (lf 1581233) (lf 1581233)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 8781559988681230073878) (lf 2105565) (lf 2105565))) (node (node (lf 828750302635278472) (lf 1035933476740448320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639129) (lf 900818886621462580) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 1103492969447112726) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 7010555475006696325162) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 1008923970718318603) (lf 12013838499) (lf 12013838499)) (node (lf 1144019871287656622) (lf 7822284280641524072506) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1859779) (lf 720650714149552136) (lf 1859779) (lf 1859779)) (lf 3178841)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 1026943867054456839) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595480224) (lf 9150539925943575281722) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 65427989127207) (lf 999900281473581064) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1400971) (lf 900814488306286603) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 105563317436480) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028807) (lf 9371927884122838220872) (lf 7047028807) (lf 7047028807)) (node (lf 1666396739890462770) (lf 7453160227091591118868) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268876947) (lf 1035927979182309430) (lf 10268876947) (lf 10268876947)) (node (lf 29140480991253) (lf 7896071249239915102252) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 9371981935014948159574) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153061708850118846) (lf 7453277327278972731424) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12684894357) (lf 1144024264971190283) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559963) (lf 9150593965840568942644) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701903) (lf 134702523875376) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 7453367408067613327408) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 1117018060974129252) (lf 12282290339) (lf 12282290339)) (node (lf 8338874188302428700867) (lf 9371846814931498893376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 909801898499457032) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 1035922479140667403) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 117657945423948) (lf 4228243495) (lf 4228243495)) (node (lf 981897982089117834) (lf 1117009263874179148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 7453178242589612261398) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 963872580610506763) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 1026915279751970860) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 1103463281693196296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227907) (lf 765702103586127908) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 126453166161996) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 8486367065097252634678) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612367) (lf 1103503967650562116) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522869) (lf 122058139566174) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 109961364430920) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 963864888458526764) (lf 12416589961) (lf 12416589961)) (node (lf 1026937276696404162) (lf 8412724209487914467392) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130857051963562) (lf 7453205258689818394636) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288604689) (lf 963869285364187188) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 1026938372986011734) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966972615) (lf 1144039658134208588) (lf 14966972615) (lf 14966972615)) (node (lf 17114783927) (lf 891813891356016662) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462613) (lf 954868683179196480) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 9371927868729675431980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449786155080) (lf 1103478675661520916) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3293453) (lf 909828290939273254) (lf 3293453) (lf 3293453))) (node (node (lf 106113677861009) (lf 1026937272601968724) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691405487) (lf 9150539923744552026166) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564941984) (lf 828744803935240200) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440961) (lf 999907975907491910) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 126454038880358) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550791339) (lf 963870386016665654) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821735768159698950) (lf 1144024264971223112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 855785093665898508) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 900819990360948790) (lf 5570224147) (lf 5570224147)) (node (lf 3691421747) (lf 1144050654995529848) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 8486529211176512684116) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 6493992588950267789338) (lf 1810621) (lf 1810621))) (node (node (lf 50031738740763) (lf 1144019866924613643) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288703129) (lf 8412616116499787612212) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920078253867210) (lf 134700510019610) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195163) (lf 8781442906086034505770) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 1035945571099918422) (lf 12013887651) (lf 12013887651)) (node (lf 175926223028272) (lf 8486367067296275890234) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806309) (lf 6272640657369000624136) (lf 6778806309) (lf 6778806309)) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1035951068658057312) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033746499) (lf 8412697184591615311930) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7453340364479616499720) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887797121270128132100) (lf 954857684640038919) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 792728653582860428) (lf 1026926278358106176) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4899512329) (lf 9371954905720602493000) (lf 4899512329) (lf 4899512329)) (node (lf 2007219) (lf 828753600833699860) (lf 2007219) (lf 2007219))) (node (node (lf 14295408787) (lf 1144014369970962486) (lf 14295408787) (lf 14295408787)) (node (lf 103916265447573) (lf 9150449846254446313516) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653250196) (lf 9371972930014716657754) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105599) (lf 7453376406470775062560) (lf 2105599) (lf 2105599))) (node (node (lf 12684796045) (lf 117656804573260) (lf 12684796045) (lf 12684796045)) (node (lf 105015911211163) (lf 837769591349788726) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451359) (lf 134701986414640) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309867) (lf 8781560002974881234992) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 1144039659006836836) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 1008911876090331200) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353597059760200) (lf 6272568601973985820684) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1433739) (lf 1144008871808172043) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 126454038577228) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 1035945568885194828) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 6272631657866327261206) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 1026922976333217803) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 7896161321232462676012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553853078) (lf 1103478674856214536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3318163) (lf 855785095276511268) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 136348770959436) (lf 6375596055) (lf 6375596055)) (node (lf 1548461) (lf 7896107283534492270646) (lf 1548461) (lf 1548461)) (node (lf 1144037465621479630) (lf 1103503968053215306) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473719) (lf 7453376422963449479230) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221798021) (lf 116558434197588) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275464) (lf 1035922482496585772) (lf 101166882275464) (lf 101166882275464)) (node (lf 1026937276495052932) (lf 9150611986836148224064) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 6272640659568023879692) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 1008905281906409524) (lf 1187981) (lf 1187981)) (node (lf 1450159) (lf 1026940572009267290) (lf 1450159) (lf 1450159)) (node (lf 1695945) (lf 8043744303011894837332) (lf 1695945) (lf 1695945)) (node (lf 9372063017957162926262) (lf 7305766419586253045782) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88520954912905) (lf 963875879145439243) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 9150611975841031946284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1103492969312894996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 7453340380972290916390) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 1117009263874179083) (lf 2885984291) (lf 2885984291)) (node (lf 140200686117039) (lf 8412724203990356328502) (lf 140200686117039) (lf 140200686117039)) (node (lf 13060754226330580041762) (lf 675614717875765256) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3457347))) (node (node (node (lf 10268778629) (lf 139648178380926) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 1035927980054724662) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007486189767) (lf 8412670170690432434248) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114718415) (lf 7453340366678639755276) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 954863185621057590) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 8412526040109193527340) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 9371981933915436531796) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 6494019610548032061466) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12550627475) (lf 954873081494143048) (lf 12550627475) (lf 12550627475)) (node (lf 12953526425) (lf 981883680853688372) (lf 12953526425) (lf 12953526425)) (node (lf 999919527894007962) (lf 1103489671583268896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 7453340383171314171946) (lf 3178785) (lf 3178785))) (node (node (lf 55528894275619) (lf 1144031962157006934) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421873) (lf 8265042167208377647162) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134550210374361710628) (lf 747672311913824264) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 1026940568519524363) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744817) (lf 981886979388571706) (lf 141300197744817) (lf 141300197744817)) (node (lf 134155788124324) (lf 765686710423339016) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1138699) (lf 819749693805658123) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 102264782553146) (lf 3020251149) (lf 3020251149)) (node (lf 8486430125394151096454) (lf 8265105225299742343240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105521) (lf 8191246158425383026700) (lf 2105521) (lf 2105521))) (node (node (lf 14161240211) (lf 981884780365135883) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 7822257251347178405932) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 8486511197877514797142) (lf 14698569875) (lf 14698569875)) (node (lf 141304358887647) (lf 101165405372442) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805797013) (lf 1026930675263766600) (lf 10805797013) (lf 10805797013)) (node (lf 34638576050203) (lf 7896161325630509187124) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843421) (lf 1103478676869480486) (lf 1843421) (lf 1843421)) (node (lf 3227941) (lf 8191264189316566958122) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 1144037459715145824) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161584323) (lf 9372062984415078187066) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 8191237149027105013768) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 981879282806915079) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 963880281621315656) (lf 3288719403) (lf 3288719403)) (node (lf 13490512009) (lf 9371981927318366765128) (lf 13490512009) (lf 13490512009)) (node (lf 1859763) (lf 909828289731313684) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235077) (lf 900822184887795723) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 8412616112101741101100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054807) (lf 9371981940512506298464) (lf 6376054807) (lf 6376054807)) (node (lf 17249018049) (lf 6272640672762163413028) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282853200012) (lf 123154362794060) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 846779546229620890) (lf 9150422830154240180278) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 134705074077790) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 909834889216999492) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 98966248153140) (lf 4630683653) (lf 4630683653)) (node (lf 11208532105) (lf 1144050654123114616) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853827) (lf 8265096213702441074752) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040878251) (lf 6272586616372495335436) (lf 16040878251) (lf 16040878251))) (node (node (lf 927837190414745734) (lf 900818890580885556) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16040452263) (lf 1008922874964869204) (lf 16040452263) (lf 16040452263)) (node (lf 1695947) (lf 1144034160575987788) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 7305658333195195957270) (lf 7986667575) (lf 7986667575))) (node (node (lf 819738705199775878) (lf 1116994971498381370) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505339063) (lf 9371900847131911159852) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510272585) (lf 1103503963624030216) (lf 6510272585) (lf 6510272585)) (node (lf 3211529) (lf 909817291662245924) (lf 3211529) (lf 3211529))) (node (node (lf 1297089471455674384) (lf 1008922871206674439) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 35738356211743) (lf 954863182198439990) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818464) (lf 7231754255613330292744) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506491) (lf 8781560010671462629438) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 123155503964256) (lf 581639) (lf 581639)) (node (lf 10994520702001000833034) (lf 963869286505037876) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 56630151028807) (lf 954873077803089992) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503584176538181550126) (lf 7305676342096147333132) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1319057) (lf 1116991672963498036) (lf 1319057) (lf 1319057)) (node (lf 12953460909) (lf 1117015863091724384) (lf 12953460909) (lf 12953460909)) (node (lf 123159128375440) (lf 9371909876321398472788) (lf 123159128375440) (lf 123159128375440)) (node (lf 1153058410315284664) (lf 8191246163922941165590) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720660063086346376) (lf 1026926277217255488) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526455) (lf 8264961099116549947444) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 1103486372377247766) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 891803992664358950) (lf 3162391) (lf 3162391))) (node (node (lf 6644129827) (lf 981902372551442443) (lf 6644129827) (lf 6644129827)) (node (lf 864796144299327662) (lf 9372062982216054931510) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1892579) (lf 693629116385280008) (lf 1892579) (lf 1892579)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 1144034161180262490) (lf 12148121765) (lf 12148121765)) (node (lf 141300197695649) (lf 1144016568389828666) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 882806691161735176) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 864785695515344940) (lf 614411) (lf 614411)) (node (lf 11068262641749675245580) (lf 1116994972370796602) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1646665) (lf 9371909869724328706120) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 8781559983183671934988) (lf 974899) (lf 974899))) (node (node (lf 46732801122309) (lf 1026920779659116598) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 9150422824656682041388) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 9150611998930776129622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310257855) (lf 7453223284083444187168) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12684845205) (lf 1117002667811340360) (lf 12684845205) (lf 12684845205)) (node (lf 1414164371814563866) (lf 8265105214304626065460) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 1103489672254357546) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 101166881767472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 1035953265466703883) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235342531) (lf 8265042170506912530496) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 891787499989942280) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385035) (lf 1026915282100977708) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 1117002668952191048) (lf 3154468903) (lf 3154468903)) (node (lf 13893198019) (lf 1008922871206674508) (lf 13893198019) (lf 13893198019)) (node (lf 2007269) (lf 8781559987581718446100) (lf 2007269) (lf 2007269))) (node (node (lf 14295670933) (lf 954865381221548043) (lf 14295670933) (lf 14295670933)) (node (lf 30239992635415) (lf 963864884029259820) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 9372063007504822370404) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7010528450110397169700) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 125353654517836) (lf 2214846487) (lf 2214846487)) (node (lf 12685107373) (lf 7896071254737473241142) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862863) (lf 1103503967247908926) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424565) (lf 1071965575314260038) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 102264783069242) (lf 11074084997) (lf 11074084997)) (node (lf 12416589989) (lf 900814493675225132) (lf 12416589989) (lf 12416589989)) (node (lf 117111478853765) (lf 8412679173491640680512) (lf 117111478853765) (lf 117111478853765)) (node (lf 15973761194) (lf 7453178237092054122508) (lf 15973761194) (lf 15973761194))) (node (node (lf 3288473613) (lf 954862086109429812) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 1144030863786229844) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 1144037459110920268) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 7453250300183650320406) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 900825487919087680) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322647) (lf 8265123224305089069100) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967253) (lf 134702523580428) (lf 8120967253) (lf 8120967253)) (node (lf 3326217) (lf 7453277330577507614758) (lf 3326217) (lf 3326217))) (node (node (lf 12953329809) (lf 1026937269984591879) (lf 12953329809) (lf 12953329809)) (node (lf 69823216705591) (lf 1144014369366573110) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490593) (lf 7305577260705321746440) (lf 141302345490593) (lf 141302345490593)) (node (lf 3350935) (lf 999906876395864132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 125354526933003) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 837769596450062390) (lf 102815948431523) (lf 102815948431523)) (node (lf 98530627489893313900199942) (lf 1026930672914759752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958063) (lf 8781415867995595816972) (lf 1958063) (lf 1958063))) (node (node (lf 1812111379) (lf 864791188308672523) (lf 1812111379) (lf 1812111379)) (node (lf 1450129) (lf 1144039659879252068) (lf 1450129) (lf 1450129)) (node (lf 5704933443) (lf 8486511196778003169364) (lf 5704933443) (lf 5704933443)) (node (lf 2105533) (lf 999881587628425238) (lf 2105533) (lf 2105533))) (node (node (lf 828750302635262088) (lf 1116998269764829248) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622839) (lf 7822320306140008218676) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 134700241584150) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 7305703380186586021930) (lf 3293463) (lf 3293463))) (node (node (lf 15235063971) (lf 1008923973604081750) (lf 15235063971) (lf 15235063971)) (node (lf 1144019321196298414) (lf 7896071256936496496698) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859747) (lf 6272631650169745866760) (lf 1859747) (lf 1859747)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 1026943869403299936) (lf 15369412773) (lf 15369412773)) (node (lf 9445602263833815416992) (lf 8265105217603160948794) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273252903) (lf 101164197412872) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 94567060308012) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 954868684320047168) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528713) (lf 8412724213885960978504) (lf 4899528713) (lf 4899528713)) (node (lf 2023669) (lf 7453178241490100633620) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190675) (lf 1116992772206690358) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856932) (lf 8043645201829859950636) (lf 169328347856932) (lf 169328347856932)) (node (lf 1098999269653364884) (lf 9372062999808240975958) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153061708849987774) (lf 909828290536620064) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14832378005) (lf 116557292929100) (lf 14832378005) (lf 14832378005)) (node (lf 103916399583387) (lf 9150611980239078457396) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701855) (lf 1103486374122078256) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 7453376415266868084784) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 1117018059967332363) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 954868679756578880) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 8781559980984648679432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 119856968712268) (lf 7449468967) (lf 7449468967)) (node (lf 5167996941) (lf 1144030862041055308) (lf 5167996941) (lf 5167996941)) (node (lf 8523817079) (lf 7305631311597431685142) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447049751) (lf 981886979388424203) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437260579116744491030) (lf 1035922479140929580) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999917328870719638) (lf 1103464381204840456) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3252619) (lf 8781415881189735350308) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 136347495530503) (lf 4228112411) (lf 4228112411)) (node (lf 1581245) (lf 9150449851752004452406) (lf 1581245) (lf 1581245)) (node (lf 140202699579599) (lf 134703328591940) (lf 140202699579599) (lf 140202699579599)) (node (lf 3359031) (lf 130854232637544) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 109961364463688) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275492) (lf 981879286968041516) (lf 101166882275492) (lf 101166882275492)) (node (lf 954873085387358340) (lf 9150593972437638709312) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 827469) (lf 6272631652368769122316) (lf 827469) (lf 827469))) (node (node (lf 9731940489) (lf 963869282075574283) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 1117010365533585494) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 1117019159478976588) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 909828289865531414) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929289) (lf 954868679756480523) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 8412724198492798189612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248285167688) (lf 134702523645972) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3162383) (lf 999900283486847014) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454617) (lf 1035944471588290644) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117051) (lf 8265105215404137693238) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859683) (lf 7305586267904576503816) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 1071965570348154950) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205138888510980100) (lf 136349643497592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550758563) (lf 981884784526180406) (lf 12550758563) (lf 12550758563)) (node (lf 118210990497987) (lf 7896161336625625464904) (lf 118210990497987) (lf 118210990497987)) (node (lf 17114718415) (lf 909828289194442764) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 100064618446902) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 810742496027377708) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 140753864720572) (lf 7453223280784909303834) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10404224882845061103626) (lf 109956263641095) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416622745) (lf 9150485879449511854132) (lf 12416622745) (lf 12416622745)) (node (lf 999920078253867162) (lf 1103478676466827296) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 855785095679164458) (lf 3244315) (lf 3244315))) (node (node (lf 15235113123) (lf 1117010364392734806) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028256) (lf 9150449853951027707962) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047258181) (lf 7010510420318724866056) (lf 7047258181) (lf 7047258181)) (lf 3539291)))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 1035951068926492768) (lf 125905692565637) (lf 125905692565637)) (node (lf 5570617411) (lf 8412724206189379584058) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 8191210127429340741640) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11611021453) (lf 954857688062918700) (lf 11611021453) (lf 11611021453)) (node (lf 846773498580123788) (lf 1035933477612863552) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 57729259970569) (lf 8486529204579442917448) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 7453232284685629177876) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 1144014369366392843) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 900814488574951468) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 8486529217773582450784) (lf 1761367) (lf 1761367)) (node (lf 17249067233) (lf 891800694129475616) (lf 17249067233) (lf 17249067233))) (node (node (lf 14832279693) (lf 117653516156939) (lf 14832279693) (lf 14832279693)) (node (lf 102816351084699) (lf 7822257256844736544822) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418639) (lf 134702926594110) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326251) (lf 891817192172601406) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 1117019160754192486) (lf 127005875364007) (lf 127005875364007)) (node (lf 55530505183301) (lf 1026926274868248640) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196222757368004680) (lf 7010438364923710062604) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1695883) (lf 819754091852234763) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 136349643374668) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 1117010363385823308) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 828752501456273430) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615582834835) (lf 1026922978950807610) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503480342) (lf 8043735273822407524396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798001593970114710) (lf 134702523547656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 891813892295540772) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 139646433067019) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 8265042165009354391606) (lf 1564735) (lf 1564735)) (node (lf 1144037465621446862) (lf 134703731245130) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3522871) (lf 8191246185913173721150) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 117657945825366) (lf 1105927) (lf 1105927)) (node (lf 101166882259080) (lf 1116987275789402156) (lf 101166882259080) (lf 101166882259080)) (node (lf 1026937276696404100) (lf 9371972915721065496640) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 69826438291535) (lf 7453232280287582666764) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 1026919680147488820) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 1035947771264024666) (lf 12953460911) (lf 12953460911)) (node (lf 1843407) (lf 8265105231896812109908) (lf 1843407) (lf 1843407)) (node (lf 2039929) (lf 7453340372176197894166) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349909) (lf 981890277923356683) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719541) (lf 9371972904725949218860) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033349713947) (lf 134700107366420) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 7453367402570055188518) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 1117009265149542484) (lf 2886000675) (lf 2886000675)) (node (lf 105015911309487) (lf 9150593966940080570422) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504023779) (lf 6125012661583527231496) (lf 15504023779) (lf 15504023779)) (lf 3195205))) (node (node (node (lf 10268844169) (lf 139648178307083) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 1116992773347541046) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023060679) (lf 8486457146985404858440) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114718383) (lf 8191210129628363997196) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 954863182198259723) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 9150395803058917769260) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 9372062998708729348180) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 7010528444612839030810) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14698111123) (lf 963880280480464968) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 1008905279020564532) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 1103492970118201376) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 855777394668585002) (lf 3211553) (lf 3211553))) (node (node (lf 29140078338053) (lf 1144031961552699403) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691389105) (lf 8412616119798322495546) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 6494019600652427411464) (lf 125909316706469) (lf 125909316706469)) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 1026940571136852058) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744801) (lf 1008908577555447866) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 7305703361494888349704) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 819749699509993516) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 954865385785163834) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 8412679177889687191624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17181819056) (lf 8781541968785162420236) (lf 17181819056) (lf 17181819056))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8043618180232095678508) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 141304358887615) (lf 7453340374375221149722) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805797005) (lf 1026930675532202056) (lf 10805797005) (lf 10805797005)) (node (lf 32439015923739) (lf 8265096207105371308084) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810645) (lf 1103489671985922086) (lf 1810645) (lf 1810645)) (node (lf 3162407) (lf 909820590197129258) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1144037459110920203) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235326147) (lf 900825483691229248) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 882780300735184904) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385041) (lf 981879282806915083) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 1008916277895102536) (lf 3288719399) (lf 3288719399)) (node (lf 13490495625) (lf 9372062992111659581512) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 7453340371076686266388) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 102259682131979) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 9150485875051465343020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839052823) (lf 9372063005305799114848) (lf 5839052823) (lf 5839052823)) (node (lf 2105569) (lf 828753601907441700) (lf 2105569) (lf 2105569))) (node (node (lf 990895282450497676) (lf 123151745384459) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 855786745484361882) (lf 7379562420672666271798) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862875) (lf 16443179112) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 909835988728627270) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 98966248185908) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 810742501127651372) (lf 12416589991) (lf 12416589991)) (node (lf 125907571876035) (lf 8412670166292385923136) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040681643) (lf 6493947545257412608012) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187857) (lf 98965106819124) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1026937273474383956) (lf 16040583343) (lf 16040583343)) (node (lf 1695943) (lf 1026943867054456908) (lf 1695943) (lf 1695943)) (node (lf 17114800375) (lf 7453232285785140805654) (lf 17114800375) (lf 17114800375))) (node (node (lf 963853893275631750) (lf 1144016568389681163) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841239) (lf 8265105209906579554348) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967255) (lf 134699302060040) (lf 8120967255) (lf 8120967255)) (node (lf 3227913) (lf 8781559996377811468324) (lf 3227913) (lf 3227913))) (node (node (lf 10805780625) (lf 1008922873824018516) (lf 10805780625) (lf 10805780625)) (node (lf 69823350956087) (lf 1008906378532192310) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321437) (lf 7305541231908302716936) (lf 15101321437) (lf 15101321437)) (node (lf 3522875) (lf 999903577860980798) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 123155503997024) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 1008905282778824756) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 47834057990211) (lf 963880277192048712) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958119) (lf 7453250294686092181516) (lf 1958119) (lf 1958119))) (node (node (lf 1450129) (lf 1144013269854748683) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 1144037460855996512) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 8265123246295321624660) (lf 1728595) (lf 1728595)) (node (lf 140754200461496) (lf 891795196571336726) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828750302635278484) (lf 1026926274868150283) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288719513) (lf 837768491838160948) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287405265141786) (lf 1103489670912180246) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 909818391173873702) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 1008923970718318599) (lf 11208532131) (lf 11208532131)) (node (lf 1144019871287689398) (lf 7379562422871689527354) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15504007363) (lf 7305631303900850290696) (lf 15504007363) (lf 15504007363)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 1144034160575987723) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545776) (lf 8265096210403906191418) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616103) (lf 891813890416492552) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 864785690750451723) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 1144016570135068730) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 8265123239698251857992) (lf 4899528773) (lf 4899528773)) (node (lf 811059) (lf 8781650055176219508748) (lf 811059) (lf 811059))) (node (node (lf 1243022085866012676) (lf 1026920777309929483) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 6863008549520194945170) (lf 864785691555921964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112149942421) (lf 9371972927815693402198) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 7453232291282698944544) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832328845) (lf 1117002668079775816) (lf 14832328845) (lf 14832328845)) (node (lf 1414162721943142426) (lf 8412697181293080428596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 1103492970789290026) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 7453340386469849055280) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1035953267949748324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161633475) (lf 8412616123096857378880) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 8781541966586139164680) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647179) (lf 1026915279751708683) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 1144024266716463176) (lf 4228243499) (lf 4228243499)) (node (lf 14698537163) (lf 1026937269984591948) (lf 14698537163) (lf 14698537163)) (node (lf 2007253) (lf 6272586621870053474326) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283269) (lf 954865384912748602) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 981879282807177260) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 9372063008604333998182) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 126452897726540) (lf 4228128799) (lf 4228128799)) (node (lf 1548475) (lf 8265006136212335362102) (lf 1548475) (lf 1548475)) (node (lf 122610245099727) (lf 134702925938750) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473717) (lf 111063023288394) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 105563317919808) (lf 13221568645) (lf 13221568645)) (node (lf 11879620745) (lf 94568201158700) (lf 11879620745) (lf 11879620745)) (node (lf 125907571875973) (lf 9371909865326282195008) (lf 125907571875973) (lf 125907571875973)) (node (lf 15973564586) (lf 8191048000041778364428) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214731785) (lf 954862082686615563) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 981902376712224854) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 1035953265466703948) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 7305703369191469744150) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929301) (lf 105562176585792) (lf 88520954929301) (lf 88520954929301)) (node (lf 135801968320663) (lf 8412697176895033917484) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120868937) (lf 1103464382010146836) (lf 8120868937) (lf 8120868937)) (node (lf 3195149) (lf 855785095410728998) (lf 3195149) (lf 3195149))) (node (node (lf 15100813457) (lf 1026937272333533268) (lf 15100813457) (lf 15100813457)) (node (lf 96111964126363120197550110) (lf 8265096208204882935862) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304993) (lf 7453151213295266594824) (lf 15101304993) (lf 15101304993)) (node (lf 3375425) (lf 8191264204709729747014) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 125354527252580) (lf 1122313) (lf 1122313)) (node (lf 11611234467) (lf 864791194214334518) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 1035937872303718472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718439) (lf 7010555458514021908492) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 900819990092513334) (lf 5570207763) (lf 5570207763)) (node (lf 12953460881) (lf 1117019161626607718) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 9150593983432754987092) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 7453205266386399789082) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 1116998270033264704) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 7896107282434980642868) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 134702523695130) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 7453277332776530870314) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 1026938371845161046) (lf 11476983971) (lf 11476983971)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 1026943867054456843) (lf 15369281669) (lf 15369281669)) (node (lf 1597507) (lf 8412679170193105797178) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 7231979435594699227144) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 9887652990688889487364) (lf 94563100622859) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 981890282084319296) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 8486511190180933402696) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007267) (lf 7453205263087864905748) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235091) (lf 1116992771199516683) (lf 117108257235091) (lf 117108257235091)) (node (lf 169328347856916) (lf 8265006130714777223212) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098995421161226388) (lf 8412724223781565628506) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153061708313116862) (lf 7453340377673756033056) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 12684894349) (lf 116553870311435) (lf 12684894349) (lf 12684894349)) (node (lf 105015911276715) (lf 9150620987438333214772) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 1103489672657010736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 891809490222497840) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 1117018061242564708) (lf 12282355879) (lf 12282355879)) (node (lf 46734412128323) (lf 963875879145537600) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500755017) (lf 1071931485487693832) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 1116987273641295883) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 123155503644748) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1008923970718318668) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 7453205264187376533526) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 1008908580172857402) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 1116987273641558060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951382) (lf 1103469878763061256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 7010555471708161441828) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 136348502523980) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 900819986133090358) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708973774) (lf 1103503967784779846) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3408183) (lf 7305793463174249873470) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 10201653324) (lf 11074183301) (lf 11074183301)) (node (lf 96768164659336) (lf 1008900884732313644) (lf 96768164659336) (lf 96768164659336)) (node (lf 1026930679425286276) (lf 9371954901322555981888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827437) (lf 7010501415318493364236) (lf 827437) (lf 827437))) (node (node (lf 10805715085) (lf 981883680853491723) (lf 10805715085) (lf 10805715085)) (node (lf 1369129474381430800) (lf 1144031963297857622) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040845519) (lf 1144040757645852748) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 999900282413105174) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349911) (lf 954868683447631936) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 9150593961442522431532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1103489670777962516) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 101166210678822) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453030032) (lf 1035944471856726100) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691372719) (lf 8412679167994082541622) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 7453160220494521352200) (lf 6913040483) (lf 6913040483)) (lf 3522881))) (node (node (node (lf 1188989884648439812) (lf 136349643374603) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6862972516324592599178) (lf 1008906382290452534) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127007083520195) (lf 8043735289215570313288) (lf 127007083520195) (lf 127007083520195)) (node (lf 17114718383) (lf 101164465848332) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 100060658843659) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 7822230229749414133804) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 9371972926716181774420) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 6272640667264605274138) (lf 2089087) (lf 2089087))) (node (node (lf 10404368998033136959498) (lf 109960223096904) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622837) (lf 954862082686812212) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253801626) (lf 134702523744288) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 909828291207708714) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 1117010363385823243) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926222913568) (lf 900822185156345914) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047258149) (lf 7305658325498614562824) (lf 7047258149) (lf 7047258149)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 1117015861950873696) (lf 125906229436549) (lf 125906229436549)) (node (lf 97322144410151951708749891) (lf 9150611983537613340730) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214755541699262988326) (lf 855758702970912776) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11610988677) (lf 954857684640038923) (lf 11610988677) (lf 11610988677)) (node (lf 846771849111306380) (lf 1144019868669952064) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047028745) (lf 9150611991234194735176) (lf 7047028745) (lf 7047028745)) (node (lf 2023635) (lf 7453250299084138692628) (lf 2023635) (lf 2023635))) (node (node (lf 10268876933) (lf 864793387331960843) (lf 10268876933) (lf 10268876933)) (node (lf 103915996881045) (lf 7822320301741961707564) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151175) (lf 9150612004428334268512) (lf 5839151175) (lf 5839151175)) (node (lf 17249067201) (lf 8191264183819008819232) (lf 17249067201) (lf 17249067201))) (node (node (lf 846764701211852940) (lf 117657073008716) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 855787295844221098) (lf 7896044233139708969014) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364418591) (lf 134703329247300) (lf 69825364418591) (lf 69825364418591)) (node (lf 3457325) (lf 909831590682116158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 94568201642028) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1144040758518464614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 1116998268757835840) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361843598311496) (lf 7453160222693544607756) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1433735) (lf 837768490630152203) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 139648178307148) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 1144031961552699468) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 7305649325995941199894) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 1035930178205564986) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091763) (lf 8265096202707324796972) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510272597) (lf 1103489669972656136) (lf 6510272597) (lf 6510272597)) (node (lf 3547567) (lf 909828290805055524) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 139647305891916) (lf 1318945) (lf 1318945)) (node (lf 35738356244535) (lf 8412616117599299239990) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144036915530088654) (lf 134705073422430) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3359035) (lf 891817186803892286) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 117657945858134) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 900818891721736244) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 9150620994035402981440) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 8191102043237306908684) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456905) (lf 1026919677798285323) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 1144034162321113178) (lf 12953460909) (lf 12953460909)) (node (lf 1843401) (lf 8412679184486756958292) (lf 1843401) (lf 1843401)) (node (lf 206716307161192) (lf 855766399552307222) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715094446217) (lf 1008911878707740736) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 9150620983040286703660) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 1103469879702585366) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 8191237165519779430438) (lf 3178773) (lf 3178773))) (node (node (lf 3422871587) (lf 1144030862645379156) (lf 3422871587) (lf 3422871587)) (node (lf 140200551866551) (lf 9150611981338590085174) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 7010456377123196321800) (lf 1876195) (lf 1876195)) (lf 3162439))) (node (node (node (lf 13490069641) (lf 139648178413694) (lf 13490069641) (lf 13490069641)) (node (lf 3288703019) (lf 1144014371111813174) (lf 3288703019) (lf 3288703019)) (node (lf 127008023044291) (lf 9150539933640156676168) (lf 127008023044291) (lf 127008023044291)) (node (lf 2105583) (lf 855760901994168332) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 954863185889493046) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 819749695282135084) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 8265123247394833252438) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 7453250302382673575962) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14698373275) (lf 963880280748900424) (lf 14698373275) (lf 14698373275)) (node (lf 16711622809) (lf 1026919677798481972) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 1103503965234642976) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 7453367404769078444074) (lf 3244321) (lf 3244321))) (node (node (lf 55528894341157) (lf 1008926172358901850) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691389089) (lf 9371846811632964010042) (lf 106115691389089) (lf 106115691389089)) (node (lf 134155788370116) (lf 7010528434717234380808) (lf 134155788370116) (lf 134155788370116)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p29439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a428e8607096e3e548afc06d091545661598063011245648aec38503ba456e1338797103e1e2c8325159856606d48a9d1531d99455e7ad8f8f1e0e3dec70d8e7b054e02240ee80d104fa42c28aacfb91fde3eea86fcef91e02393477f80630566021c13e90dea2a7380c068878ea2a316ec2de84fd0af1453e33487178e361c5a878d0f10eed453604482b3065e3b446eb8ecd1c7e03441c281dd04fa42bc133514b8dd61bcc20751499ea6451e1978ed4a28b20b43b8514381d604da8a0c02d08b544fe09e8106a27b11f429c4feb809e3faa89dc06304551d6e3ad80b0a27303b40ba510d80c6443289bc7f70ef205d289ac0e7098e0312899c0e722631324062512f83b208a2896c32f20c91f7e3ef8742a2570b6c06250d780be435a0bcc08902f144a61569064a24f039c892c093056e0312173c2e701891e9e05887a70271448e197878e8ebb099c00681748ccb02c43ae87f7101e1992002c0d10972001203ac0b10eaa20b43a18074a243017c09c511f81d205d288ec3bf0385001624b805f0009446e13d82cea2331d54058506784f20b4a418d0670455205e41888170d25444e02f9112a22f1084241511580be01e2889c03900e1444606782a70f1d443e068907587e20b5a3c7c05f21261fdc3c78229001a000c83a509380be1d2c3b69092a21b03c40d9808b070a0cbc0ba90ff2217422c3ba51098fee1e6a3e5c1b501121f2a883c1e90539441607a90ca8fcf1f343f347cb879e05d43e587f70ef1440e3ab80b0a203430c0e150ff81e204da87ec58b1a4143ee15c83e8a1f30f041f950f7837606e482d838b21eb20dc3e0c8310f8143ce845877ea1e320343cc50ef84c643b604b90eb8f361fdc3a950e9904a1f4a873c6b50dbd439641b87ef90621fba820d08b0f2d1efe82087be904b209c41250e38eba02c2870c2f5062d405e3c99017059d437e0ee90a3a146419286ec3f30e831d043df424184820d4a86dc6bf0b221bfa86cc2f50629435e832872f8e5e1e1a86ac2eb081d434e17b83cd071520ce41a883320b5434626580c4a19f0b2c12d50cd89ae16ea865c0690686051285ec2f521794326031875b0f1a02c432e822ea0fb098c058907d0f29431e4168792a18b207c3c550c38efe430640f8746a15b018c856472f8e5e42fe3d082d6a17b0c5481a838aa17720d43df50b986ca0fb239ac78b0e6a202c33050b784fe098a85ac31520af415c36f508fa11e1d3a859c27b2163098c857c795211f423c169500d80964032856c03700e142ae82c86dea153034c84a50a7905e1d3a0b9c7550f2602c40b98266a14b022c03181dd212e428e1318789214320bc3ca47e180c6425a3acc7590161001605887550eb21cbc39a87430fc2001403a509f903e1f8284ec787212d426e20c909708de1f963c787f70fc9426639d82d2a12f0774115509581621d5439787a105a5424e0388001026d424604b82cf0e9e423e41787a2a11b025426280c4a117207c3b447a78ed2207c3ac473b8e761e9a002c00508dd422641687648e630184398508787de0b5a842c80d0eed41c68388786a10706cc09b5081905a1e1a83fc82f0ee51f7e41687dea0fb20bc3ab507b8ef60712398c0f101621d543ab87590e5e1cc439a877b0ee61da40e281770b1604e283cc0f5028941de3b5880d0f1941d609b807120e71d94838c82d0e8541be3be8761905e1d82836c4a50a6541ae1758414a0d31cec3c750678f1e02c439d875c830702440c1506583ba08a20c1c0fd0305418e16780b10f4220b43aa50618122060a7f0c6b51fc11ef638d866f0e251cfe39f87bca06b40d43df505f8d5e1b9282ec14106ad416e35a86fea04f409c3df5059862e415e41187ab90621eaa829c6b120a51cf6412873d0fa60fca82ac2cb07e5414e17e8322a0a31c84827c6cd20494136084831686d31b34355872506d21b92371c6ab0e421b8a825c6ab0e421b82824c1eb00611d063a087cea0871aac27a9042a08f13ac2b050458d821bfa821c12d0a2941063a087cf07e940fe1fa8339207b1f3c3dac8350f6940ee09181a2a0731abc27a8587024614523d6c7ad07ea1cf43e95037906640d641a87a8a067161c37a503185e60c5a817c6af05fe049c191502d8e4a1aac1be86e490332064349502b8d8e1c4a814c7f30ffa1f12813c8351041409635586e0a0471cf43dc833885df209c3d642dd85de0b740625021876a1bd280fc2bf04ed17fe35685fea03b1b041e38336a037005c0168454852707a414982768a7710a429d46e78e461b9a80cc2d30f0e405e41687a0a02b0eb41d2501389a614c42db501187661bd2807c06d090a1b54241500d80ce03740ad8082a01720343b5500987560bfc19041ed81260e9449741eb83d607b4354500780da133424150058d8e1b2c2dc500389ae0312800c69d0d4614da7ffc4c90b6d3ff639286e69ff7163c2e24ff98d561b9a7fbc6ab0d8e1b9229dc095099a12ca29ac53b0d3e14d27fac5d10b9e1bd27f9c5c90b8e1bd27f8c5370a6a1b547f74fe9812a108c7f44fef898e01b4250842109093fb603384c7094a12127f5c06701c2129c0414fe9898a12ca7f3c4c7094a120a7f2c3bb0de93f8e0f78276900320c44004fe18dbe1bf44108fdf906a20ca7eec4f909f600c27edc68d06293f6617b83bf07113f5e0f782bd047d) (q (ReplayFast.packedGroup 6 0x1a4887907921d9443e15481dd01da1daa876c2a9011607741c282670f2a20bc3d18dcf221e3a5a206c2a91bf23be478780d1036a0e141f8875d03850b3e04582a9034205cc20681dd059e055c0a79097103e1e5c13383851e05425e3a38e111d4a424606890ac859f07741548069028a03a43b58f031ae2065c0cc80d7059e418e7fa81d6881b06840b98df91df210340ab8f52881b0e140da8069028a03a407a8e9d006e034402f808b02ea1dd440f874700e106860b981a11e023d347b78089036a0e1415981dd04ce1e6c3fb8779081a39c43c590171e26032c8ac82811e7209447c5501780d205540a2478b8112447a206cf6f056602240ee838504ce1e5c40f878b1f16012406a806300d2056404190971f3218542528f94845745940a241a182e60aa480b90ed1dfe103478883f10456418c7bb419f83421bcc0cf506382b201a483c8e671d3e00f47888eff01a60224848828704a23cc2115cf1107e23bfc0da82a91eee01a40ac90790455122e25f84a51f0108ae024806902b2094479881d91f0e0354041808f1e22034c77f80891d3e03b4021848b045510360da8089055201a406e81550296051400b80e901fe03d4041840d1cce3ddc74f803d019a03746c782511e623e1c0ec828704560fbc8aa83b9064910360cc819700d205540a280f501fe052c7bb80dd1b1e09441929155059f103437a422b80c60b3c83187a5103e1ccc3c2878b0022080c11584690bf23e042518f7ea2ab075c1c087230dc31b2c37050ed8552022c0ee90ed22aa456c7268eef04fa45a61318795105e1e8c117515b83ba0aa48ad8e7522cf033413e9158a2cb03a43b5515b83ba456c13e827b22bb094472c515b8552022c1c282670f2a20bc3d1822f1ca603348acc08b070a099c3cd87f70ea61dac0008096845f0aa41175155a2aa44de78181dd01160aa41288ef504f644dc131515583ba0aa43b580e901da45540348ea502a205128aac06902b20512117c0d3045d44de3ca882f0f461e5c40f878b0092035403182a900d20564041822b226e034c790cf21094a185478d513785520b4a897c0cd04fa00f4877512d84fa09ec72c50ed80d205540a2801701d20774154876b05523c0c034815501ba020c851c2511dea3c2c13d90a50c2a1294784476b811606d41c2876aa02f0aa47a58ef9036a0e148518f0f0ee70fc406983850552405c7a9475d81161e043be880d105e1e643b9875ca02f022c1288f2903b609ec80b8266a147022c0348155028a009400b80e901ea3a743bb8e5d019a09f401e90ec8eef037404581750eee20343cc848b04c905ce0b990a31eb63e3c7bd8f9f1e0e42dc86fcf170112445c06990dea22f09ec1288f40a1bf0774858c2a7216142de85b8e7b054e02240ee827d04c61e5441787a321bd42de06e82a700ce01247cf825102c23d040418fc304f6429425286151f7542ce0ee82a704a242cc7a050a3a1463c047a68f6f221a3b423b5c76b04cd428e15482d5216e428c7668e67065e445c88dcf3104a23dda88bc0cd21ff018c0ec8287203208a2851c2a9011607748518eb31c7e0e141338795105e1e8c13e90df819a0b4a851c32f03ba022c03182a921be393413e90a2a1bf0cbc0ee808b00c60aa41c2915aa16f0aa47a58ef91d8e397404581b5070a03c413e909d84ca1dae89b879a85ab0b543c98eff1d9a0cbc3b2876b101a1e341548f7720cb018c128912f1e611e4e15487931d660cbc0ee808b00c641943c5881f0f2e098c13d8fff9dea0944781479383ba022c03182a9070a099c3cb87950f36207c41787f70f161e8c3bc879301a644b40ee80630092035415480671daa3adc0b080831dd2129411586151dc51e4e1c281b500c60aa48329149065e45641288eb71d820fc488d4765836a018c19790fe85ab0b5477c44638b963ffa16acec701e206d47a5838501160aa40ba8777101a1e6413381db1e5209447a9422f87e20b520b9c22f21be3d6c7c78f071ef6386c76e846302e63a9c02881dd01120a9c06d87648f0f02243b4c743105a1e4c85b476581a242c43abc08f091709e4050417381e206cc06881dd01120a9c0318037215a1d0c416872d0eca1e1c0b98011027208ac25b841708d214747dd806d00f1118e06881dd054e118a03cc06300f2122c3a18607105a427203cc07100f200ec24691171f71118e07881b30112018c0bb87750ee6207c41787470ed21e2c3ab807100f2448411580b10076118c3039154a1bf437c7a68f4b1bf23be4763808b070a06d4078915d02e9458e3a3881f0f4a41d28aec0d100be0e1404582a90eea1ddc40f880d0e8e1e64133800300e1455e02f8070a1bf08bc15990df065e3acc7688dd71d9a0224068838503ba099c3cb8795103e20bc3a387a322ae41d475b5159811206440ba80ed1d25455e0688191215a3a4a86fc2b321be378c7808eb301a206e43c7515383223a5286fc2b300c602248ae81b50566454c7b7422fa2ae08bc86f8f4d1e9637e477c8e5d0552022c8a6c38501a200d413e90eda1da099286fc32f229a3aca117d15721be455c04481b5045e3d347a58df91d8e3974154838500be09f41328797103e1da487f422f836a022403182b322b238247b78ed11ce20e140ee80f1019200d413387970f2a207c41787330ed21e2c3ab8011027608bc0589161882e) (ReplayFast.packedGroup 6 0x44408784eb0c261ea486c46138e72184c7c34747854e08a4834874b2122064474f42d5879e0a9c0a280b10652077416a87691c363c1c78b874720863a9c3c490a104c6014406d87568ed30774153832920861e243c690a10f02099c1c28de31dde03441f881af03850b5619482d51c36410c834874b0322424475342d58652077415390430f1241a4850874b04ce0e146f1819121223a520a2c3cf01620ca43978145079e02c419482d50ed23c447bd8f7701a60a9c1288f3103b208a484087a110291da63b491371e0d1dce076876a8ed3077415390430f1242841338263070a1da216ac3cf028a02c416a83511ef6437c7834145879e02c419481450e5f3e3c7808f6f055e0e140ee848b84ce0d663cb90c504510d461a886a106b1051602480d5079e018c0588329054e051477f8f7b011206d416a815501061dcc39783ef1eee075c832906921c6122c2e58f848ee7123415380a91fd612947bf8f871f02106430a822d0fca11ba397cf77054e1cbc8324145879e0a9c058832903ba1dcc0aa90430f124284133826304f605141c28ffe828b012406a8083011605123b9c3cf0f2642dc78343cf9df23d6c7a58f4d070a0abc1e78e5d04fa03348578264879f3be47ad81b51e960abc1c28f4d01620ca43b98df9105a3c3c1f883cf0f924284133800d0f9520b6416882f83223a72416c0371df203b406881b5070a05d43ba8777a182455a3b9c08f1df23d6c0da8f4b055e0e147a6877300923c3c0c88e9d01da1dda398c1b70e61209e1579158903f018c418481d856a4322002c08d0009206e15390d6903306cc87b476b855e1daa40ac2a920e907b604881ec902706b48a1481180da44d2407c1ad224120360d6911090130ab4852407780be01da039c05f00e505d604481748453018c114409b810e026a131c08b04c505de044817688e30194238446f80ca11ba04bc087012d11b6032846c88e70194239422d80c608b209dc061027504e60308138826f018409b4099810e0262133c08b04cd099604582648dc31aac3704803904e20623fec82710051ee641387b88bb7207c2ed4733903e1cca3c2c81f0f091d8e40f87628fb320b488c472d905a1cb23ebc7d90fad1f1e3ec87c68f671f643d947fb8ffa1fea3f9c7fd0fe51fa63fe87e8883f204c20f48059026201239cc8350e711f363e68810900f1f3440447f98f9a1fe23f6c7cd0fd91fde3fb880e8fff1fdc4034781901a1e023eec82f0fb91a4e40e86928fb7206c3494739902a1a4a2edc7ff0bb5107e3ed841e80231ce400847378e6e0042399c73300211cb6396801080e3033c02f8070a087018c894502f81e20184841422f835608ba80fc58720854026365905ea00f0eac8174ffd8126407a373c6ab0dcd0a4e04982929fcf1aac7fe4fe380da3f9a259c0950965028604780a08c031ab430043258d620c9211fc06b047d09de04982769faf024c7f145158d5e1452242c06d0909052e034814a829b01a40a6408380ce020a0a4c0690291051e03481468c0b1ab430246038d5a180a28dc6af0a35145e35785168a271abc28945198d5e1462191c6b106450c9e358832686431ac419046e58d561b92243c06d090d12260368488890701b424147af82a644123cfc6c920951e6e35890088f2b10a4803478b80d63f5a0d0c71d0de905ce16390d0816305cc0588f5b1f1e068478b8f071ef61e2c70d87471d4e1d540a98f9e8e8f034c3a3478b83423c5c7bd8f8f0ed23c1c06981dd011242c23b4d1171f3d06867bd81dd1e0e02247c782a705923a9c0d0912f1cf506861648ea71e0e068470d8f8f1ef603443a3c1dd01120a9c3b490ac8343035c0448f7b1f1e01a40aa8049010605160a2848d054e018c0548feb094a3ee47e18fbb0c2a426a0a2d0b31f3d02c60b98069034202c43a38f011e9a3dbc04481b505660e140ee82670f361fdc3bc878b1f1608bc750815302891d3e034815702891d1e154874f0e8e3be47268eff1dde021c13e81dd22d11d1e0da879500c61d1c7018e671e22034401a83f100e34404038474780c60224154838503ba099c3cb881f0e8e1e7c068876b000201c23cfc2a922ce37223cac08905523d2c6fc914d1cb91d3e3ca8eff1cce3d2c70182c91d3e03440448037215a1d14417874f0132196404b479585920aa404587951d2a3be46f18e4d006e0774068827d21dd1e5604582c9055201a40da83850f2a07741338797103e1e7c0a28157212d1e7e15481dd22c91e560458e5d1d3a09f4076909c859301a40a79078816305cc0588f011e9a3dbc04481b5070a0acc0ee82670f361fdc3bc8f8b045e3a840a9822f0eaa3a82117c089227108ae0348157045502c60d08173045e3bfc7a58e03036a02c478883f105923a7c3aa81531eed1dc62f580308eab03d4206c06902890b260689101215902c605881571eed02c606b8f4b011e01a40a280e901ea3a7c20680d100c606d404482a9215a1d0c41687550ee202c40ba84b7077e0f040628a7f0cfa0b22206c069028a03d474f80d1055242b43a3881f0f4a0b5a167c7af10261e7a117c1a102e60b3c876840d045e378c777911f1d2a054c781422f83ba022c1548385221e099c3ca882f0f4645540a9822f1e29455674b822f84fe08ba876c069081a43b46f18eef223e41e474a511f81a20aa48b190aca1db))) (q (q (ReplayFast.packedGroup 6 0x1c2437a44018f061ebc6eb80f11a860774152819b033a425c37a838308020f9c383870921ad3bae3ec907a9be31ebc028815f03360674128808301a606ac0ee8063054a022c2528df121c6207c884826304f643226f8c2a503ba37c4131827b1b063b047a1883109821bd41948f47080220b26f8c0d3054a1e5c86287e11ece43223bdc1ab03ba0a943bd908701a606ac0ee8063054a022c7758dcf0f0603b484b8f67070637c402990df1f9d43ae09c910b02ed437e0d587970f32428484590850f02440c0bb81c5038612dc2ab858d0b820fbc71883e70e1e16dc71a851d098204e471485311bad42de3fb86629dd7023c0ee82a5009205647758fcf8eae098a775c0d30356018c152808b0f2e1e64850908b218a42143c091030fc212dc30390df01da07140bb85c10aae16343038067018a0b1c7e78eeb0c1e3ba27e7c1390a3a149c2db90b71f9d437e74980f1027214742938ea9216f129424450878356077415290b70ef703546e780ed212e0e0c05b80d303561e0c1f283ef0ef6070a3c1c329068620c46eb477b816e0a943c1877b0e76421c85845218a420f9286bce31098638d285bc1dd054a42dc13f8262a19719442ef85ed044142de06981ab03ba018c152808b0f2e1e6485090c5210a1e0488182290fc20ca485b8dcf01da08bc0e2817703860e0c2c683ef07ce38c43878e350c1e38ca85bc2a50f2e43143f080490106094425290b721933d1430a8f42a16f034c7b350b3a2ae00d473a50b183ba420486390af8452099c856c329214b0e0c1f2509d8a62457a84dc55702ed01060a280412133034413f8264a12f05d48788266a1270e0c0ba508f83d60882841c07320e2410a839c42109093c860878f2102213ebe35886ab07013c8686c84ed1e1b1ce43d4426184fa033413047e58e1e0fa2290c2c70e21101e7d786151f4d0b461a187e4808305140588041019a0b447298dc9080e094473a4407819a0774152912d04c61e5c8628229065239d406383ff02c2075c29084df20190b4602080a5018e05141688de91e1a0774152808b04f6202413187971e2a422c031840702be056474b8eb701da010c09c87330a3a149c20b8fe31e35101e0248f2101050b46063814501620b446a1819703321bd420387a31c22101c0ab8dd710620ca47c750638322373a7d8c4c722bd1e8e0eb81971fe90b4606382d104f2122e02480a085a302c40a281dd054a20241318797214243143d182290652122c128819705a20fbc0cc8da31f5e1bd4307882d1f61388e368871089170124063819705320282020c14503ba122c02090791ca501060ee8063054a022c8398dc904fa202413186070f2e442484590c50ea608a419490630592375c0d980f10272438c28e846b096e38a48af8417084200440208e22a0c737248318dcea0e741cc12881dd1cea41e613e8260a0eb0b1c26a80c4a0e70774832d12d04c114860eb8585034e0ebc290864ea0c700f404b448b828a122c6f48f671e1b3c341288f149ecf0774152827b0c25122e0a280b1091638446a183ff032e06647b381571bae20c419490649ecf350c06b9062901f1c3c16383ea891702c40a2848b101e3d9c0e48155032e066476a88310652368c832c6f51f1f20b43274f678162065c0cc880f01ae368c37a840720c520c68219077205d203e06b819704f60ffc12881611b06418a290c2c707c9122e0a2826583ba0986152861283cb0fbc1f24145828a3c3c058848b1bf23d4c06982a5077a3e3c74e87af1d8e0794130826483cb06ac41881e50e8609967b3911483cb03c484490c7101e099413186c50a420e1c0f283370e7e1a4a82fc0db01411e1e210845884c303c40d582a50e8645140ba82610f0d3d9e24f8f669fff42643a54f8f81a60a9401b91570e961cec13f82d2891705142454f5d807e076c3b4c09721d6098a245cf0f01a63d4c15282510ed23ca20a2c14509151d1e1948343205e3b1a245cf531cba122c79482511bf200d4066827d054a0b52245c0cd04fa0a943a34145891602c40a28f52906b109c21286a89063424c81791092016098c3a4800322ad0516194834303223b1c74e81451bf2034401b882fa2ae41cc817448b89163d4a416c2c70e0e0faa3e4c7191fed122e2458df901a202c43c9882f077a20b40ab87c91d8d20b61ff80d7077a075c0cb87c91d8e1f96865814b01fe0e941f283e7058e1f2e38e86d10b561c423e4c03701da06cc8ab87430e8a42243b081370272043c17986c5062a0cdc3d0c7b50f511e4e068878d854a1da613d874783b6184e85782628917064474e81451ea50f3e3908ff886b31e143cb4145854a05841288f291ece09ec0ed804304c61e5c3c282030bf23fac7ae40b181620f3c0a28f011ede3e3c0ee82af070a08b6194848a828b02c41e7822d028a399c19483590c26380a397c0e509c9184e01a80cd0517455c3a290a70516025a1acd11b019a0a9c87f42d5a11e025a116c3cf03ba0a9c0a280b1065208b4726827d04c61e5c8629042845b0774153835904ce098c1c2827d1cf505161e780b106521cbc0a283cf01620b5477f8f7b1c0606d41168f1106523dec1f882a70c2608a400180708c273dec1f880d10f1a1e040e1422d8652064474f874703c2077c0ec803701da3dec0da82a721221d0c3a2914521021d840ba8177045a) (ReplayFast.packedGroup 6 0x3c3c06780031eb60ae4157803300723ca43b4c29701410abe06781ab00be0224038915707de1d0c8609089228a0abc76380f1205e1d4e8568174855f01a406284b70eb20ac40b98f6880070abc3a191570002000c3b542af870a0abc8a290c70ea6003413347478e8e3d4a39bc4030572065c0cc86f50e361cda3a3c08f008237e47a58ef90022064474e80ed006e1d1c3a180770ed21dac7ad82b9102212547b0476983b6093479447479df203b42058f4b211245143a98f5b05721f743a38ec707ca06cc8494753870a06d40ba473787d20fac309c305074917f61dd829e808301047a944bf857244ca1acc1db04c60d6410144398bca1942020c253002300440208f8a88031f343c842d581ea05320b9c06902e509961949042808300440208f76828b134c84e410f854e183c33040b1883e1f6a04dc2c72005011e2ef865080830044781804704ca0102008c0b10022043c7a68f011ede39c4044809b1e2606ac06582d51c1200d40a28ea10f5e1cdc76842d59ce23d341568f1301960a2c1288f3885170a047ae409b9ede3c04738809b1c12032401a81451d421ebc76881b30fcd051607680350192077404482ad00c6455c3a187452102431c396876120861f8413182670d86176414083871e41026e1ff8f6f03ba0ab40318e7101ba09440b081d71e720a6c2c2803f0502098c3cb91090ea6026c7f58145201a12947cc88090c2a3e520a2cf931e020224750851b01da142c39986510872177c5a0410f802202c4023810f028a034c77f81dd054e393413e8612828b051484c8e67006a034c14541e185ea0e220a2c0d303c2399c0a28e0284c30ca41f241e183ba0a9c16a81e104c237246eb803d0f5e373a130c0d304c21ebc71f827d1eba0944760426181a6098216ac1dd054e018c16a840088d73a0c30a8e8a880303c40d5808901a6372413e8263212e0e0c20042d583ba034c128906484c3098416a803d22b90b5606990791c71098613d8f5d008638e20f0c1dd01a60a9c0f08dc91ece45720f0c0d304fa1da2087c0470022043c77f8e4d03ba0982087c047002202c40208e671e220b54701803507fe03346c782a722ae1d143a590a70ec21ffc0f08ecd0686055c3d7874f02963a7c015801701d2040407f810f012e0c4413c828707023cc436e86cb04423e1c35485ef0bfa3dfc24e864083c300d48ab87450ec21d0c84483ff0112018c0d980f1105e04e43ec8333065a039423581e103b212fc74f815d03ae172c2928f84897f043c088831509d23c3216ac0cd028b0a9c1288f31050e00fc16a40479df205147a54011816200440238f4d1e023dbc70484bf0ef63c4a7a1c4c7090537c618a87ab0fa20fca3bdc0db019e06ac04482ad03ba018c04783bd0ef6455c3a18745228a420486387d90ec2410c3f08267096e0bdc36187e71da20ce403487af0f6e031475087ef058e03b40888f9b0e5a05dc27684c30abd1f9e044873781e21cda3bdc0db055a0774031803300763e4c050827904c620243cb90a10c0e43048818fef222a11947ca4737855a077403191570e86422484087d90e5a04e48b087e0897f3dbc0c88ea1006e12fa384c13920161cda25fc3ff1f32035c156808f093e01dc3a1908121621f8405f877a88c7131c2724047802202c40238f4b1c06118c74f8f8700a2034415387090e961cec833905e88d7147425b908100c644ec303846b1f02457c7f784171efe00ec396446381a23bfc04482a700c60ef4076803708c63c440d590910e861d143a491450fb21d843c0822f02ee043c08881c505ea0e24275858d0f8a1fcc2af446381b600dc77f80ed01a202241538063011e0ffc3ee8ecd036620bc84883290e8642248a287d90272147425f8f8909863e1484d8462897f12dc16380c507d601b43878f81097e3e123eec3ff01ae055c0eb819705a110063cb90df21160ca4817404781b63d0c023826584fe0992023c04708011e4e85887428eaf00bc22b40479e860774152801101620ef40208de31dde1e4c0ae81571d2a3acc01b909101d6011a384c49f222910067a181dd054a004405883bd0082378c77783ff03ae06440cb8e9505a200dc75980eb0f264244023c7430e8a431c3b08267217a043a008c0b100223d347b78f9900920354033808f0eae37c2008c04901aa019c04780b100223d2c77f82a708023c440d580d3008e057c0ac8e9f1d9a03b41288f3103b23e1c31e8f85099203141638f890eae11c231ec5c30a4a0714879813888e30a9c3078443a03244ea20cc13921121d7a023c0831fd6094424684a51efe3e1c7988f81008e17e40ec8615083244ec3c487910fba1f9c403844308e2150c31e4401809203541ff816103ae06440cb819901063fac2e582d11d3e146c2528f7f1f0a14d47668f810a1614b456040118092035404582a51e86018c0ee840120ea3bbc83d815f02b23a543848eb301d6098c0d687972212422c09c851d0a4e3c247f18251082e3bd40218010a0f7020c12884a51e163bd4784827b0c2a202283ac2a5009203540b090a301053d0e0a28ef89be320243bdc60f0c2a3e6c83a8f948e1309ec1288ef4880301bc20047078232081c018426581a60992200c0db01620514020877b0f5e034c0d58063054a022c6f88d431bae03c42008759211604e42928e31033606742648ff322a2)) (q (ReplayFast.packedGroup 6 0x386c0388385045a0b220a5ce7b01963c5a058c0411d3a01040ee801104a6386c3b98dce80e3077470d8dd7070a1d94820826680070044001807101623ddc77f814b1d3e1ebc76680f103660ff415c824d1e6200e4889882f0e860ca48a290a502e9052e1fe82b91dfe00dc8ab8743228a052c0b88ecc829703b41fe82b906861cd41f58383045e05d478881b701c6055c7c281d70b56052a0b8c03722ae1d0c8a280ed03661d4c41740b180063ddc001804100e2004477f8f7b02e2399c01a91570e8a1d8485381b500c6022415987430fb242048918ecd049a3cc40ec817922760ca4195833101623a7c0a9875482e33dec0b88efe82f307648899071045105c606c808f056606d48918ecd00d20224031824d1e623e1c0ec91130e8642043ec913b096e183c7c482bb0189051617e832080e3000c0088e030067094c7bb4003808200440bc800300663c0c1fe824d1dea0ae41568793222500ce01981b703560ae415681dd0116018c0e180711bf2394c78f803522ae1d0c84090c720861f8413383290c0e0e0c0b883ed0e5a1c3c20b8f230c36051478d4071838601c415c82ad080607920e1c033036606dc04781c3051601a425f8dbb0e6d0a2e6b587368387023c0db81ab1bf23c7c03484be80e30ae415683fd21621d0c88982af222900ce01981dd055a01c413181c3050a39d20f2d0b10e8642ca0e1c2b907fa093415687932226455c01a8e5880670a2c15680330e860774863826707061d243c0908120860ca41e58f15057207940e143cb80661d0c840904306520ab40ee90c704ce0e0c15c87828067444c8ab911500660abc06c87691e7d0abe126849f1e890a2e15c82ad08061e4c8ab80370e6e06446ad400382f2010400880031e0e0a2c1e58437055e1d0a21bc7471c99107e2e581d6879705e4001801100820a2c72682ad03ba01c413182811dea0934781428b9e0e0a2c0d78eef055e1d0c8ab803722a50abe15681dd2102431c82183cb04cd0a2e783828b1dde3c0c15681dd055e1d0c3a49081218e1e04821911d04cd0abe889824d1de90a2e781840b01b23c1c15681dd22463acc0ab81d703223a5401b91570e864204863904304ce0ca41df83cd02962a7c04cc6d10e3a16ac38a400382f20104008800301b2038c04c8e7b055a0a2c7a0824d1f3d026615782ad03ba0e140388266800705e402082ad03ba022c031801108ce04cc00181b5055e119473d803522ae1d0c3a29081218e429c3b090430fc2099c19486c3070e05c416480990e5a3a9c2ec811109da10dc3ed841f0c2a3f0a232c1b5055e0ab40ee808b00c6064475380ed006e455c3a187452102431c396876120861f8413385d90d860e1c08884ed0d261cfc19c4003802201040bc82ad03ba000c0388267070a39ec01a91570e8642043f086831f8a183c7e140b1a28a02c2038c2ad0116018c3cb90a1218243148819157222a1f8425b803b006a123423286071d0241cc7414003802201040bc8467000601c47cf40798d021bd2038c00300f23c5c09982cb00e2136415681dd22261d0c84090c720861f8413386c3070e0ce481e83f280e301c412680391e8101e60478069055a0774045806303223a9c076803722ae1d0c84087d90e5a1f8425b841708d203147dd82bb00f23f1429884c31f8102c6076872d02ee026408885d908d213cc21b80b088cf119c0018edc88cf0ab43bd878f065e3e7c078846709b309347a04467855a1e3c19781dd0116018c01c91130e86422484087d90e5a04e43f084b7082e1474233860722be3eea0bcc041002205e426c875c9d8319ec38844d981ce13623c1c3fd07c9136615681dd09b21e0c750cdd71c220b461fe87af0e6a373c1c182670f3242141178de902ae075c1d782d08f0738441fe80f103660ae415681dd0b1b425c1c1878307c913662c684d89c13177c2ff473585720ff41a183e489b3136439a8e089c6b19a4327473580ce0ae404780c5096e0ab471a81ab036e3c7c04d84d31e463c6c30d87350fc138d603382b9011e031425b8049055a0774045806321c644247e74df9835606cc75b44d99bf21364704461387d20fac1d7861289b3100c0aa81d700ce0ae40478049018a136404140ff87ca405c07f83a49c630ab40ee808b00c61d6487190c5221242ba6fccea11bc7100c15c82ad03ba06cc07890970706209e1f28329106105e600880e7002205e43aec75d1bc5204e03188130eda41a4821475d84a63c0a0bcc04103ba00440bc858d1c360a14413458d855a0a2c12782531e7d09961299149208505e602082ad03ba022c031801104ca0abc6fc8e1b1b9237a41c2910d011e1d741338dd7038a1e6485080690b8242148818179096e155c2c68e312026031471482bb098238d26fcc0111c1201040088df900920ab40ee83850ed6443413380ed0f2e431475082531d4a054404187e1094a101a750c2531da9099602081dd04ca386c6e4876b01da418a132c041055a07747508e7b070a1dac886826701d238fc3cb9017218a0992750c01104a601040c88e9d9f3e07743b580ed1d4939c63418e349c13094c73a4df984a63e7a3f3c06901891dee0da81b31db90abe0da81ab1e2d01067a580411bf20abc72e80c9006a455c3a290a7050a025a342c6850de91d1e01a9156855f004406c808f008237e477c8f4b0e8e) (ReplayFast.packedGroup 6 0x1c8c8124d8f81fa05323c4c4cd0f1135ae17e8d5b87720c8a6a1c39b057e0f92516c6cd06c61b9206cc0d9014126c617787d291670f44182839e90631fec41d482f8b0a174a413c2df0829204e1be8fe6902304841914809841a0c823eec12706e60c8a3edc5830de91ebe2c185128f4713f42ba47998a261e5e35185fe8f270afc1f54789885212123c1c9b10cb219544598a2d08bb0844195445388a6006c22e47818d561c8437a477b884611523b9c1f906551dc6812869d0c011dae2bf84f70a291da617f83a48acf165c2b3475d89ee14623a9c3c107191d260bf81a686ab1b641aa47478e520bac3434745889613d428b47378896146a39ac2f3078e0ce2212c6a30c0217fc02d842508a91cb62c1870d89ea1452349c3b10de91a063e182ef21c1198e36c814106a916b613890148b1b1c9c37a45638bbe192a279c3bd074113662c084b782fe15d2248c5df0917112c2ff446f8b0e144a234c58f0ac5119e394906a88cb1ca437a44618bc61784018443789ee15ca20bc6ad0de90b9e16c82e6880f0eb437a44058cee19d413044038cee03121fed0e907e90fee09683248797048c28a43598896144a1a6c3bd07e90d1634b864a866309c4326432b8bbe1802168c271073d0ae617a838e855f0b7c207428b8e1a0e82133c5810de90996264826189c60312117c4eb0ac908b615f839b07d908ae04684bd0fb108a604780d7018905c620d849702e211ba0e1c0e5226106de01d80d1093a01ca0cec5e50c95066e2c281a882e31f7c03941378b5e13f42b940a782a61032020c1b9065e04da01cc5ed0ee100ce216842b0d5100461dc8320800700440208003018e029c01c80331c06033c0648f111cce064477f81711e6209347bb41719d3e00dc04781d902e20ae44088f811f0e125c30a807720e244ea0b8c1d91ef601c47668f771b1e05c2038c32f0eca41dc1144033802200cc01cc003014a029c0638041002201c406780c900723bbc7269153011e00dc0cd82b9080620448588f090e8601dc24b8f0a83373c1c0548eb31e0635c40b8c40b02ae1e8a054c32f01d6410c83b81368073000c03880c9019e029c02080110072394c05481711cf639d43d78de31c7d05c60ee838504ce1e5c84590c50eca05c471f40a99c7203b40548e7b08060ae401b90b10e8601dc24f8e8a815307743b540398072000c03880cf002206446be819d03361a1201cc00300e2010400880a9019e029405380391d2e3c5407682b903ba0ff484b83830e6a209c75b4039814a029c01c8ea50572023c40880a7080642c43a1803700ee1234076875f03ba02946f1909702223b541c18da31f4e141c1f28491069a0d1c0db8fa48073100c15c90b10ebe1d0c04787dd049a00e401b80770572023c408848d006e03b420181dd1bc6425c0888d6b1dc60e0c283849107ca3b841a2833f036f01540a5c83508a900e615c8e99102200e4754849500ed02a60018071019e01040ee80a3014e018c0548f171d2e0e14076803704ce1e5c86090c50e66105c03b87e1091a118430380ff1e3502a600180710146029c020801101523a9407680371f3e0774031838504ce1e5c86090c50e6601dc3f08417091a118430380ff1f4d02a606380a7081602a40ab819703ae052c6d58ff4829707741c2822d045502a605380a3015203b401b814b1b5606640cb868482970774031838504ce1e5c860908b218a1ccc03b87650fc2105c24684610c0e3b8c07fc4c7090902a6753910d1d2501c6008875d0006010400880710152052c07f8dc9019637a470887af1bc6375a07fc25301fe06da0adc1310b0e069207fc25300960ae4201815b049e06540c98de3038603d407f8147068e0c840988feb03cb13d428941c3814e39d479f8ee9007e0a041ac8feb0bf23b820a5c0a9029638443d78dd701e20ae41fe81dd014a029c2c6414b80a2077405380c7029603d40a8840d0652410c3c490a11f9d052e05380a504a606740e181dd1daa03c4418909706520e0c1f3819b0e36052a0e1c3fb080a052e6d186f48153077405380c7029602a46e480cb1bd2378c75040a984a602a40dbce7501963c52054c2530572077405480a7018e100c0db8155049e075c30985850dee069c1d783e50652410c3c4879121421f3413186630cd23a341408f46836f378c76a414b8296373c70880c7014e02940db8de901da077484b838305720ff41688dd704c2204a0dbcd430e6d05e640187f10abd052e06380a70296094c04782b903ba05e478a81731022122c13c826310121e5c3cc90c5210a410c19482df07ca0e0c1178ead0c363aa20bcc0a3014e031c1278f3f1daa01240ee80f11d4a010c0bc87971f9d05e60ee8063218a1ccc3f084170c0e3fb4203414b9bc6065c20182b90c26019c04780c504a63b540aa80ff03ae0d34058c5ad0e3a3b02038c003008200440588071036e052c0bc8dc9019637a20bcc04b04a605e20dbc0b10082000c0538011036e077470d838504ce1e5c86287e11c66183c73841b780a2094c7cf817983ba029c1c2876b04ce03a43cb90c5014e031c82187e10652451c30381510106052420384751fd901c605880110082000c0c880711c22029c0ad824f02f239ec7a08fc3007e0a041ac85f91fd63ee20bcc1dd070a099c3cb90c504ca05c68218329059101c60ee80a704a6)))) (q (q (q (ReplayFast.packedGroup 6 0x4182204c3ff08120e7a763c4ff1bdb10c43544621816a02cc211805900610d1e0d980f121d502662d587cb01321c7439687e91bda0b241a384f50d5e14cc2898fef0c421aa2459c3a911653aee034806703aa059275bc3a90de93abe3378ead8d9e1c42754c4f51d3f1b643544e778e564042735cfb10951398627c845686c30d846b54e5b8bba17fa3bdc6010bfe016c3bd4e558bbe09ac3264e4786060474192455f80623f7408d8514889f163c2af4447888e113c0184dfd802e4502514c3c707e910e604a80930871274e4e980049423023c049821b053d274e047809305be083414d490b889612a2066cf791cee09f47c64005800a033444548a3812a024c34e8650800b06d44858005110f221c45c47bd8d9e1ef2443c0950126011c392c657146d001600287251d4e221c42188a2910f001439288870b12280c7fb89d29407025404885810aed221e0028725110e3fdc1da851d000a1c9405e80bb07da16f420881c91f420f3443f49d393a6280c2c88a1093a7162c2cb8a289217090c48589d29bdb13d42d586d10a6d37060ea841493a706d44d68657143126b604a8093008d242e121890b0457161c1da822a9217153404a80930cae011c4e948438cb2242a3a7c65b0df9199633386868817085430043c98afa3ab2121c03f11310016002892f06f6210a115c6af08c900fe04a80930caa011c4584005800a00fa0dac3b5011e024475441718daa44f2066c0950126195c023893c807f0dec4264005896a023c049809106f60dc41da815b08160ffc4d6874f04860dec1b883b502b6102c1ff89ad0176025404780850126009c066803f000a05c41438e3b065e396a0b8cecb065e3d22002c23f0496001201fc08f01263dac1438e62800b181c0da83c9079a00fc7338e3b1cc239ac6e08061000a03447328625045639b201fc607050e00fc7658dfd1ee23dbc03080c902e23db43128f73045712f433240cd86f60dc41da815b08160ffc4d683ef017602540478093004e391c7968e9f1d7639547988f2b036a0f2411f824b00c2033479986071bda001479786251e6a08ac85f4e4784f2025400a8093004e3aba4d6c279012a023c00a8093004e26b41c28e6f1d5e395a4d6c279012a005404980271c8e26b4757c0470441090e7228eaf1df63bf419782871dee090c7784e6f850209ec7374eb390461eac86c4e47811e0244140827b1c8d395e72b827d1e6d3ab604a80910b4e15da754c58503a20692485c0950126195c4854e9f9e5a3aec1978f249c870254048857f1299056e0478025002a02440ad819e935b023c04980911c863bc413e8ef292af023c049829c929b13dc2bc48f3876e23ca49cc7211d4d24be1d9892e82e312e40b848c18672230436f492f811e024c47c48878e9e221a485c047135923fe04a80931c6923e616f829c91e7083414f48dba04620e2460c73f10551a4e35886928fd316ac2e9474f812a024c32b88f28a1b163c2b044b591820094206814d0266023c04887e90a1a236c25a86eb0dda1d3a46dc50d004a10340a69039118204cc05d8095011e024c04883bd07ca0ed40e48883033e042409088db11f21954479c0471221236e46588d10a9a236a465c6bb05ee0c5c3d08338896b12d41da81c908211d3e0d282c9034d12d604a8093096a0ee409083230d4a194225ac0952072023c049874f07760a7414f8883059607e449788f31ce63e7c1f987d10f5612d486c88ca91e7255c2a689629107023c0488585039606923a7d03911e61d3c4ab854d0a9e258c26f894c8e9f1aec17b808f012602441df874f1eea39cc19c81bf0f6e1ee40cf87ab0fa604241f9831704fa220a479d03911fe15342a7890b09be23ca497c92f0a9a255c1df88fe925f258c1df890a8e9f1aec17b83bf207d1436012840d0fd223040a680bb0a1a1bb41dd83b507720f943a747e9811e02440ab8153033d1d3e04a808f002a024c753891912de22e41df8f751ce60a048658f3a8a1b0094206814d118202ec04a808f012214340e482c90e9e0f940d386eb1d4e26ec48c896f077e39cc25a8f9e8a1b0094206814d2072023c048819f034a042409081530dd6160475389bb1416277447284eb012a024c87087b10fd214342208047146d2306012840d029a023c0488ea902a60b2446089451d4e1bac37681a4918300942068ea90592053481c892f011e024446081a50b0a153449c48c1804a10347548121118223ac35d82f30212053481c892f026602ec1da831707ca24843d487b506720f1c2a68e9e9d530094206814d207224bc0478091033e1d3c0e589391d5a1bb47544ead811e02440d386eb1d5315344a28ea78d961b92752c8031071209e1d988269d431bcc20a4e9f927202644a44e9d83e607d43544e998776417a74bc0f10f4d3a5604684bb0fb13a4e35e86fc81c7038c0624e81856e0a3c73ac1e904ed39c63938686906720cc410433d80d20cf225bc4fd096d39663c582569ca7373c0628091074938e671c8977087e26a271cc44108762612708c3af0de91fb687285608f9b1fb43a6433d80da14d219ac3350d1a0cf23cec7cd0f39380e02b81309bf3189411f4de98e461bd20bac1b301e205d26f1c7192049375e2e584e49b9f024c15f80c48207040c83047a780c21e9a6e4c1b302ea442c09c4dbb8e3a1c426d5c6cb1b47) (ReplayFast.packedGroup 6 0x193a0cbc0a5035a01a403681b11dca35a47f98f3e814b030405a848d014a13920c3c06b1e61029601e800f019e00dc05287770efd02962e0803d008b033c0e2403d80da019c0078e0f0b9200f2020c33d13e900f6246803d0a0e008c009806d00ce142c22a8e20807b019c03680690212207c01e8dc7008237840c7818702ca216c386885c8083042440f806700da01a46ea80eb036604e43b3876120fe00f46e38109018204440bb80451c423b34714855b1c5601040b2885b10ba025e2c3870c8083019c0368d41018206640cb86f50b9a1c6c2dd403d80ce01b40348dd501d600f46f081b308321f8201ec03d00ce01b40348dd501d601ac6fb801f20c204443af876321121d4402081391c3202941cd80970502380240fc06d00d21dac4e085350b12168c31f89c70aa227623f0c03d02211df601180130b0611522e4c77d001e04243f0806700da01a46ea81650a4a15242a08e2b10ea216c2e485c7204a1f9634f85148fc3019c03680691baa172c2928e2a8efb019c03680690efa37523c7cef914351df629285450a9218fc50f428184fa0a04703824d1bdd1d96036806b0daa18b2342c01f075e4182260c495091e3832007c00f0b0a3cfa007c685092a1a14036806b001e127c7b2400f8d0a01b4034800f0667127c773400f89821a14036800f065b127c7cb400f854e1a14068800f03761d942c4833d0f1e0ccc196849f0a4a21741bf837513ea42ac46947659e521a1603680670d0a1f840078589067a12343f28eb902ba1d94036806900ce1df23f2c00f0b121f843f2848d103e3d1c2c6481f80da019c3ac880d8926126471047e58dda064c2e947e180da019c3f244c180da019c26087e10fcb37446e647e19d56130600784c10dda162424680c1016a064c2e984e48efb37546f385250b8627a23b2c0670a46124c4f485c31bd51a1670784931c29130626086e90d0918be24d849f1f951306246806d0dea3d1c7198495093636c20c6c52513d1003e0078495031912f60ee881e872b0ab43f0418d801e01b4791800f093e126c79f862f031a172c2e3872700da01a478e8ee71f9636e406781ad072a1bd42608fbf1e1e12f42d38fe91fa11306034806d1dce06b4067806b1e5e3d9225ec06b00da3d9405f83f907ca203c1c88fd51f0612f4718439580d201b477381ad019e01ac7b28329101a3e5c03680691dce01ac7b286831faa0ad43c7418d8e4e12340368db709363f247a48f2482eb20cc873400f9e7e18bc71285c90b8e3cdc246806d00d6019c0118013001e124c24c8d411bee388474b84551b8e05d4341862b1c5e183c091887082eb019c0368d411fe6172c6f385c90d0e3d2c0ba818d1bc105d6065806700da01a46ea81ad00d637dc05f81c50efe1df4845907f0eca05d470c83830fc9003e24685c90b8e01b4033800f072a38cc74b8dc7091e37121cac0671e8e3a5c6e5400f80d6019c6fd806d00ce1d64716848d1e8e3fcc011801308aa021c2e5806900ce01746ed8deb0a4e06b406583950d0638dc15a84c10c36003a1cac0670b9637ac06585c90d0e382c1dd83951c0a09f4091883e872b02fc0108277072a191c6f2475980da019c239ce2d091e389a007c7a70eb2003c2394e9780263a6437a4e3380da019c6a0848f1a7d3796035806900ce124c6ed8dfb1bd638cc6f28527054e06b404684b91d2d3d2e1da8ff29e8f008c00986af0d5a1162712c48d00da019c715848f1c4a3d243938f469e93008c009851108a93d1e0338d451e4b3c942e94f45803e004c35886af02613d060bf830507413cfe2468f3b818202d4272462f9e76019c036862f1b993cee24a80671ba3124c6e84f398e7220823f1c52710b91d663f1909f20161d6400381389e6f170431f85510a9615144ec8875207227d279ac5dd0c013cce351869d0a713cc603382569e5f0acc8914eb78e523ada755c4951d553cae3d583189d5701b4317c49f1d5518ae317869d0c553ca60368f229e4b064c37a4f23893e12547d54f218e361bd278fc71b082d3c6e35a86fa9e2f1ca48104ef183b23bc277cc6cf1df13c561e0905a9e270ebc1f44f0f817e3c3a788c6d11c213c3e1fc83ea9e1b1eac18a4efd875e3bf2785c3b520653c261bf83ce9be30bcc6f8463f8c7e378e3728de31ddb030403680690b7a3c2c2dd4eb990ca214c2a2885c9c2301b40348dd989ea14e2372c0c10d963c2231fcf0d0dca3844787837f1bb201a40368ee5092a02d40eb8eb9019e01a40368ee500d63b2436e91151dda1d2c30a87ff0c7d3c3e1be86e49c231b941be8f0d0a4e1b9478788650a7e216c1b6806d0b0e01ac7b186ab017e21241978fbd07d60f9438c8e109e1f0dfc3724dd980da01a40338dd90a4e38aa786c06900da14d4372837f10b93b5e3638de28dcb1b94034806d0a6a01ac7d48ed71eaa149c37186c913e618547d946e5818201b403486e50e3216f42dd86cb1e1713f429c46e581821b947538f098d8e16f2783c06d1f513c0e1e390451e030fcc77fc7d710793bf62c0817f03453bee0fc82cb04ad3be6036806b0cde18ba77bc06b00d20bf41ab4ef58bba18b2779c6470c92189a778c2a7103d3bbe18283ad07413ba60ec82b522753b8e23781309dc3012406a80829dbb17943294ed58e363b02768c5e50c4d3b3621184b29d971b4c389456d8ada)) (q (ReplayFast.packedGroup 6 0x410610b8604a07f16c425b4ff18a9a153c5534dcb99e215446404bdd97ba152c5e04b9385e61aec19b42c985923fc25c5d03f18892dd66e58b751726152c5c54dcba082372c2a88b6ca0832dc42a78b86a07f15446145035979e153c5de502f95ca2ab42a58aca9c6f133c2de4853801e214a64cc06700d205aa645c091003a405a63fcc99191638dc63f502b9932322c8098aca993340bc8158c98a05f3374677854918f140ae2a1854f1909326664c85411a0d31fe671854518fd2f8e35a86bb0d6e2f8a814c54716dd408e26784d11ee129965328a66a0331044126841294cb151c532501787420e8c049900aa027151c2a88aa4a02302cc0eb815aa01b2a9c2a48ad0a0170c2c1868030a007024404781a69fef075c0d24ff585821c4a7f6c6b90d762f527f3c6450d513f8e088906f03893f5e38f83d50e293f0e2c38fc29fab1b5c11d85dd0c513f3e27386911f9d3c0678086fc9fa718b431484d509053f4677283c71e013f3e82685189f970a247b64fc589ea39ba7b8c7191ee13f0e091851a8acf05bc2b34f2f8b1e3cba7e0c3c721b517a636b85e90d513eee81c8c869f730c146e44fb38b2e340a7d8c6a5073d3ea62a48d029f4f15fc27b85130ed63e962118f9f80b2115a7cdc5e3041218027ccc4f70afe144a66bc6b50d6e335a7cbc57f09ee3e5602d80570a3113ce82d816f09e53e4e35583050d9a1aa239ec73d0dbd3e361f5839e9f170c141d34df1878e37c27c4c54d17b53e1e2c886fa9f0b06fc1a64f83877a41527c0cf6d05120fca7bfc5d51ef707e43004f778d96412a7b2c3af02fe3d927b9c2ed22553dc636387109eb71adc7ad4f6f83fe3db617983149bdb10bc6f64f698a8615346814f6783fe0c627b2c5750d321bd27aec2f31eb93d8e26190949ec30b2c14c4f4b85c23d2a7aec1f906293d6e31986de9ea70f7c36987149e9b1b543134f4b84220a62301c4230c053d2600789829e8f3f742894f438da21aa279fc6d50c61384e1d98e129e7302547ee85130a2a108c08d80309e6f2b842a88aa89e631a2c37f4f2f8b2234026edc7191bb53ca600789909e4b003c4c64f23801e252a78ec10921c137a63558de89e1f13fc0184ee785c20a82772c6c1078e1bf276dc0e503493aee3f9883b0df53ae638f87109d6340d40f04eaf8782439c81381e09d5740a411744318862108c2ff4ea983ea07a43004e0b9c1620e274bc1410a693a5681b86fc9cdf1b2c2994e578d92189a66dc58f0b22336a71bc5470aa231d2719c5010d5138c62c781749c5b40c44d883f69c4f3f7c6db4e2585c60a8215cc2b9206a436270ac3c1183d384e16f82a09c1b0ecc2324e0b904a439a301c2110c05381e1e090bc9c0b003c4624dfb842218126fcc54b0a9a327a6f7c54d0a7e01026f5c2110c01379600789789bc702040b24ddb8d8e1c52645c54b0a9a14fc6454dd78a9614fc5524dd38a8e2b026e8c3cd21a6373687a86fc9b97152c2a68b748e0f1534535463d84261c1a159c1b10c7906e67378e56815306e40544071856601c240dc0d110351a1604786848c5f12543174dc98d5e3aa2417c1cb105d1fa638e87e89b8f03c46e4456789de159a40ac0d3102920461dc881080bb1cb402e48278e52209a04cc6d101311f761d887dc9b8b0b146fc4db7878e411225bc581096d1dde38f8776816b0afc05a4a11876e284201fc659007d0d8609083609ad31c6c75749f38e3240aa15ec2bd1fad271e029822091a720cc49d483f8aea1a9c1d248338112022c15c481f89ae0b0406247e3860a0d4a3f0c69f20491dde1ec8eca8ec71b5c1ab86a50c591d7e35383568eb3135c38785ba8ea3160c28a456d820a15b2342c06701aa026a2e8c4f70ae9173e35488350b9b17a401845c988423d0a2b8c3ed07d60ea41d244c1820a15c483044198b0a0eec2c643418036108c76382fd1dc5029e07a8341014d079e0f3823e87f309c414c439383920ed438f8410865b0cb44e383338a8e2702196c54d0a8627a2153c5d7052718cc79c86de807b219403680690a7e153442e88751bc614d2007c03d001e125403480670926376a140c6670c5502d61c88292814b1c6c388400f807a1254007405d80d201b429a80c10ed63c442dd400f801e00f4249852700ba04240358069014a06fc05a8f3f0ba2173c2e58ebb067a25641bf89f50a9e270428a869f0d4e0a041fa83bd06b61c5448083c713f50a063e988250dbe439c35b89fb1d5e27ca05ac06d00d2217429a85890b9602d2052c52702121234036806900ce059442e85350b1202d439680a5035f008c0098454816b219431f855110e90296249875880bb019c01e84c11e5200f40078109091a030405a806900ce008c00984e508aa1cb402e85cb02d2384c291885c80bb019c0348f291ba600f4007810902c61f8a01ec03d00da3c8c052803d001e01b40d7832d05020294007803d06660344084848d018202d4036806b00ba0fe424f8f651fa20a9c84887431bae0e4c7e943f98046004c7f4876b08a90e4e0dd8e94866701b40348332850300f4036862e835f01b4084848d018202d401180130c5e139422a84570b9e1454351824d0c01029601e806d014a127c78e419783723cba052c0bf00da01a401080a5035a06ac0d781b11da63ac476d8ee5032e1a141fc83930ade0fa438783bb04ee) (ReplayFast.packedGroup 6 0x390c2af5135829645f2893c54f154940ae2a78543191940662c485d294db0f045364bbd8db2050429c439d826e03120a5c6ad075e46742ef85ff0c02085c104814b0b0e112475b9011073a157a22ac3c7213e0bcc2e187ac873b44d4007865912ed052e2ef85ff16861ab42ef877b0ca2158c160866b0bfe180410b8bbd075e052c33f86f482974674328901908aa008c375814b073a0c1483c902a873b1e2c1c0912719b6038412d414ba33a194422a80230052455c0a5839d060a41e463f439d8dd61e2c8938cdb00fa096a0a5c581233a406422a842103f20dac2dd814b033e054c8b3414b88aa10841ce814b0d6633f45ba8b8b22ce04cc3d08bb997722f4a80cd01b075e1ca41758cdb039a406486f83d1045a318c0cf50118b0e400c0919010a353178c1058600a34f06a40d280f71c05318e02c8130984b309463150798db241e289fc113227d469609181cb0ba6067c2b68514a34719cc3134e9587823a5486c4de59bca003c2a68982a34319b432641898312174a614cc290a86153c615519f8b461e8a8cec3af1b95466e091876aa33309ec1f95197890a16ec29e51958cce19328bbc27b03c11c061e08eb11c0e436412f816f0f5219342ba8fdf0cb616243805173a01a45cc21881e922ed46368c685e10c013dae15e918a9e5b024404983a4837306e47b58e63050e3cb27fbc0b31fed45ee04a917aa3270f041c55191899216f28c7c12103ad46361dc86010c0a1a9410f8454a31718ac89e8794907f05f441f4e9f89fa3a7a15bc2b7057619328c4c5df1e6a199c740864ca2fb45f41955187856e09da8c2c3bd1fc1460e02d85fea3030bfc191517f81fa10328bec5df0ef640328bdc423006145e626284b2a2ef030c13b517581d604e28b9c5df0c9a19443358431886212ca543c54d150d40d621784b2977340d42a88bb88f5b1eb418a517180d200c22acc7c1102e15641c5516f824205a28b6c3b90d4a3ccc4088323023210328b5ce370af145a626984848e6b1b0439a4c25984a0efc5f251678a6a31fa8b2c3c107e9404e81b90d8a01b177c2b1865103d245825e0c2fd1d3d1e867b687a10e692ef6333856297732ee45de854d1781336e66d8686974b1b5c5fa86a8941b2e945064b9987822e62624d0132019304e62483c1182504061ab81010d51458e05b83e89c671b6471951618ca219b413b515d8c021a942f085e3064a456e08c8030963f2c8c2a68b1e9baf0c04181803097eb0c1c5fa4b4380aa417a593cb2716ae152c5a14cdb899613925fac30900612ed6551854d154d28365fa83cd176924de66d8dd692632894506858b13f524ae49589370a7e24c24efc9df0a7e27ea82ec9df148215345124dcd8db2140418486a88abf161c2af4dcb8b0a163267eccfd22b6372a693c6d920b93156090832698631a9c1a94bdd878237341c64b9f87820f1c5cf4bd397ba2f4a5cec54d17392e2e5c58c311892152c62a4b8b9716153c2a68c2c99fb329c67e854b1a4d456e2a7854d193541ce1e08388951f0efc5474dd799ba165c6734acf959e2b642cb8ad097d7375c8394adf95be162c56b4bab97d60f345d54ba5878e0f045d251598f7220e26f4c5851bd103e607c80fb0d51455e0e380c49d6343641e08eb09d673acc8735113813a069241fc5050ae9180e1dd85df04e21934889860302fe160441f83a3058e1c3c3095155878e14328a9c4ef0ac9382e7058f1aa29b027414e51138d5a444c301c2710bbe194432684d10c0612ca1e9c3d3018945262c28e7685c70eec04e82e30539451e009802300ce01b48a2c45b095144e689c8acaa28729442a78a4c9583153c5605123804a448a8a0ca510a86294a614cc290a92310a89ec6d50c5144e6556854115a944de2068538a26b003c448513182fe15e2897c585075e0682896c421090d119e1b88466a2570f1c1f94ec789fe3b1c21951298b5635a2891c0150262400a890c8391dc9447e77f86fc8fdb1afc2cb84ef0fda1bea88ec3e10cee1c4a202c71d080a1c427fac3e11fea0e7a88dc5870a2944662a38ad2a22f151c66f51138b023ada597c655165d444632a8b7a9673195459c510f8e520b7420a4fd389f23f4a2e6c6d50d52179c2e6510d8a863422885c59709e5442636a85cea20b0ebc880c1c921bd43fe27584f3904620843f78fdf09e6158287bc36521ab1ca486a4b3b8a8e153459d50f3875e43be0bf8792a1db081c1098030a1d70fac16382c30c55439617986c11005437e1bd84668a1b163c28690e52089435e04084a8a1971c6c3378d69219312fc34350c78cea16da860c54315a142fe36086c51a1142ce1de90aea16311f431550af8d7e13bc2cb87ed0dfd42b62cb8cb6a15705bc0d150a78b0e0792852c16f0ac1428e1bb86e2a1430dfc371509f9b6e40dc7b64acf8b1e1644567509d93620c5a84dc4790a69426626785b6929b161c0bf894ca12f0ddc3e450938a6e14e426985baa1231394072819ea10f01440985073a0e62a8a83ad075154d3d0e27f8f42a0f70dd4408507989fe1aa283ac54115a141ce2a28ac0843f04a410f8324a0e3035c837c055034d41ae2c08780a0d3111c2ff4793874a1e4c1d050678d7a3222832c47d1e99418e1798338a09b1b5c23e862ca0870dec0b64fd78da23f5a1c9c37b0725035e0d181a701ae0282286c4eb0a19))) (q (q (ReplayFast.packedGroup 6 0xf0c34f884510921b4428f484992a640e44274845803a151c19683cb10b9147e00e80410a9a1b6419e8589128221244b888cd108a147c7e1484991f640e4424497180d6019c4b84941a0ba40e443d404187861a8434f801d018201a4033895911c226a40df85c310ea266c4c18165148201044fa81090b761b648798915128236dc4d7d03721c126a61e189590d421a7c060899b1482260c02089f50b1216ec36c90f3122a25046db89a59dfe45924cdc69f0da227d44c1c87507964602145c6a10d3e05fc26c83af051525c67818efb213d256600e896d0c7e1b1c36589710b2225624afc06d00d214d4480493182fe0ebc1d048a98956192a1e1c3c311ea22a248dc581204123d600e8547001e25f40368067065a266c254800f12fa112c47a490d85ea0e2a483c44b133623d632a89ee91530f0c4548813230227d246ec16f21a5236600e89310b22163c4f148c790f6164442e48ad92fa16444c848a98d2a1ca47854865948216444fa47379202164448d43c387861cdc36586d101823c9419e89b70b763e64225878f8caa28ca39bc3c30da21b54060800f0e6e262419e89af0b763e64225865514551cde1e186d10e6e3cec36886d901820cf402e85bb02123e64225878f05e621944d490591eb521962bf86950caa196470688ac8f1f23d432a890c8e6f030419e85bb1f32147e702844b118e195446e43c3803a0f0c03480670e6e1e3c0b5851e8f1f0dec28f47378392147e2a6885a87871b2c1e1887500d2019c0e48164878701a4033801f002604c40e4837b02d500060008138831b163c87f41018db20f0a00ec51f120e06344f486d900da01ac0348013003a008479985390d321a9c4ff81008a3f06344f4806d00d6019c00789830f1e12a428f82570e6e257c43288d9042a0c7402e914690cb07e44d2818d13d20cf42c480230026427c5128f1108b6084432c88a88f1f01ac033825b0a3f0b844548659134906360358067031a236475f886487870d7c77b418d831a286c1e189070a3e21921e1c18d14360f0c28e80c100da01ac179862b0cb6287c51285bd142a0cbc3c74a1f80d6063450d806d0cf218aa50ac18d143601b419483c30a3a03042de85250a4e3c1c7de873721d51e3e1e1878f0e6e257c772915920391e3e036806b1ea214b47aa418d831a287c28e8607001e260c3c78e9114291e3e0c68a1f0d723ad43c789071d862364179806b00ce42d40fc81ff04ae0b844544ec390ca01ac0338ebf86ea096410a820d142a195c4544eb5831a287c31b89830c66285428e86071d23019c011832d089639aa3c7c78f13ff0dac432478f8ec601ac033825b0a3a0b84454878f0cae28523c7c18d143e46c47a4476380d601a4352869d06ad1cde1bd88648a3f01b4035806906d61d8a1e1c18d143e01b4034851f10ca147419685491d861ae4769836b06ea241c46c82f3078604243b5873709de27fa1e1c86500d201b4769837511b20dac48382f306f6257c0c6898300ce375450f8e91062e05743d487b31d6a1ed441580cf067244541e183f10e863b3c2549081049a112c75f8a1503b23d6c89d451f9d86063450f86b90a3a3b24432837b06d60dd44af890711b20bcc291832d0a3e1cdc08483170f521ecc7ef882b1b6e1b7c51286150f1d1cde0c6800f1306287c036806b0b0e145439b869f0d462854153862d14353b26432818d143e14741968ec580d2019c09181689d8701ac0348ec310ca01a4036806b1d8a063450f86b90a3a03041b58375120e2364179833b0f6e1eac18b81090a460cb43b585b71d9146ee2bf86f4831b46ec31f8589067a06328ddc63f0b1201b403491bb0a6a148c4f451bb90ca0dfc03680691da546e638d8ecaa36f0bdc1df8336a36b07e412f8298a3671ca41728686a36317fc225832c85a30eb4168519f866209c47d851818a3a0cb44ec853f143d447638d911c98ab0ee462a44678762119a898c5812261087e1dc821e87f30eb41fc482f8e4620ba8b8c57d233d20fe2c0883e885f0eac8c040998b0602621a0c42f06811cc6044873082031b64080835720f245c28d7c1ad22e937a61dd8de8a35b012c0414809876e202211cc2390c51463686587bca2e717fc7cd8446a2cf0edc37a509d81ca434233ac1270ea10ff61fe86de880719d420140e38576038a1edc3db0189177684e9164881717742055151810205040b44e258b1e4112318c09d1c490af632682bd0c6144d60a583b9042a18043528325025a46327fbc091011e3fda794c091012a15e25dcc1430a7245a429b4b7596ea2e2c67e909f177138ce5fa8e329407024404a91511405322e3568f168e030ebc04880930176184c645414b88ba052a2f0c0d5014110c62f084490bfd0e762c0839c829738248b98f290e4e1374343913502963e6c2ef91610e0213dc2184701a26a11248d591731e521c9c26e86870d5a161c78b814b1f36177c8b086010862459c0fc8700a2e744d48d585871e52052c7cd91730dda1a1c2ef91611e763ce28b9c14b0d5a44d42c38f17202245ca8d5c451208145ce2c385df0bfe1804224845103f208248b984f70e02157a0b1c19f1b1e058a2f1c5e3041208cc18381f6a2fb08cc0fb43cb8b0e0f2a794c2eb226a161c0a585df0bfe1804224845103f208248b984f722ce1c067028f23001e3ca43808922a2cf) (ReplayFast.packedGroup 6 0x472429b81671ace0dac125825317a6361c343832f013636a28e5c1611b3d47260ac8d9ea38f1ab43578786a38b1a5434c853902b236828e1d0a10dd234fc6a084c71fde03148e0c673237f0b6c34351bd8d5a1abc03e84531a7d46ee27190b502121ab435784dd08a636c469f905da1421bbc37886e90396174c0cd80c50a62012416d81670d0e094482e50dda16a04243558aad234643728d8c65518e1468e37786f1038e036c0d450dd8d2a1a6486e846d899211b286ed0a10dd2437406251958c722b1a535c6ab0d6229aa8c6c23921d642d42709145a14245128a8c54d15c5451626d80c48c5b428435686970d2a1abc34c847d0c4e18b429c853304760b1426b840d096a005c01680c500fe45128a3c65519a9410e0e49042a26719dc343510986d64542875c6e921bb0b6c869c66d0d0d42d60849080896b1a6c37884b4a1431a5434c806900da14e2840c6ef0de2400a25acf2d096908e611c86ab0d5a363e68686551979337e16d823704b508e63568cdf0a9e08e46438c678caa319a11cccdf0a9a363c11c84df15a108e60e586ad0d2e1a5468189ed003a18cc0e38d0509b6416411c80c49b1f153408484df21820204630816d02ca0dac6c74cdf8d5e1ab466f8655195141761608298a0b319cc84e50338dde1a5c34a86e90ba6099429891a295bf1bbc34c80bd1e5216da567cacf15be2b9a240c4810a693b667ab8ed9065e3e8a7b0c3bf1fb20fcc12f8f609fc702741504fbd8d5e0eec819475784da405200cc0190ead3eae433801d231938ce719803081c7135c0714f9d84aa095c04083808c531b3c33c86289ec713f481a4f5580be01840328dd49e9f13d45de4f478d5e46ea78dc58f1e3503ae07581ad1fc517862c38f46809301242f04f4d80a6417a7a4c72d0b063c4602c85129e170f3417b83888f4b17948ca42d38f4a0b4a783c05120bd05161af81449df7199c0ce4ef781260b0484e4c618de21bbc0d14c319f3a18547a74bf38d3e30c25d9cc6117e60f345d94ee9819201ca244c4c709113b4e7ec83bf21b93b3e1b2823b04a93b2677f8a2891cb28dc45c81ff11c903c607881389d7f177c75f4ec381e205da75fc2b722653ad61da81a49d3b3a7413b455b9c56156c7144ea58b06174a748c42708ad391e74e8ffc8b9312842e44a33802e28ca706c2f7071537be39d88149667016c01884491429290604580891c8928ce0168456906b00bc016830f1069051e07e8146943f012c098499b9a3a33cc2a68d288f231334214915e8c77183c7748791100e18ea44cc2a51ec50cee030806306751cce1d982df053113c6845873309e245d244ac57d0b4e15d20a4c15301ea05223a2c14102d50ba61b2835306ae096c1eb82e90fcd146e2c3851a8ce30b140f3450183920ed486f440b88162cb43388b370a8e2cc42a484df1639102e3388b3708161a7436a8b350c6618dc5998b1d0bfe112c4cd440b8a02102c3388b37163a18e45998899112a18dc59a918d029514063388b37143e2cd43198b3309be2cc42808745145715345954501949e140423a8671166e287c59a863316663e6c44a8899145641040898030945719c459b8a1f166a18cc59986ad1f36225444c84470bbe03e2280c671166e287c59a863316663e6c44a8899149e020425484470a0228aa50fc5e508fa199c3134a1580b60882338c3cf06fe293a2e7c2db05da091c06286710c51102e2058b370e42102c59b83771ff1102e50f840b166618e458e85cf0426199c35888951132293c04084df1662151c596847d1e9a12a479986a30d4a04fc88446759bae00c408a83228b9f173c4cd8a4f142a27fa192c3ab0649173e33a86a30d4a1a742e7899b94662caa2e7c6b1112a226422685cf1c8e04744cd467594662cac520869f0daa2cb42a38b310cea293a520c6670942189a519c54d09be2cc2515c13f0a7128962c48f02943f2cd43198b33143708541954a158d4e41ea4ffc1270a2d27ee0968d6a93df3a9437f49e9899e12ca4f1c12d0ed5277e52b854d14a127062f2862893531314335864a93371bcc28a4959876225624c1c4b10ae525c61ae905292b30d740a2494187660b9439484129257016c8bd49078d821e8247ac61b0c1e3eaa46dc6c111b641120e1c1c308db131c299407580be01d220dc4b9083611b20fac27703ea192a022c5c30362011245ac45d116923662ef864c915b19a434348658cd219322e8c57f0ba1212638f8845876a1e3e35790328e6f07e412c43c38bca0cc201ec01d00d2019c1e1803d02d21cdc43a88c70c7d1cde034806702d21b962a3885c807b23d400e8737007a164429f863f10ea276479286e51f8500f61e189f50c7e23643b589c106fe00f239bc87b0e6e0dfc52047378a3e27ea1e1c7370786048c43d47378786277c00e43c3803a0f0c39b85910c7e460239bc01f00260f0c098801d0082270439b854d2142219239bc01d018216f431f8dee87870f0c091885c87870f0c46c851f0c7e048c43a451f8a8e00721e1c3c30a3e3e6400e85470c7e3c94372c44b0f1e26da28fc63f09ee21144fa43c3803a16447cc800f120e22b2020c01d0d3e010431f86c70d960f0c1e588c68787010436586c70c7e236434f86e50b0215d40b784d9003a1b3439b85c307861b744ac89df1256434c3e087d122c9010600e80410a9a)) (q (ReplayFast.packedGroup 6 0x18d4040898e8197228c8254071a0a2000c51b80930f4a28f431a898f010221e2001c8ff000610e40389051147901c6065800300e218443068609097241441c3892f0cae22e21c3ca45128a02ec04a8029002a024c04883e912de0f046ff8e1b1bbe3a4c1c38837102e15745058e4313ba116c4dd84411c2d12e68288a368197000c05d809301223e2c4598612800710e403888ff10aa18543ef8a3f12261b0405d8027047e025404780850126024432d853100061a9425c85710e620e9c4b5893f078e07b46e18ddf1bfe06ac06582ad0979215605d8027047e024c0488df31bba14c435285711bea1cc41d38385124223ac1e389488fbf0254049864e8ed302f42dd8dab0b7d1cc604780930e6200141d988f88e63024c048857a8e0f0ecc157462d812602441d683a28af70ea41d1455b812602441d5876880e310e403845098d9e19bc76840718176009c284855b0b6a15ec31a837d06fe0db411f8df70c1e38bc0498e0103ba0ab4012840d1baa02446f080951c5202cc42a807110a2137c70c81d710ce203c6f38e2b038212ec398457b8b6a0dfc437455b946e18d44c784df11fe291451b80bd00520054511855b0b76390c4dd845b13ba1104710455b8122378404a8e2b0ab6164450589f909fa15ea2dac8a30dc5142651e8e0f06fe21ca187c02f005a0c3a20dc20d18a90ba62ef802d04e20c341988047202a13440c084b2854f0edc1068298847316c471141ed8782447c8b241df89aa1f9a0e1c92f000904364008f0d0d1e17ea054c4790a7101ee0ec81df062901de35d90571ed900de0f6810900f600dc85a850b054e043403b854d015215342a785090a161ab435781c3047218b42da42398a9e454426f8aaa83871ab411c8ae10d5a137c55440a995a2137c89340778d561abc56a87070b82152c81785c11b6a070c6c085c31b7e07547f580a91b72351c6de80770fbe106a0e1cdb509c21ab434a869b0d5e1a640eb81c309b61d1c0ea8feb1bfa0b1417491368e0f1aac57284df0d5a1abc2dac4531b690a9e53586b10d561c1c2a782a714bd07b601b86ad0d5e07b4563446d84e20a7222cc65518c90fc6163909c862707442e942a789be299a11cc5d70d6e1b7c1538823062620042fd41ed8caa2ac20eac4a11b6902a626786ef0d5a1bc435784231d9a116c2b7906e806f1bc401b81d509be02a20eac1d521bd02a601b807b04721bbc374846d0b6a42840f684dd018a0fc405441ed8d5a1a6c37886af0122024c00a802908b236d46b98d911b5e142c1c281ec87e316d401b83f10472042405d85a30b521a5434c81cb18c2060c29c905d02c92ece34b91a087e316d4850846d006e08e434d86f11e5a0e7c1f885a904e603122dac46d176600dc34d86f1074216d4378869b1e5a1bbc34a86e9039605fc2e984dd04ca3fd42df4bb3806e1bbc37486ab21d62ecc85a89f5039609942e94bb388da1a543748c29176637e63348712985311b4614836b00f6369a614c6af185201ec5cf8dae9a2b1ba43434bb38d561abc68a902b19c911b603d846d06d6369a236cbb30b6a11b25d9c69b0de202ec79683e48b6b003c850897c88db08e4236809b0dd24322236c03707e31bbc37480a98396174a01bc07b006e02a2196c6bb07f905562da8ed481531abc3558c7f0472042437786f10152437c6c08b8b200605540e1d0a108da03120aac6e905b6366c34383f1176502a608486e92102070c16d8df90d0e055416082c5058e35b46c88d89015236ba0e1d0a10d2a1a640e180c4806f01ec11c81090dde1bc404084db006e37e480186ab0d5e03148a2832d13e937e637482db0d0e0b0416282c71b22362412d8daf0152055c6b64037891a01ec0408d47006e01dc3a5873b09b608e408486e902da05946c0836b00d212d406282db1b361a1c40a8bb3858e36ba4bdccf51bf2347a22fc54f08bd08e608491a281ff32546fc8c7a80f7042411c918d01fe01ec8d184e508db1a5434c846c8b9f1a5c298c093012a194222fc55119d501ee07f8239231a01ec24984990a6101ee07f8239231a01ec85086ef0d5a1ba4357845f0a1631ec4bd863318fa173c2e991c104c9173e27184dd0dd246f222fc45f0a631ab434a86af0d32114c6d88d9f0a62172c0ab85368a630dac1bd81090dde1ba42e98d7b0a6205946b38253235e1a1c6cb876d101e1cec40a8da888bf428435686950d361bc437486af0d32117c29c8533028216ac25a84e304ca172c22982db21be40cc6bd86871b2e0b140b982c11b0e36a41cf861507e22eca07fc239231a01ec85081090dde1a5434d86f10dd21abc34c90b501fe2ed42e784e308be14e429985a304ca172c16d868702e60b041cf81830345173e11c918d00f603fc35785cf0a162a8a2e7d18d0d5a1abc2298db10472463403d86af0d5a114c6cf80ff216a428408486ef0dd21ac452f8aa9154618cc0868aab21ba34fc03b87432112173c2e98d7b0a6246bc6b345cfa1421a5c34a86e920b2173c34350dd8dde1a5c3788ee1049606a482c913c81ff1ab4357854f232901ee85086ad0dd21aac35790b521ba124c24f849900f640bc26e84e308a636c469f80831dc2006c07f91bb237b41648df80c4a3770424378819a80f746ec8de807a97a7013c3c3407ba16a428408486950dd21aac3578699238601ec8e291c72396) (ReplayFast.packedGroup 6 0x7e41ac89130ace312c1e389ed003a1b24359869d042a2e3417987a1213e1eb46f880d318fe0acc07491728acf1b541da910115a112f61ac89130daa1b3c35986a10d3e181c2b387b70fa220dc49b89eb19ba430483d8b8d05e6166460a83cd06720cdc37e904510320ad426184bd0a02312a25ed0f922ca034c77884bd1d61166683d8b8d05e627ac4f383af09b233fc8808c4b078e36dc80e8ee507ea0fcc2cc859b056a195c85449378d661a842a18ac520f62e1c1798921079a0f1c60791051889248619c85252089159e36786d512260d6432b85670a86195465b45678fde1eac66e8b3f1242339c49b84ef127e303c1dd869d0d4209c42b3493f8d661a8417b83cd13de05d456285f121b241ec5c349218f821a7c2c084d9181e0f345628921170e24340b7893da2d615d2490c6a120f50d6636b86cf0d921a7c4908587127a2f6c1ac9134927b1b5c32a8bc692431b5c36a8bd50a862f3a26cc4d91c6e44c2489c6cf0d3e1b544898d089233195c5ac49138a8633c41e58ae69223005c08c80d691f309c432845678ca20e94255856691e70ebc3c7484b84223cd2392c72510960f1c1e68a8091d70ed420948e5876225c2192c2ff0649120e2a3854d18850d26210848283e307c41a4823e8e171c2c7f348c58e2222e634e864a8f3b033c03946258c4a13548af41df858a077a158c2b104c61e7433044bd811612f2459c7f70cc11006200913a8d031a0448648b1877602740d448a38da6221e38d83df1bf121fe8178bb51fe21544562487990de296432c8ab890e7195c59c486f8cae219e32a8a4e854f0b84153486398a61534623485f9c2a316a42acc4707823042428cbe118ba0efc610484d909a2ec41e68bf0909b0f1c1e08ba28c131824425c725151e2a7a423c1e704b91c963928a7e906328346124609941a20c41e08609078e2e72418cbab0a9a2ebc1e68bee900f195459b47df93be29723bec0d30f191da602d845a86d30da414f474d8cce2702392ca6d14dd1a4e17081f907f102fe39080bf204918261e083c7174116d62dd85b501890cbe07091ac817f02fc76b87210d3a228c19782b704c9171e1e38b9887ff30645ec83bf189d0e9e32c8b28856f0adc869432f8d964642142c24d065506be35f90668313195c32a8b1c82b71dec22940bf801e25dc14287211e7602fc81286cd1ff2003c4778ed713221a7c2e386ab1fe606240118013035e115c3a8832b063607e4462909f1e2e3c8a05fc00f017e3cec0c4806d00d61df42c18e090f3e25e44c48e391f9a3d7c30a8fc8817f3b5c4bb818900261c8435586dd0f023a641da80bf080e196444840bf9322252c05f806707d2248c1e08e1d1cfa3f1c32a815a850b382432a898483131c8481285891e7636ac76b8189001e26444be85971301062634f8f3b0e4215f43c085750afa0622001c9ad000500fe4188ffa800b04b434940038006001431980930f4a00fa002c3ff050a000c19780050dba025400a8093004e088471a87a50a62193c30486a50cb602041d3836b0d0609721d3ca3b12d202ec0498027012224441f5823f1dca0e9c7ce883d127a0b2c3eb90f8865f0a1400280150126009c497837b05d6088412e80810f4a1822142c005050a048419742858ab624f40a588b1000a0dd405d808f012625a41b0891107ca0efc7ba82851ce51a4e1dc8587200518260018609130e18dc5174387802a009c1108369070d184e30985430a9a27b2309c9c30a8e272a01fc65513650016002814b007d0cbe1d8897100dd052e047809311e500160a58005007d0a6e19786a50a61052e059814b03ae24bc01f414b8c26052c14d8369007e17f604780930bf90da600a802706d10a6e0a58613002a009c14d838704410a6e0478093053600fa0a5c5850d5a052c0d083bb007d052e30980030dba137c0a5403f908600fc20546138c2602cc0eb862d87721ac46e54613876201bc4b88611832a1ca43494609800618e4319898a8bbb3b246db436985c20882001c003135a0da451b45b5817a280a001c003017a00a43cf8f7722bd15c637586ed1fed128e2518512865f0ea479640cb85c21a1a001c0cb00060d7c17e880920a2221a037c55b13a5000e065857100060dd443c40038176032c21c8027047e000c0378259042a0834197457186ee16d22aec09501263b7225cc6a10d4a189a065c0cb07ff0b841c3c3bb12ad0da632a89ba819726b4065832f8e4a22e20adc0350c823ba4403874c8197032c1bf85b48197032c0478025002a0244197815b033e1bb41d781090262413c7218ed70ed23f14428887f109a211c431884b10be43842cb8e270f510cbe06580b303ae1c8c451902483730bd42ee40cb8176024c0488369205a1cc435086c70ae101c61828f2c800b0eec0ad4003935a02ec0598015004e000c03880cb12320e1c0418439147a08fc19780050e6225bc0dc83bf128a156c31684b88373023c0498c3104a206e2002c0bb07fe0f94497800487ff023c00a8093004e156c1ff8221075a0a721ffc55b04aa3e741ff83a902b50cbe0658439147a02ec013823f004a0e1c2068919049e0bac170825312de0cbc61883e50ab6239479e86151e4d0cbe1df89450ab6239475e832f1e4d12e61108f9c800b02ec0024387819628dc1c384391479001600283e483730a6c0dc88b8870f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40d26efcd1f1a1a14fc67a4ddd8ab60fa26ecc3ad073d374e83c8e3288ef11dc25c49ff9fba27fa282c5051ba537560e585850bcd374e2818030855b14d427e85ba84c723e4268833083bb077415682629b8717b4137864c88db0eb423641078a0a041a6ded0012279207e049881e81e314940784ccf98de32c421f8cce9ae703447ff81b69ad73ecc6904b238a9e15345914d2789fa14da47acfb511ea3d5a329c0bd095e15dc2bc809b0d46194a556cc49155933fe04580871cc922b638d88ac8c0b18148d4844699cf09c446c4cdd86be35aa653c6a709f213ec87683fa900f201c668865916b5201e32b88069927195c32a840a991f07e486c4c8384de17b48be4c5d8d7a163c37f480f901e0fd23dfc3bf0f7e2f623a2c0810e890d560a0836b06a9313e27a870d1e9e2eac210851295172a1432a8a8a97ff171c5ff4c4397ea00c42f68dc8986719545b54c3187823072614c4d109651bce37986ed0fa220dc1fa8beb1e293096798856098430b1c1f44c1d87ea43a487346058c0a17fa60cc143020d1816230821d0c0930568d4906897e314ec81a853897df081410780308f5f13d43d74beb837e40625f0cf1521ea2ec25ecc3bf1c190d6e42a8cf6868f0efc17b83471b6d092e125835a979f01047084bc1867e0f9a4d7c9af1e29214635e8e94909b21344284bb580823bb211cc66904712ec61e0890c872b38341c480f120ee0e525d7c3cd21b52eb61e690449757045c0928030808b00ec0224ba18d7e3e1a318c3b50c612e76002901095972b2c3de43138e560c4a380c71b1bf111fe36a847e88370dd420d46298bca18a201ac0351dd100a60148700886f15fc21b41558da20552520c08714812e6627a8f4886831b641a04b8d877245725a8c4cf0b752ce62c291a4959f40fc8794acb9df2432a562c5871e711c0600a870095831ac45e049e793ce44e22f4c3070bd12ac62c08f64953f320c6498591191d211e423825a951f15bc84c434f80ae4122078c1b301e100ce1a78032865f057c1974a8180aa108c22b475f8d3e1d7a053c0a7201129fe3dc833694df0d94071c71f01c51dde33787768b6716cc76a4a6d826614f2535c3bb0f0129960928a57889a145a522c6bf078243e477f86fe947704248554a2f88fa1b5427a8532862716141894a0d86fe1b9a3edc6af0fb50abe1d98729055d282e36a8538873b0e7425780c4940719e40ce49ed875e16040bf80d693cf279c2a48ac093cf2a8c2a18aa493c72fac83a8ac493bf022c83e42c98592174a4e9c53901ea44da0fbc27503ed1036161823e84830f6412040e381c61c52053c4f50e1a144c02c8457005a109c210853902a610340538dc8901f40f419b466387a20c14331476385ee205a3a7c5c307e91a262ea86890e9e19321a3c8db106e1f041a3919286df0dbc75347598782436a2dfcca71936151c64642dd85ba1ca4475441180721942080c2c70e1e10444e980910b7e099426b82c70e1e10444e98101076a16fc048910f219a05fc85c45bf858e1c3c20889d302020ed40d484110e1e16fc86687290ec63d1478b45bf876a104438784d70e561d643b185bf214216323b1c021076a1c3c163856f02fe0fb41b384150ec60b948b0475988220ed47a2858c82030b1c387841113a6135c40783e9075e05fc0bd81a90b7e1b643ac801300d201b46ec89df020204c24efc411058e1c3c1f489d302fe135c2df8759101e1b64034830500d60dac1ab41c5835a07123acc2c70e1e10444e983e902fe1d64048826493a7069475a8f12882316042c2875881971c8406540e38e3e104420780e30e25272e33487768a43148438a49c3877e0f34619404589360114861879c9383069402881a2931f015c02981a6931708cc69340fb81f63c3a2d4c5a9098e14d24c0c66912f31b4438d871292ef2e7c5d649718cb219545a7496b998619645a849698ca225662688ecc853f09c41d6829e8fb71c9c3ed494b8656016c7044949841e3b9a4a2cefb0f4a14ec779493f8e360b6c8994937a2e63e6c23084472081244e7b690371dc90f0e33383c2919719b486845e78776068a23fc5e708fe189a1c2cfa31ef20e14782481988fa3bd21aec3b7041a0512120c3b105fa25641ae8241081d1e868a88ac88f2f1e5c5728acb0a7e2b523cbc79721822b123cbc54d1ba50b3e5588ab70a9a2af2130c5631d22192a058c0b104c10a3614682cf0629166e358916686b3112c3cb851684db1a7424540e98d3e03a43d0835904d912f632d88d886b30f2c25e865715c109b634f80e904da0f2c52b426d92261a7c35086d501d20d6436784d90f420ebc7968587003a166c1e58513088a113456c855f04da0e941cf816f21651f96277910a8f431b5434f80e90b0e1e821acc0e90b0e1b5434f83590f43166c289844b196e195468146078b0e1f922cdc3cb18910fee1dc83fa86b30d6454480e90d3e0f2a2ccc6551839159e258864a86b303a41ac89130daa1b3c34f856707960f342c38acf208a20dc3d58515021204b48708a668acf0d6448983cd01d2161c36a869f0ace411441b87ab079614544f18f1d14c9159e1ac8913079a03a42c386d50d3e14941e5851513c6299408488ca897b161c2a483cb0a26112c55340e9897a1b540748f6919d503a60748543195a212c32c8b3e81d312f436a8d030656) (ReplayFast.packedGroup 6 0x1b4438d903f080a062233ac6d10e3631b481f8659164a10163348271080918fe334871b066209c4352869d1c6a405454787108c531c6c36983df1ea600748638712816331fc76b80b0880b017438840b1880a003c06083af1106467434a911d0161101620285a78caa2a82202cc9f0b0a2aa40e587e90a86321a1edc5eb1e850f2601c833082f341445dd40c19dae05e4060800f076a160438d866911fe1bd434a86970b661c0475c864b07b615bc0e68c61180a3c1c75a41a1876a16040d0800f0792169c34a8404818305e438d823918fe01a633485a700d203048a7869f0da621946a1889486e71b4c1b945d18caa309a2e2c65517ed16ae8288bbe8ad7140443f43018d421a9418083fb8e023ff443242bd8bca0af21b9c00f07b229ba120c6d304810d4611d862884cb003c1324293857e07d41a88e4682f33b5c0bc405d9c6a0174432417987f631946348bf706e631c463684eb18de0a4c5db86d30d6e175c38d86690cae2c747658711077a16240bc82f506ba2daa1bcc379115905e640181790f8612ac1c4825f1c690a4e35b85d705ee0a4a290c6690e8d0fee32a83fa8a13003c334871b115a23fc462864b097e1a7438043fb8cb22c941c8c2e111590de600786d31d9612fc38843738a1214ec50143518d3e40d42b58ec0867b19ec7b84333875a0dca142c5d10afe13dc2bc84af0d5e3adc13983970c920a1474f83ea850b0e442c685bc832b09c47d888f8830f003c1d7817f129a12c480b4127801e14144c18030818315f42d386a30d3a15cc321806880db0ebc3a4406b8d5200e6007803880d3169c6dd4067951e192a02ec5eb13d1008e007812922b5003e00782eb00ba019c26f802280cf003c035806706e2096a02ec05d001e0dec429405d80d6019c12d4041825a0fec3538514807b15fc3ae401f9b461a7c3a8401d875e3d02007c03d003a007c26f8041001e21d2020d04b06ee010200ec01d001e01b4033803d09522234435844b10b500f6007885280430efc8cc8fd8803b003c0ca401383463a640cf400f803e0dac00f800f002600741bf898c803b007c009801d0026003c47782f3109e1aec03580670042095c0fc8f6d0f523f7c3da88ad13220f1c6db89210b120cf44be4021803e004c00788ef050a003c4c280210cae224417086bb109e1b7c41187c100ee07e400783f912460efc7ec873d0efa0cb2010c00f109e01b403580670c66262477c862b1322196c48981f903fe095c1708890803b0dd470240138026007c1ba80690042017400e80c104420dfc0fc84df007a3be438d8fbd139e276446689d50c6601da060c2110182227432c8994818301b4033890a80d3030426f8069233640e41e585b70d3e1a9c1fd803d030e1c6c341871080d301a4170818680d300741958332804722b401e401d824e137c00e850700da019c01180130952116c2a689b70cb222d201ec04100da01a401e8eed0a69049e1bf801e80bb137c02e806900ce0594093812311f5049e093853f0039049e02e801d00d2019c480895f0b12059431f8915024e153447d4127824e2f3a02ec01d003e05741a8890112be01742c488fb0c7e153448a4351803e007428e8547122a0de431f8041007a16242c5871912062ac42904333913a195c4e7401f86a2137c00f41958caa215a00fc01f032a216c199805d025a2f3a199c195003a1f243728874832b06542d5801d003e3b1419985ab1d8a007400f806d00d601a429a8c990cea16240df81090242233402085390ebe23ec81887b10ff617120cac01f0f923b144ec401f8f92065400f88e112a621d20cac88d06a1007e1a887c9003e042433a888d10e9007e00f81950a9a00742d5854310b916ae03480670e6d065600f87c90a0e01a403389f510ea05ac0e59180803f1f24188806900ce428419e801f10ea05ac0b481950326072c7908bb4803f0cf42c4806d00d23ccc188850700ce153400e85ab003e1cde0e5816a803f01b4035801f002604c443d8ea31d361d94438861b0c2a382a28fc12d0772145c353832286a3213c3e48f25001e01b40358069118e0d443af83bd129e214c49c8f4f12fa147c0df806b00ce1d4408481271c0a0fd43e887ab0e6e0c6249cc8530f92253c49c8f24929f01a4033894e918f01a403388c7129f05ac42948c790a606fc00788ef0f923c94034806702d2231c49cc1cb1bc9231e084884f00d6019c0938e05219e38b23e4c7c90dce24e400e863f118e253c4a9c06900ce45ba4a7c6e712721f2401e488d8a9a137c00e484f909e01ac033825b05c2223432c894e909f254c1ba884e92a7302400e8f2300da019c020904b12da12a44a7865512ca112c2a689529813137c7914c05839a444a416c27507491f7602c906e86e709c42d683a30d361a9418286f5105a0cc20e9c3b1024e0dcc829867500de074a33ac06700d205a20e9c1270fba1a9c28a86eb06e61d441d88cdd0cea074a585c64b0ca20b0474e41d385d6437c0e98cda94cb195460249ff9812196458545998b32301a33aca650cea11144ff4cdd86021f725b2c2f705ea2d923ccc44b204a1bac3cc4b4785ea1eac86c8f7f102d2cee59d8b470a862cfa31ec02d003e337431e81449bf30eec14c4df78dd21bc420a4df58e521a1a6f9cd190b1e347a6f3c4cd1ec61e526f0c087011a39322b5c56b099e)) (q (ReplayFast.packedGroup 6 0x254e5a08659195d22d658c8659187916a608481f082cf00cc26f88b502ce27d431b898482cf22d44fa86371942059c1b08aa882cf18dc01985850db21b5c4ec89530e4e000c5b98aa906d605040e581b90b52059c2e98bf1021216244d7826517fa09cc336864e93eb1b5c45a8c9d0a9e33ca4a9cc590c6e30ba45ac6390dae18cc3f1c65518dd00ce01983798e36000c334837883cb1534670403393ea079457089d913ea07946298a5f150618dc64a8d210d5e1b5c1b590390102048c7e183cb2336337c0b4844d0d3e13ec68b80331ad62fcc3f183e88f7f1dac4a98f9883cb27d40f28aed13ea079452f90390a8e343a119c2e107f1079611989f52232297c541863713ea000c28e84f50b0e1efc38681e51306046c22288b48467297c541863713ea000c1b58aa5154e40e4091854707961dac28d8c870d3e13e4797844d01021f8c119855e954f2a941b58a5f150618dc4fa89d9154e048c2a3876b182e321c2dc8f2f078202047d08cdf07d12a9e81c8a5e954b0dac52f8a830c6e27d44ec8c2f187a0204001865916320b8412e8205041e19d41e54aa38cb2331a0f8c1f100392a4632c8cb894bf2a0c31b89f51522325452f8ae0952327d45488a830c6e27d452f86dd01fd2a7e5708a918a9a2b1a541c9f515061b5c68e8ae90a8e40e46854a8393ea1b5c36e899a93eb27d431986d70caa2aea4faca5f13e929be32a8cba94bf0dac0408cdf1407000c4c849f58dae18cc31c8aab0dae18e43198c970c7218cc36b85471912153481c8c7c87a309c41de8dd887530ea41e890f693b31d1c4ec800306ca0bac39483f1076a10524ecc36513ab0ed486a49cf9ad6345a4e1c9c101423ad20fac1f50c9d26de1eb899093630f8c4c849958d5e13dc354499189b61384062498da22e33aa4c4c3e3018904be1ee80c4823b04bc08e4985990e150c63d452f8d4614bc31349839e2214524bec6eb0d0d25b616586868f5f2e6422b87ae92cb2b5c2a38ae68daf08ec36b874c83e33e1477e4033800608dc11981f10062111401984a8823b047401847e384b61f8c16583bd07e63bfc82d495f8a862b1a4a9c4451121253e86c89b121f124e61ef801c820f05f4083486b8bca21aa495c23b2099227623e8f4e8be30eb48cf45c78212145a2dfc37b1229168e32d918488b30aac85443958cb607e44894313800a0302164c6670e8d070e32b8b288373168c693409b8e4e3a92002c0050456026c2b58004813700140e1831309c60bac475809b0e8d03ae17588ea800b02c42e3892b01d60e542df82c9000a30b42a38c2b20722a42002c2f70d7602c449c81b9024640e41e5876b09ce001422c889d0be205d244eca9f0b1e165c64240058796001444e41b98b0e2ab43868109025a2a9c52f89af0b8606e249ccc950a8e1efe7dd8aa8859324ac2df80eb072a1c9c0098a910e4e161c55487bf1f7a24e427a872d0f5e04241648589135e297a49cca5f149a2a940ff89070a4a427a3dfc12d000a22743a845bf81d616fc5fd854717f240e454145bf8e4e004c541439581620e542df9039155d0e563938013155d03ae49580b10b8e24e44a780eb01fe2e2c17b839518f2151c5518c750f7e05d446d85dd026606fc4a985f716e9254e09089528f7f16242e1858f0f7e31dc0b785810f45254e1ba8166872b153432a8c6a81d7253c05883e70b8e24ac49c89530ba218b42c287270b820bdc1ca8b6d1546072c2e9858911b63c0c2ee89af213e034c10080ea872b161439382f70d76257c0e585430ba616240ba86ff11b618cc41b88390f821ee41ca91b692bf18b42c283811b3a163420c91430de6297c3d58f6e92a716143938c2f0c5a2dcc55481cb0ba616244d78be1213e3c0c084816f05123754592494f8b8a2ff249cc0b1126f328432a8c7292572efc32a8bb69247160c73b45f193de17c484f48ef800a04b42c388ee91d71cac0e888ea922b1cac6e0490b885214d22e3c5c7174e171c4e18be68b8f2ffc1df85c7178523ee15f805c80cf19a44c08701229e1a8434e80670741232e1d788ca816302c447d818912071c6c7de48fb91f62406592865918d923ee38d8fbd016123be44e8514880b1c6c20248e18cae2c82149c7010e220a4c02e45cd89ea1732466d061034d0dce1da83729197048c2c381cb03522d0c28d481f825a10ba22cd02916e1015664b85471911004e2c38b390796048c0e5851b0ba601542b68012816302c422c8c7a81633b5c058400f801e207a282c00f0a09231e0078dd2918b003c62748b5801e310a1a7c00f069d22760078ca6912b003c5f74891801e2eaa302c00f0c09194e0078652911b003c60a439d801e0e721f8c00f07e1038e00780e29107003c7b94411801e104207dc00f01f5173600785cc85bb003c16e487b801e232a43ac00f211921c6007892a90d7003c5d24461801e11822dac00f0b6921760078ebe90b7003c59945e1801e178242bc00f1ded100e007840290a7003c49b484f801e455a3f4c00f17191f26007917a87a7003c1e9455f801e157a3d8c00f1bad1d960078bf48ebf003c876475d801e402a3a4c00f1589111e00784468e6f003c89246e5801e373a33dc00f1ca50b9e00782e68453003c114409b801e026a25fc00f097d031600780c48063003c0184675801e3f72060d1b1193d02c605880c10cea) (ReplayFast.packedGroup 6 0x45fc3c9419d8f2a0672120c24f076101f61dc807c842b10ec4a986371715083610683cd078e2fa2106cb9b07822ea203ec6b11b9601f203fc65515d501f6358807d0ab60bfc40f8327102217ac03f864b1bda083410a83cf0db5085603e82ff0ab60c9c408842f0eaa17ac03f864b02962d44485420d885211fc72b8796829705fc2c08503096215e2050c0c307d501fe050807d0ab6199c336887b00fe0bb442340a1879e01f417f881f102221fa03ec14b00fa0904270801b005a00bc03785eb0c9630b425880a110120834170826b08ee08fc12a40a18142461c4be8214848301f42f582410c9620241db84290971090600d802d005e1c7c61684ad04ee02dc2724215a0c223348c781a480fb01f40a5c3270296090a03ec07d024200bc2168dc504820834170825482430254214832680fb01f409086e30d421a744048011040e0902090c12100fa2044353841b0d4a1ac43508b0a8243048410682e1054e199c3c58254824301f44778121040e1e5c8b6824082431ac419086a70d421a94585407d842a048404a83270846134486b84e50e5e01f40b64215842a191c1534215812a0c9c35883031bda08541e786670db509f622f83fe842b1ac43218095064e0c0c6f68011087a1b540378683012a0c9c00d905f042a108c28f864707ce1f7c304827d176a201a21ec42308790c0e04a83270846147c350830321461e5a4bbc6c10dfa29fc41c445f92ee0f345cf8bec81ff03fc22f897a92a718dc31c8cf288e711cc0c4490192a6239632a8657165506260c48900887b1b2c7634433896210ca21dc43d087633d2421c4df06451c7e2f582408c271a74120443f842a201a121c843048510ee21d843f19a110f621e843f19650ec603e8cda84fb3df47c8827d1cfd0dc632a8a7086471e942f28efb0cce3daa120d1610c9501be191871f048201bc1d883710d62184a40cc54d19ed184e39482eb10321bd2233d0fd1a350fb630989dd144614fc4fc432387620dc423388e5064610bc352872921aa0adc1f648c78a62231a621d0cd16a2192a09bc4af026d30f632c8cd497c721d4325461197c61b7a233c61108cd2b562f586a313b200e2556c729103120368b487550a6d11ce317880d08e5209e8a18a5c87e310541f8840e857b199c15e416782ce209a3d8cad5155904763d8811c95ab312456a4615987a183c30a8fac987b3d443068f58985b193432780950071059e49781669543196455044738c5e11ca60bcd0d1a32165c6964ad595ca151456a411d823a0c8a0dcc6d9028206e23b2c581082d118623087651b9130562a48ad28a37048c28d4c09858a1c4a092c117024a11825ebd03917ad30167c48bd086d3024c0478369053917f62fe82e71fc603123a8ccad0a8e32a21e2c5510a92341209ac3c5026a0ce2218c4310ea12a5637683af0025146e0e58585077606a404f83cb1cc2146a533ca950a9a2a62531ca630a9a299a508c12b023611822cdc71b0b35101e38d8406843f284410f4bff81623202243c4610c0110ae243842b0a2514be36a852e800b1b7400243b38766301231ec3b90c791efe72187be80db16040364195875a0652020c587008108e638d8238883f039420f4bfb81623282593c0891bc1248635f892089e303cc278496992d219321a0c02d0681029e36580a692230ee44884b1f963e2c9a42ec9ad10b92fde357858316471c9c2034b1f963e2c8c2a88b3e97eb153c5664bf38dba2a7c5f8c6570fbd02ee05d8ddc97df15447d54be787c219ea5f0c1230b0e179a5e7d11915c10a5e376829881b30a5c06c45bf87660b7c2df4bc3889637ea5dccaed14f20f1c54d44bf897e1c42222c4450abd178610286752236046c44a8445888a17824e7cf2f139d2e8e86c8f6d17452a96552854d221925e61dd809f1291100e2018978931b3da44c64bb58f4218cc54f4bab99ee15346904ba799f61534692425d81020dec175825d04b6079c1628df4974b31041df8c0c864f0c9c109820717490c0e3538303226d0c9e1dc8011064e04a43d84ba58772008c3d88322971b02dc05c81cd07da0b72339c6730c5520664be914b07e2105223dc47b0b6d1fa636a8818843f1fa430086a5043d0ede1db82a7041a0b843c582a104ae09541ba8ee0971710ec6674b759e3e44d25b8c4310abd173635785cc96db0eec7b0496d8cb625b2551caa316a92d763d487b520392ce60d890a89667153c5634379a35610c47cd855e80670de40194b2985fa004258cc3bb082d2b161dd8f4a9507014c02b81a89123213c0d4467787c619dc8dc413d827a041e08981068e5716143959020828b08540a248539f36085c01847518cea1d42019c03309be2a0a3a8c8910ea100ce019800315063e6c4298017158a112c33a811b0a2d2c46040836b04b92b1656286dd0f2e00cc541800315af214c35685df1b992b160198a830006214c040836b027a044c0b44aab986a196458849d58a9a150c65b49b7936e2752553c44708c217fa552ccf10a8e3392241c4831896150c6224a838066297e36e913493b31b645dc43a7874e31ca0b3d1b307e20aba019c3790066137c36b816713b22aa44fac63715d1059e0b389af0065276601981670dae26bc26f86330c722aaa4d7c5830d5e1c9c09181cb0026146c1d78407168606a24c2cb5d0cb2334a4afc95f15a5))) (q (q (ReplayFast.packedGroup 6 0x19b41fd83bd1fc208c2309c61305ca1ca413882e319b5184e5c6872905ca336a304c50105ca0ed42c281d111d6106434b89a9057e18c404e91a6857f0afc06245a38cae2c12116c22d0e8e196c33683fb077a3f8443943fb8e622642116c5010dba0bac439887f11d6168c1da8dcb0d2e23ac32684e3045a0fea227c2711f1910be78d842f089d169633391b28b3712ac2274579904220ac7ef87d70dfa25b41f94577a21203fa2b4c6af09ee17a43df4567a04e3d6a132c7270da619a447f82648abb02c4639455b85a23e0c1fc451f877a0b2c39e45198bca24aa132c67704ca1c42281c5570a7513c63db87ab0bee3db208ac23902290afe15f83b68973004425c44dd85d63b3a25cc6570caa2bd210fc36b0e89086e10d821e84db09b43cc44ad87821bca254c0111f3911ee03084f0887b400c448439b8022423a142c39b0509049e21e812688ef02e4329446191f2098c259445f8d5e248a22dc72911e5114657d843f8cb22dfa21ec091012a15da190c3210cae2cba21dc3bb0ec910de0e5905f0335004e38e88cb002510ce2d284af086d10be32d88a8885b177c328895911b1106e36987008823072420a440d8d46284428b423b84761fa2157c365055d101627a844913b21144224846087c30f842a3855119190f861f08c9a87ff161c00b812b11990fee0e88585076a270a1f5c36712290f862a48d0881c70f6436980e28773160464543ab8cd223621c8c3bd03c10dde138896886eb1534573437197ea2aba1afd0b70ed90d7658086591791020e0418b4886af19545964353813a3b6a193d06105850c961378968828b1c6c3378144860319a4181412184e2048420242c3931e035a109c58102fa244206cc05301b105163678ead20ca11ec31341158cd21c6c3688981042623ec38840b38d760bdc460406780ce332a041c6571521019e29f8cbc804733bc2208cca8023019c0088327212e00460118067064a004203ec0b3010500461dc80670046004403e835d028a0b0a008c3b900ce1ac438d826707220c0408a8010864f414403e432585fe202421f879a8587414440342a790be34b211fc2c30805084e1f28700840f0dc401841f79a2233e429f8d22822b04741ba812080cf04541af8066828708fc2068c0882431a74432411586ee008c50d880681770afc037c64d0c9e17ac259402380460d74033c1f70b3619a4170897c8047286c03380230cce157456586d700f9008e011806713f6019c01182a7022a04841928213040e0bf403786b10db2231c1ab83530bd6050c05d875e864b0eac36e82448243008c03389fb022a008c11b83ab0426081c17e86dd0d6204842ad8245118e264456a424593ce137c3cb41218d620454109802305fa081c09088c70bd6019c1218326824304541038213064a09141d580670dba279c73584a902421c7a1dbc87b0c990eae1b0802286e3141421943259bfa116c438871e863f21cc4c2431b806212c42084303985a024c01c856700610a9e01182fd0d62228c36988ff022a081c109863d054d04560338b2900471b740fb8669022a0c0c1d580230f96137c3ed89e68607019c181831f040e07dc358824d023a0c6c34e871f095a21943168324863f07dc38d86690d620dc418f86f506ea219471a869d0ad21c421bac93f1ce90dc60fb83011ab50c0e0fb80670f360c04008411580ce31540fb866900ce1b74358821306060eac2178023022a3fcc26e84e3185a1b9438b430383ee081c1818810864b3ff42db914e863704748bc861286071a8435283fa854f00e40188ded0c96194433e82768527390c181406780ce0a4c1af81f70cd201bc35880690b0616341d5831b023a1a7c34e85191fd2192a149c35f00ce1b74011829306be07dc3588669023a1a74432864b115a461c017917885270d7c0fb871b1e8e0c6c3b5406786be07dc1ba86dd0d62019c3168797049b1c6c33486d104720a4a094c6551605047638d86690525019e1ba81f7004619a43e5895f0cae4502011c2ff0756156c0fb86b100ce0f84011879b040e084c4c88129200e04741ed87b0825307dc1d580670ab60f844c882ff20f621fa011c1f70252008c1924129849a22b2011c1f70ab619a408c8129007230b43258275004612b4127c883115907de50d862d00fa01bc0fb83750e4a01f41bb837506e22b941b8807d06ea2b9c037807d06ea093c153825f06e22a641db86b515c229dc7ec82f70f861f1c41287b9107a3d6c8db833920b63b944908ae3044604cc2c4865b1b7a2b421dbc1f700fa0dd4544437180fa0ddc0fb8371049e0a9c12f806f06ea0edc5798a8d14fa1b041f58fd8876f316c32a8c3e86e3093c153825f00fa07dc1ba854d076e0dc44778acc86e31ad41f58a8b1fb20dc453c43eb8f8e1f0441e87d10e9e1bfa1dbc07d06ea01bc4778a6685db199c2f2906484ab195432b8b30849f01f41bb8375049e0954575424f80fa0ddc1ba824f04ab23bc5f8424f80fa0dd44778a9e83ef23bc35883ab1b9601bc176807d06ea0bfc127837703ee17ac43f879708ea310c29a41f783ee09521d8c657149d0c864b88cc0863b195432b8b0e860700e44ca41f785fe0eac2ad807d00de0c740948119004600e40fb42ed85fe0eac8774255864a0bfc1d5855b00de1d7c0bd87928463195455f41f783ee09d41188f8c849f) (ReplayFast.packedGroup 6 0xf8e1a28d2f090a0f8c23a83451a5e28f423989031a4633e44c88446890b0d1420d8d2e88eb30f45af434588ea0d12158c593056111d623a90d90f56121223ac39718be0f0423a81e10f8212163e88484894711cc691447583f211d4165825f04f637e45af4475872e317c1e083f3129e1f443e081e105062d7c66a865508e912161cb8c5f090a3ac40fc8cd50caa0cac6944485872e317c87c82cb0622097c13f8b5f07760a646478cd5072e317c1e08b970f521eac85d87d103c243e413f865516be11d622e8d2888e71c9c2c28b19228e34a2233c6af0831118e8d984cb046308c41e9426984d20a720c0c1810635111e2a58ca2885b161c1ac8b74884b1ca448d441f8d5a1caa1cbc50115dd0e5632a8d28870319645af434580222e5a193c6c30d7a2f92191c65514c10b7636e8033045a0e02142cdc5005e1892080c685020107362ab85b8818b0b740e680c484ef005c300425ba2ee1cf212cc6c1066e4564822424189ea1b2c853911b089220344e941e7934a1d620bcc1e7048205e42908c2a848305e46158c67190e44d40f78c67190e05e461582138d5a0ed43948267035f0cac7048017085905e60bc8c8d0cd2319c64388d90bbe05e4646871b035e37ac6338c870ea20caa0d7cc67190e2364673819d802e0caa0bccc67190e25fc37b81790cb644d42b187210d0e131444141798dee319c6439135033a244c0bc419d84262fe40ce81af03f2090478082cb07f20a245904241878e2eec37b8c67190e414489a4213833a06bc17a83c104263a5437e81f9106e20f43e087d720e643e412f82cb04f637e4590421398ce321c32d85df11b2097c7bd8eb084131f5c5b641f3878218cc6188eaf0cae3f840ba873d01a606c444c41ef86fa059a0f4c233072a032a0f3c01116dd0676333897f0bca3bec3d2819d1cb62b2c7f4877b00b6212c1428322833b06742f28c870dae0c4c19888e0833b17940ce8e5680fb005403e41cf961a196460541a58b222912074c3cd0c2603a20c3c37515e5019e0338cb2817f3a04343405b9c120cac05f820900b603de26281271d9903a657983cd151902fe07b80e9017e44d207bc32b0bbe0254270899110f60edc72a801681d31c6c8a7866910ba1a1a020c1a9034a03dc50f402b8bde1b740158003006618e42f287a500821d340f78945132a03a418983af072e061a074c4f70da901062f7802b0cce1b74019822d1df61e942c3869f0c0e04b4095811b02460e0402083031f4e07a40f7862b09460962020c6670c0e04ac77d87a50a760104315402b8dae00aa020c1ef0e9100ae11685e50a62199c77d87a50dba2b2c0e78749005607a40f981ef04ea01042e6918b0e9a18ac1f384df0d3e03a429d83cb0a8e1b3c1c08ed914e5073e2c3812b13061dac34f894481733f7c62e405788ce273c6874017802e09cc02680931321005e3a886eb01721c0402b80170dda0c9c3908f970e4e201c06cc9010a9a058a05cc04d012602e4139899081733d34026809303d23824223805b06b21d4480686eb0dda1ca47f481270426035c20f91a680db19542ae404d809a16143938751075e105c380801b00ae014c541806d039e024c2c6917910f60d12026c1e9009a09dc05b80c309c9013606c83af009a44d45ba85df0a12161c3bd404d802207a43808a1508ea271c00d804d0171058e12a8aa28173058c05c846308e5058e03691791df6121423940d98dc61aac39087511c12467406c82411fd5036600887210dc61d44355827311e610942ef8f930ef63bec0f38e0912960984335901b233a024c06c8f0918c5036639080d91eee278a06cc6e106fe213c12d80d902c51b8e39086e30ea307a413b8e8121a51b8e828870100a6015c026801b04e601b48bc8efb03ce21e41bf825b0dc61a0c45c470183d2004411040e78cd21c6c47f8509115a039c262873710ca1a7425fc4bf0e011d3e2d686a511f11d160918a950396066a398c0b707c910be41188210fde3f7c21743998732040a233c9cf08cd1cbe6f684b28e3f0d9438f448b8dd63a82206c0331fc10d66225840d0bfd0496245812506b11c7e4db913501c70ed407147178d721adc68246db97f6163c6484437952a10da2f4c83d21b510561dd906a881f13d42f488c487af0ed420a840f039a0f5c36d4711860a0b8423685ad04e202741db86f38bd605ec01c8895013e0a7a36dc0c510f613140fa46d58daa1112102c3070409145e2c3812b0fba145a36ac12b14ad1b3e0a38642840f00f4095811b0072081a350c6d313621c0233ec30505a1190e2bf86428ceb0c141ef82d0840b081464146538da6221c08e464389ee24f231ec9d50ea111d602b822081f7050436c91090226047c01880fb08ea14e2318c30713150af677d879505790f16137812680ab0f1402a43259f86466c1e5844d0d460c9433a43ff813e0ffa21bcfc30246113421b40d7802e05f408980d68c5b1eac3e083fa8c1305ec1d2445f8a9a2d32116c0110459049e2c0883f024d0dd61ba8acc845b08b4001862d0c62117c304462d845a18cc31887291f7a46cc333862d0f4118c6649822c8c5b0b7c20842cf8dba0b3a309ca87151110461da837b08210fee8708a3b1219061e2c3817f030e04ac3ee803c845b1484115822c846309c4171422d8bde0ed411683690a02182430991b30cb6)) (q (ReplayFast.packedGroup 6 0xcce19986b90dbe20847ef8307047208b432b802b166a33244d9832507610cce18386570bde1b74001840b064a00ac23943078caa18f411cc655045a195c11c8c3b161e09bc2a68c3484430eec1ca8c390b1e088435290fe8473195c11c90390122293a11cc23901ce195c17683070a9a32d2183c22d145615346588bc50c663d6c1e3882302ea1f042c4858f195616041ca87a311ba300211cc0e7199a0bb45e383c70cae268c4d38cc90c663d6c0ba8fe11056130c32f87d707e62ce460e41558cd2055411c898100de04841e242418eba0e920c5c4f709b104b6199803c81c71abc43f408f82ce0bac1ec808f01c5025e1f183aa8123025c27a846f077609bc2c380910a2e04b408d80a716ea3ef41dd836900723e7c21185b8814f429c81c85870e1a014427a86cb13a6108408d8813203e0eec048851704de1abc05387230ae20c1c1a784a31e6a0902048c2e1012e046c0c5812b07760e7414e83db012200c413884b120c10f6e04b83bb0256046c048878f007216e2187c011061d029e1dd826f082e029a05bc0b713210e7688382a084df429c225801107760da4357858707b609bc6e1866d005e01e48a6839c8613195468c402f805e17b418443858126122a184c26f09150c1e018875d0ead02563948fbc80a313d4008824f060e0c2404b8051070a02543e4803108523d3c7714385849e025c1dd86af070a144437a86a50b7319fc3254385a07200441278309012e014427a8ee280a3025c0288384891719346148650870b0eec4a4424f812e1b6408d82e1077613d43578957025601aa066c155135a093a047c003011e024c0488385019a222a0ccc199091516ae1e983a08b4f13f46f389e90a69118e3b48e6a889f00842a88fa900410f8e8708508817727cc05d83e2880b436428443d187a22a2a1ffc68d07af00cc36f43d1950a0cac32c82111491068617781a084db37a443342698b4e00842ef8deb15422932120c26d214e09a41204333875e161c0bf833320e10f2635d9062876f26b456b436787760ffa198c309227d0bfe29883b682a3126c0a841b383663b0a172c36b0c610b661b3866284d3112c2024215891a085212dc3bb0bf907a62468826826b1b1409a4181821227b20bcc03321cd014e357919c804306240298c2f00422ff44c380fd85ca11b407e86a511f20cc433680db10e903f623182d080a7096c0108bfd130e02c41f781e9193e0f0c13883d1192a151c0bc82ff089e16b405b80c30cda0b6413483b71b860fe402986a30d3a17ac1e4818101fa465a17fc02117fa096c5fd8bbf0d4a0bfc1988b730cb61a4c48943d181620fbc20c837d84e21a6c5d9844e83d3096c5df802117fa2fec00881e916e5096e828802117fa0c1464f83d10c290086312825b0b56096c3558987004230bc1da82eb06fa2ab4232402184b600841eb8aa880432fec1948383106e20f43d587c10fae2e8c7ec90f903f2008431543d797f636dc2c4882f192a2ebc7bb817884b72fec64f86b507060c4c01986df10461f0475981f9130e096c61783d70e521ccc12f81e1077a16e212dcbfb193e1ad41c1831300661b7c41587d710461f0475981f907823abc87c825b0c57097c1658df9164918960088b728c2b00cc5fd83ad1fc20d5432d8615192a372c34b83308c2b16242a386db096e05e22dcc3650e0d02fe05f832a889f0eb422743ab8b722df432a845d17210d6617886a8833b06741d5404d86b201341d5461386b244d2303c4912269173633c8fd48b732df432c8af887af1ca41eb43db89ea1b52134c3ad05b209a21ebc36505d60f5a1d9c8b1076604240b78680861f0c3c1ed45098b320cac10885088b4b0d940b345099612196460341a19eba0caa034c1a100d10ec65598a9314e23f0455f89030761138e47f86a0894720d47cf432394c20c8c534832b0cb2128a262c3a90459128e1088a46851f460c300415b8d7a3c0205ac0b50e4e1a1c4d684e310f502d626f828f0bbe0cac2ff805b02b61f6c05a868311b10a3e2ef832b0ca20a3c0ce40bf817e2362203d1890cc90d4e30a88f4851705fc2c0840705161a6c2d9893106a62f9a217c5af096d010677080408723177c47c820b043a0ba42588030844313ac217401b805e006c1104389898a33ac251845d167d0abe67782af188a0e2460783910cb611643348cf088b30f04206439199de0abc6228389181e11646788011170e142446c825f065607e486c87a9237242ec1c8445980660e246078c3107820d540d8840d21ce20ac3eb83f3138a128c26189c908b10e262518b3f0cea19f467883bd081a196c6738508855f0abc1d48c0e855f128c59f82af0b4a33b2157ccef0d6e00cc36f88230b721f043d584a3167e0bd486c81f90e66097c1c483bd055d16e60088b86872b16041ca450999d6131632a8cac894719646564485878e3c02193c6b7064d054601d879c826302043cb404b81ea012c0a8813088eb0bcc5ae903088e72ae455e8633157504c6008813087cb155c76643e38e321b1c1f28712878b1cc437243979aba1bd21cac17f06650e060088b8886ab00cc0ba434587760a8414c809f0789045608a8c23228e34a466a8603070107de1828354822b11d425183950b0e17041cb83451a5e0f8c1c1811503ed0e561a28d2f08ea33541dd8f1f0729111e165825f1bf1) (ReplayFast.packedGroup 6 0x243a005c00b005a22dc00589b90caa117451a402d801619644dc400b801603ac01683cf06fe02ea082c6591379040e32b8a388177210432c8858814f043c3078400805b1aac04680870116063c20a83a5017600b47338b27014e376c7b890610732041438540a7814e063c0168087011a022c73383a5020639ec8b186e4820702340168087031e040c7468415074a2c9c0c18e3f01763a2400380af015602b418786f90a3a25cc4a383bf06be04ea081cf77031e021c046802d074a2c9c6108e7b082a060c71f80bb1d12149414540a7882a0e940c7802d01760cf4043808d0116399c0618b2720c2041408181831c7e3a2435583e91cf6029c26a86451d061aa429686cb0515029e04680871d123a342b186f9147219544de402d81760e9420a818f0d56021c01680c32046134426683e9053a029c0c181030982192435482d90d9a1b241b787830f160ec40e9402d81760e9420a818f0d5600b4520829d067e1b1c6ed83990e5d0cfe043808b1842398c04580871482060c71d8e690a760b6467f852d05150a760c780bb074a0eec7b8833f21f60a7219fc087031e022c73680bb1ee239a452083a5082a398c16c830e805b02ec1d28415031e021c3238f71005a1b2c36686c907ce1e0c3c8878b014e074c0c1833e814f02ec7b883a5082a063c044808d010e393c7288e4b061e1be40538973128e283c4f083bf045e24743fa87c71c9220cc1b188e6805b191c016433f87620dba016c3a5082a1aac81a853b09661cbc0169061067d0ec61458087061e3a1c2968e4086df021c73e8e791c7a14b44f589fd0b1e279219fc0bb1ee20e9420a818f0112021c7278e511cde0c3c7258bc11c910c3e37c828b144e162c50740bb882a40141d2818f0d560224043808b0176133c4f485b70b7600b46f6830f20c239147248647067e27ca05dd0050d560234043808b1cce2c9c081856d0d520ecc2db85bb1206004438c83b10bbe191405d836f10d90ece043808d09ae134c2f28e8d1d061e0c3068e8a874b063c1d2808504e2098c3798a40874b0214173846c8517256c4fe83c11265063e1dd86ab031e1c64133828b031e1c6400883a51f7a0ec61d983b10caa26821d8c089011a0ec411743b38caa265a1d8c3b10caa23221d8c7f50f8e20cc32a8926874b0a2c0c7871900220224046845d1276281446f88330f8a3ef43f9822f13a10a2e0c7823187760a2c090418f831e0eec044808d0e423ef483583a50762180c11889a712a22684234858f0fe620ec6db88f7060a16b2118c655142e259c2d6830504610ec64de86550c0628e21d2c3bb20d61c847de8089011a0e944a38a0f137a278411787f50caa1f1c51c88330436239a1d2c3bb20d61c847de83a50762268432a845d14090ec63908089011a11a42c787f50fe61f1c41d83b1123e20cc5d688c3145a23b21d8c089011a11a43f9883b0fea1f1c2c7808b0ea636dc82888e8874b0224046808b12c2280428483891d561d4a1cec0111185063e390818e87271f1c2f442d9830614ec36584c10a790afe32a89508463022448789d122aa28120c7c18f0d563f92075cde901d5074e72f8e8f0c363a120e8cbd9117903ae50688410cae02d4436400b9026074c00591490d2e004447180eb077a16140e88085135208c44a183b3057d074e45b800b083e0f62075c0eb0017204c43b83e31286002c1ea83928017204c1d2808d01120ec41ce88131412074c4ed822f0fe620ec52183db10ee0f8c4a1840b13ee0b6448b86c10df638941de87f109d643940e484171282002c00488b70cae116c2ed880a88b702bc0568660882f0ec41ce88130112023450481d313b608bc521887707c6250c20589f705b2245c3f884eb21ca1fcc41d83db0d821bec32d8e25077a175c51a85f10425102e1ce881303a614fc4ed43e3811a02241d888131412074c4ed822f0fea1f1c41983a487b7023404483b1073a204c50481d313b608bc3fa87c70b12162c2c789f714863f5c00889431066238a0e9c81307b60ec41ce881310ee074c4718a090112023423487f50f8e20cc22d894287b7212452143d98cae28d21d8c81307610f16046808708d6397206dc17f0b020ed40428089011a021c3948eb715621a6c6b88d49099e036c2d543b1877228d432a89b8874b0044471439d902628821b3c65519ad02ce32a8657016606cc58e8551166102ce18385870d5e06cc11685ef0dba0eec7f28b9d069e11bc519801906ce02cc189436786ce2a04438829e86cf09c47c7819481670c1c11683bb173a0d3c23784350aa202ca1a7c6a309f613dc27c802f08c20d9c01840b3845a0c1c31c85ef01223fb436f8823100232dc61d834f0bae02cc2fd86930b310d3e183802b19910c1e0d98307071219542a78c6a860f1534183433396ce2bd41ca8b7a860f06cc32a855118c906ce11682390366120c18381b3045a195c2a38b1712c60c9454c4307845a08e40d981dd8caa30da0d9c65503ba08b418381b3075e2e7432b8b31064a2ada0eec655045a0c1c0d983af173a08e432b8547069d06ce32a83070472195c199839d016624a45818325150902ce7ad88210f6a3f7c41186330bae1adc32b80b315fe2f1c7de87590e362f32059c7c1077e3f645ec91b70ec602cc0ee84ef21e206ca199c3070472195c199839d933e0d3e59683251565)))) (q (q (q (ReplayFast.packedGroup 6 0x93c4fe40db805a07e4026808d053e0fe4087808f07de0e5404f81270242023c1f78395005e0b2c1d6827101b6196c15d8f8d0d4a23e43a488fd090a2782046c7c1011e022404680eb03a222fa075c08d005a07e4087804d0f821eac0428833125a23a48188109069e446a046c02d03f2043c026803d0f82002c0bc83d70d7202344198947120624b2046c8cf00a22352016c03d001603ac02680f9011a23dc301802c811b1eac04680f9027a3db402687ef03a504f64678f6d11f9049e3f7800b0d161aec19f40f9809a00f43d5800b0cea05e41eb8fdb11cd03ae0c087c10f56023c044829c811b03ac09e808d01121fbc1178507009a1eac0c781830cea3db448240eb827a043c02680eb0d5a177c10e820b077610ec2c081270e0a1c0c46c856306060a542b780f9034d03ae12e813d00d200f43d5800b01d606060c083d684bb04f4034810f009a1eac0428675072203aa09ec04d011e0fbc09e83950f82097419e82be84bb043c108804c827b023404487ef045e141c01e87ab0016060c5078f6d02f22412087c08d01121fbc117804d0f82023c1f7813d0caa232412e89a0809b013400882d10592196408742d183f20b62164c03d0f56002c4408f6d062a0ffc442429d853a2f64419835e853b22fc7b688e883031f043d5808901161a341c78315117d013600886af007a1f04005804d053a46740c082be853b00f4005829d142e151c4f8903910d90a7600581819eb600ac3c1404d80161b740428607009a0caa075c00b01660b4201ec011053a060401e80eb1102002c36e80850cae0c0446f429d830200f4075800b00222fdc1d580910a8e23520e9c08f07de02240468091072a23548a988d68303060401ec03d0f8220cc18889270cb2222432a845d057d00f607587ef0f560224046829d05d6074c0fc8319062a0424348803d059219642b289a086030ebc21642c98112023416441d385d60a7407587ef0f560cac2c38fcf061e0c040e9430f875e021401e817f029604ac08d875d105a00c2175c29d01d60bac16cc32b05b20c0632b8655112d0bae21a81f905d60b6400586dd01ce181a175c00b0f560c543478f6d1002195c2fd803311090b66457865913550b262b288a6853b023c1f78395011e03ac41587d70f560a740fc855b0d4e0bc4352831706ee171a14ec7ab01d6002c3018091075a1fbc18a869103a619544ce85470fb6269a0e9c089011a159450240eb81d6265c07581d3021d0606008818084bb20cc1ca892683a7023404487ef045e1f0404783ef13420e544938833002223220c0c7c1011e022404588bf0ea62f641c688e7117a0ef420d410f821e0cac4cb87c1011a02243f7822f03f200443d582171192268441981d303020c62087c9ab0cae225a075c82b0fae1954075810f04ba0cac32c88ae84bb023404487ef045e1f043d5808f03f21964453801111023db44198319110a16a4444410f811a02243f780eb045e1f0409e81f9021d04f604783ef065628141ca8011057d043e3e087ab021e004409e8f6d1066243c30188e8827b1fbc3e0808f010a022c46f88bd03063f641c888be821f043c00887ef0f82023c04280890116237c0c186ad0bbe087410586030a0a22fc3a988e7071e1b4c1ac410f81d6023404487ef045e1f043d5808f07de0c44419831505e2043c5028395057d043e00586dd010a0874105860307a2063c09e8aa7060244d2075c7c113a2196444f8011119e20cc301892c81b7023c1f782710be20e54075408f811e043c06d800b0112022c12e822d098a05e44e58947057202ea12ec2d901b6043c005830f053a28e487382c90f0618dc12e8020853b1484087408f85b2002c08782eb045a023c2908a38811f043c16c808f00220a7441b82eb001608b450280db21ce0b243c1863700421d1c26f865b1e36285a175c2eb061f002c06d817900660b640878a390eee0c3a175c1f9021e002c06d84dd05d50b66047810f00161d1c22e832b05b200cc70482c91fd23fbc5a187830ce20f1216cc10f00161b74042871f05b10d8e00888de86bf004445e433f811202342b28904861f1b7c35b878285d73d6c3c1408f8016036c0478179061e043c39482eb082221f2047c10f0772023a16cc0db0016043c17582c9115a1842047c00b021e08b404780db0042243c35d82d90c6e0b243c1430f9396043a047c0db021e002c1878179011e0ee419f408f8cae0ea41b2808f02ce22ea19fc08506e628e2187c10f001608b41dc82c904bb097443642d98dbe002a06dc10f10460a2c16c80110f82036c18787c1067b19544648833124d0c3e262800a81b7036c15f42d99046004414e42d1921e3db446f429d8fde0a74115818e857f234c46f418f8fde1f04044808d03060afc419818e857f1fbc3e0892d1066060a14ec00b098a1ca4044808d140a08bc42289d08517117410941d391121964493418f845e24d20c1c089011a233c11788d6821f043c05a82bf12cd043e00581830ee6259c0598657111e00443b989670016021438886d7021d060e4b0800b0112022c0c189670166195c447801111860ae448f830511460e54168897312ba0ef42c7835483070e7400589610dba0214044808b0572247c1d7842d0a9a2552087c7830ace043a09dc74121f1043e4618833123d03ae050806e81770044473402d8caa) (ReplayFast.packedGroup 6 0x1ee43fe87d70c3a40c4077873507ea107429581ad000d02760e180048073027404f867d060a04bc2d6826302f600e2036cc31037e08ea002c179004202c4060806d045a0c4c002837d0311049e35a805110423f7c41187ab0066436478a8eaf08b2049c0fd82b080db03040bc806d00a220847ef8021031219542ae8c6b04d209042e284c50cfa0f0c1ca83bd18de3174634424181821ad44ba801116d61b5c2808c6f024e309a036c05110460044010858504d2072c0c483bb05c20fac11e806d004217143e087ab186608ec2e8423d87760da4388423b87820fea060c179018108be09280b0800b0084002919d0165087659d865900cd085e185882c8343074c33488ff034102be2a780ae8417004422841d383a6082c368821d0a86085c117865706ad08be2a1808283a7074c05a81d309be08bc1058541016108be36386d11b1d087605a81d28417074c05a820a842f074c38e869503e5082e0e9871d0d2a24040f9c5851fc9079616581f90689074e36386d118fe1c6c1f6869d056e264200dc01b08c5074632a80678c7a019a01fc03f18b9070e39089ad0ee2085c7cd8b7103863ddc78480b513c5070e39090250d3a0adc4d6899083730f9c02d900c834f196c42841a18e3612fc3434199880a0eaa0c1c903033906065378d0b030208440c1418f8bbe0ba41388047111a1dea0c1ca6f0656342a082cee51b6e130c1e382f30fae1ecc39f83f307ea3db480e80d3036204120c0cb4b0cb232ea0bcc125226904e67e385c31e31049622e819c819b2aac22e8c470caa30d2057c5510711015640c813c80a3015401983d70d6e1ae487380510dae344a028c05500a20f5c01990e7015e1adc05a83671a5502be02a80510066439c26f8efb087202bc1b88141019a169c0dc8efb0a762ef2066c4ff08522ef2057c6af09ea160c3968b9910d6103c1a0405584ca01461eb86b70d72014405788ff00aa2b2c0f2871680ab014405788a30e360f5c35b86b309c601547de82bc815f00cc02883d70d6e1ae435990e707c22a944b28d130ad22512028c03321ce033409c8051015e15445ac8659199902be06680af02720f5c35b803321ce049401980cd027202bc02890e704760e9a092caf1194a28fc09240af8272014401983d70d6e439c09e855102f202bc5b086571a5505e60e18020827b246469040af945e11f40578991017a390c2dd413980660f5c35b90e70dba33f41ba8ba7028211f40b88e9709fa433429740cd87ae1adc33b80cd027205e41c4854f016204f450e899082f3033433b803307ae1adc873854d0aa22ffc09e89d7132104f633787bd1ad211f4858852f0696282a09cc0cd00a240e443c4007800e1c22093c00703e504860038eea821f001c23d4075800e01d2082c0071de1040e00387a681f3001c3ad40f7800e440a075c0070fb1036e00390e2817f001c40e40bb800e4252057c23d0ce502b61488198815713f423c85af0a65029e1c981e08147039c044408f8caa30e2046c0112221022e59e865719d102260448b530cb23312044c08908ba346a044c6551989021e01b8d54810b1ba437884131f5d01fe123874c809b1b046e8403d9a5a01a468f402d957a01fc2ef8abd0cb237ac52e400b875e05fc0a585df051e09dc120400998ba0452003c00b005a208c00383d70d6e1e0c00485cd007a002c0168823000e05e40824009807a002c0168823000e05e4081803d001600b4411800707ae1ae4004865713e100f6005802d1046001c1eb86b70f061ae40bc803d1176228489488ab0a9a154444f8841113a224a01ec00b005a208c00383d70d6e1e0c1a8803c8013002c0168823000e0f5c35b87832252002428c80b0807b002c0168823000e0f5c35b87830d7205e44fe805113c2153c28c89928013002c003802d104615442a783d70d6e1e0c35c86dd17de0abc81c89ea800f001c0268007001602d448485510a9a23c424888fc800f00b441b88230fa21edc005808f000e02bc05586bb0dbe00f41e38ee51b6e196c004860f010a0cd470485630a4a04e43b787f91452170c2d085571fd1002601687b70012001c05780ab015a1984405908b218a44ec19a852502710216005802d10461aec36f87b71eb6183c5c98362807b002c0168823010a1e0c7ad803d01ce28e201ec03d0c06022404380e71175022607380ba810f0cac0fc808701160bcc1468659059622b44de40858bca00f404283c30f4a2b2c45d865704ee28e201ec00b011e00f4044802d1046251c3e8808d07e60ef438d86690f7a02fc3c18f5b1275023616588ac8113023c04580891da60b2c04688ad01750236045808f01123f643e182ef00163b4c01688230d761edc8db80a3001202b40468f5b1ede110a046c08b011e02247ec87c303423b4c16588ad1471022600888bd0116022415c81f906560136487865511ed00f601e804d0112022c047800b0d6a2f7432d802d106e3c543e890f922ca0b2c2e18e7112110136044808b011e002c35a8bdd005a208c3db8009015e02b48db8ed3014e439a01ec02d106e023c4748db70b123b9432d800b009a02cc01e893a809b00b441b808f11d236dc2c48ee50cb6208c00590e7007a24ec31c84df124900f62ef856311b238241478ea901ed00b6008804d007a002c01681f9021e023406d867502f20f5c18289e10d72)) (q (ReplayFast.packedGroup 6 0xec00d808100361a5435586af0d621a643cb851d010e287c07a84a50a710116040801a8077369c002803b0926368201dc00502f6009e00d86ad0d5e2f4a011c6ad0d561abc26f80051b4e114c6cf86670429006e011803b003601fc37786e909be138426480450d0d008e01d807f0dde1ba434c868709c2008c794887a804701fc01d84df0dd21a1c00d90cd007601fc2708023004e1ab43588403070e095a013c03b09be006c34b805900be009c56f8acb0f162192013c05f00b200ec26f84e100361a5c34a86e90b6205140a18027047e264202fc03b09be138400d84c900fe1bbc37485b5058a1a1a011c03b09be1abc01140598076137c270801b09921bbc11b80b10b69011638782c70b6900ee02c803b008901660028045093e0162022c00501de07bc69f403b800a1ab435784530c5d006e00d800502a61ab43578453026900d603f8d1480471ab4011401b80361a6435686af0d2a14cc26f80238d56038a00dc07f0dd21a1c011801b058e00d450181d4806b0ef434a86990a6e01fc37486870cb6137c35686ab0d5e00d46df8d6d0312019c292844119c606847f08aa4806b1a6434a85370d5e137c35686ab0089006e34a8699004614dc25084df006a1ab435586af013e006c6b28da90a4a0624122806708820dac1838ce280371a5434c80230a6e01fc3748687094200d40a9801b1ace365c0688245032e0dac1428d868037054c2508023013e06f437486950e2a1a6429b84df091a017c03f86ad0d561abc01d801b1ada366c292818900ce0344154844100e633941c487430b2603aa00dc4a10046027c34a86990a6e137c03f86ad0d561abc00d8d610a4a0624033844119c600cc059401b82a600ec2508023013e06f437486950e2a1a6429b807f0d0e137c24686ef0d5a1abc35880d1055235cc03a82790976199c00d87911b0615cc2fc8056813f1a5434c85370d5e137c35686ab1b6636fc022c5f50311008e03f86e90d0e128426f84e1006a054c02280231b3236cc6df8dad01a20aa40db874b0e760b5c40a83ef1afe055c0eb4045868612d40b9402382a600d427084df00fe1ba434380450942136c34a8715004636a46ca8d791b5e03440db815700061d2c0eb80c50e760fbc15182d68047054c01a84e109be01fc3748687008a027c03f86e90d0e137c270803502a61bbc34d86f10d561abc35880231b02366c0ab8857030e075c89184091b2203a41f781df10363622011c153007601fc37486870942137c270848d006a1a6c35586af0006008c6ba815710ae077c0c3824103ae10246c58d8501d206440649082804700ec0de813301a20aa40db80750e9612ec3ff86670046055c1238d7d006e14743c840238d5a1aac3578187176a164c0118640813f128403f869b0d561abc0ea8d971af6000c0ab885703be075c0c384091b1a361c1f780e910350116250848d00fe033c02281d51b2e000c0b991151b5237bc3a5403582a601fc37480351b2603946bb809f09c2137c0a784a11b3e1a1c6d3815100061d2c0b9873b102a36720a7c6af0d5a1a5435586990a66038e0e88188813f001407281530dde1ab437486ab0d5e174c24d849501c6367c6d0809f02d903960a9803502d203940028495093e01646d040e581ca1bbc34b86f10dd2137c26d81d7029e400c15b87e682d301fc6fb81c900fe1bc437486ef0d5e1ac4891822f0d0d057635586af18fe03c628e8036806b1a5434c85371b4a358c0a986ab0d5e05741228c7f02d605a424681911a9a00d43a1908901e206146b7415d8d5a1abc26f8453000a126c6cf41538dde1a5437486ab0d5e1a646a281531a6a14dc2928245006e34cc0ae8c7f0476174a0aec0371a66091435686ab0d5e137c0c48d3d02ba34dc2e18d0706d602ca0a9c15300fe34ec37886ab0d5e1ac4122851d006e34cc07a90871c0634c41508d39050e1f7c0f484df0009091635586af0489054e69e8d450dde1ba435586af02ae054c69b85d31a66170c01b83890a3a148c2858c7f1a82128469f4247848e05740a98d5e848f35440ab8d4e8477057469e4059898e1bbc37886e9000a04d41a4823b0a3a016401b8396819301fc06880c91a95090603f86ad0d561abc3588d971aa6142c56382dd005908ee35686af09421e1a117c07f0de21ba41f841ef8932351a09ac49f026901fe117807f047505ee24c8d9e80ff05ec002807f03de12646d8423b845e36e403fc17b00fe1e5477d8488845f05ec0028495045e351c1298da6845f05ec249800483df03bc0bdc5cf02f506264c68dde818302cc4c6407f81821a5403f80c10d5a1a543578da705da1d3400282491a7a12742298d9e81bf1ab43578bf281831a5c29880c101be1a5c16d887b17c503062e780c102f70b6c4c840c18d0600140608d4701de04d624d8db481df1ab435784528183001435686af0932114c00286971a7e125c6d887890c9502c635781a0813f01643c3409d8b1e0302010c3c70f6e1f4441b901d026a0fcc6db8ee5056a034c2ce8120800b00843cf80048043027401087e3013e08bc04e8936813f00140e180210162027c0f785d0813f03bc00281c3004202c406590510cb619544ba809f176d03be00281c30042004461940c189d627ba058c0050386062204fc3c705e61af42eb8e93122620dc41c883d040207ec2fb87ab102e) (ReplayFast.packedGroup 6 0x1fbc3dc8011172a1cd48188dc70212411c77e800c820b2bac68f80f71a1a436c41e87d7106e1f043d58361172a0fcc1fa81bf020a307c5d881e121b203bc13d800d16b60eec08541059a3e03dc68690db107a1f5c1fa81bf075e0414006810b9a1a42bc0b78ddf0b0e40ea082c6f702fe190c6ef40f7900e0fbc37b80f7054d04063e887cf0fde3f7c61240fd8b8216242c88df3096e343207cc17f0b0209c41ca857b05c611dc1e940f7877a0f1c33e8bde81eb0eec06240f182762ec2077cc1f0f5643842c0810902de179c40340eb80222e52074c65515a5039607281dd1899039622e8b130cb230da071c6dd0306184a06fc4df0365003e007912e81bb003c7f240d5801e194a035c00f00d50346007811c8193003c12640c5801e099a060c00f164502fe007858c80f3003c03c40b1801e3a72056c00f233902960078dca8147003c0f540a1801e1bd204fc12f03ed012e22489ad0b0e216c08d82c302fa012a047c08508ba02140ce8a5e810b021403e8005011e026600784190165023e2a78900810b01f4059807f001e01f4059841910dd01fe3a28fc30a362d0a03ec07d010a01fc0028549189a40e454d4089801e1062042c08500fe02240428f36811b19a4052408b801e3e541cd4085801e0014042807f01321c740f980131829021603f8005010a152457690391a1d02160428f3700fe0214044d039089d021600780890022021403f8005135e467452c83230b8221a4045884313ea439a045c3c7104220ac7ef87b50fae04147728db7079244ac1fa865d0cbe06ec16681208113001403f854917ae29e2042c07f0122001460a851b089d01fe03e800500fe0044042854f01990216042854f1711021604283af001e372c0574085801e02140d0884d0a9e02bc5e88cf7168230442c281cb011212b42c640898b0a1eac3e0862d17463f64376827b144a174a043c4c3024102160078419015d01fe599800480fb0014280822b045a2cca02fc00f084901160079148801b00347848045152e204c006404580be0114006801103862e3a03dc2711bb23e34050806f858e01ba02fc08d008b0114784800c80b30bcc1e387ac808b011452a86591569011600680450b0e29aa022c00d1bd2028c02c804514e901661e38ad9158601643e8883707ea170c6db4059878e1eac3e08f6d206201640fc810b00be0fcc165828914aa0eec14c8f6104e20f4202fc1c10fa61f3c3dc8fdf0e6a0acc6db4059a062042c7b6804303f221841e386c105e61774407853f07ea165403d87d30f721cd400384ed21ca17cc2ec8adb1e6a2b72022d051001b028c0068279035e0c82006c00f001a011402c841900fa345c2a38d010122017a03ec45d00b300340d78b4e809307e4223400d801e003402285ef01661064190400d808a014441587d710423f7c414880510461f0401983290d6a012402c808500fe2c544528b07186243e422c8f1503620aac06984c300fa03dc4ef907f001a078c0bb919280ff01140288059010a06bc32b807e810b003c0428059008a46740d7808b010e195c2a68d16810f003c022919d08bd021602c86f70c0e0c8203fc8230f560124628801118362e3c038d0d905ea00ea02cc01100b21174038823d14c901c61dd83690e22306a02cc45d00e2004402c407d878241cc1c6868f05f60be40bb8779210a1fdc05f80f90cc2019430f4071877601240228071011e3142038c05110461f043d580330d6a0f0403686eb0af1016622e9111171d012e2ef827709150126022828b0096012402c8d17012a017e2a68ce880b3003c395404b8cae012c2808a5480970234022822d0066012c290808900b207e47598a6480b3003c16f8045045a0d941da8e13053202b4232404b85160ed4022804b036a281c03880b2809703f4024c28b06410116661830908ba25aa020c3c70f521eac7ef87d11b6e2fac1fa403b90561f5c41187c122ca43e43be9072806f034c05d403585e60f1c35d880f0b860962013c0d3004706c405d401b84920d4a007c0350d5600dc01680450046006c37786f10dd20014020815f001e0e5c24984991ab2009c6ab400f8046006c025807f0de20124150829901aa00ec37786e902ba003c2e9404b84a2006a024c01b0092006c011804102be00ec37786f103510106020803b8046006c06e816100fa21ea01bc04b0046006c01d81610dde1bc4374805900be137c1978005006e0e5a02fc04b0046006c01d825102c201fc34a86f10d561abc34c879701be14cc150829909aa0b04114405980361ab434a86af0d621a6416e8b3312be41b4002404b8046006c01d825102c2037403f86f1001e0a642e580de80771bbc378803b0096042402f81a300b203c40a3405f808a012c00280378a9200da025c02300361bbc37886e900960014020815f0a9e0e5c35686af0c7218dc3338cf28083006c37786f10d5e1ac4020404b8046006c025815902be378a025c03b00360404011807f0dde1bc437486af00b20214019804b072d0166011801b00fe1a5434d81010496021201dc0230076017c04386af00361a543558699008a016402585370261021e3578075815e001202fc03b02ba00ec00d86ad0d2a1abc34c84a50a66017c01980c080bf36fc6dc8523006d016637786ad0de21ba435786b1153e0b741cb403b8dde1ba42e940238046))) (q (q (ReplayFast.packedGroup 6 0x1b40fc803300a2208c32a81a10f5600ac05789bf1706436418a8c0d0d1a00e433e851f08d902be055806d0152014441181f90f5602bc2a68198815f00ac1dd80510caa09e41c18305015e0eac0c68332815f00cc0288823021a142c79540a98dba01b40fc802b055e195402888230f5600cc0d0899916ee32d486c8c010cfa0ef471880f9001901b60548005015e02ac0288823015200142a780cd0342004401583bb0f821eac0198585015a19545bb8cb500da3002058c22117d102a601580a909be195416740ab8b4a00aa054c2e1162100ae01585ef0a0221e2018c573001900ae01888ff005500c632b803102520c740558051015202e425c402b8cae02ac028882b0fae00cc05487c1100200c400881a10e36032433486d30cee035401584f71d9616cc0fa80b1077a26243c88865018e17542f68207086a19542fd8b0f16062bd41f9878d03c102e63d585ef05ea436401d831e815717bc05240a98bde208c02880a581be021204fc305025a24e40c5811b02561b64149407f855602ea018c86f00fe00c4472407f875e048c81c807f016604b404f80b300a20034182865710e619543f28b2c813f40e4314407f8bde10dc03f4031875e00c42c28581013e0032018c031075e02fa018c507034200a41d785ef0166195c028882b0fae027c006817f01ae052c10b8031023e27040f88013162e151c072409f81660c140288507034221cc0c68254812f0ca41068ba480ef0cac4d6805f037101be19481b303421b7403b898d05da266c3078ee51755017e00581ae80bb1b7410e402f87de0ca467b8485059612a200bc21f0027072c81c801307760362009c05d0392004c04281cb047240e40d081c7037e005c352869d0bca17ac02f884d00de025c431802f01b1025e09f810680df004c04281cb047240e40d081c9109a1b740e381bf001a424c431813f07ea00bc3e7899b02c602e418f405f8392004c81c81a100522b3c02f884f04e601bc1cf401780be072436e8013010a071c176853105fe213c3c5873704d6005c254405f8026021405e80c3132101760e386a309fa13fc298887b22f2192a017c08504723014196800310f625e46e18030802707240e590390342071c0df805106c220ac3eb802f00ba02bc2a68005019a004c1fa83f706b60b2c32b805f12ae00f202fc0cd03422bdc44d8b45024e168a01ec2e501f5004e81c80cd015e00140d080130cae00f4182805110561f5c41187ef02821b640d080a9213602ac2738589001a1584279816f013e2d12009c30520720334057800500a2208c3f781410066068467b8c1d00260ef404b848102e200741d0858909ce4294006405da072072c1c4805f00ba029423c80c18a9e001202ec1cb20720d8402888230f560172052c05f039640e41c4802f028206840e481bf085e003427580a50b1214d2052c30500a220ac3eb88230fde1584279816f18ae04f404fc34d1ddd025e0d080af000a05c423e82ac80bf072c81c836100a2208c3d581c90342071c01e805d812e04240579109000900f6014809e805f072c81c83bb032600bc32b86dd22122c7a017c6dd0aed004e36e899b0d6e218c01981a107fa0ef40fb835b0a9a34846188508801300b4004850118b5003e2778ba10fda20dc0b787ef0b361d3a004c0eb0012003c6968013015a03f2009c009075e003c01e800d1a5a343460b86bf00261bfc41e87d707ea06fc052810b0059004e00780f71a590026007803d07de34b460f82a705ea00246868c170d7e291437f82cb106e1eac3e090d920e607e412f827b1bf22d6a004c00f007a004c68f8c1f05ea0fbc153800d1a5a03c40048b5b0dae045462e88370f561f0486c828320e5004e2c28807077602fa007c02d001e240c403400f900e00f40e98cf5001e347c51b808d00ba152c13589910009003e00784670025003e00786f7005e307a021c545000900f6403803d00be316c1dd80c50e3634b40448008807b00f4696871b018a0eec403403d9a1a0304021803d183d010e35f805f18b600445ca838307820bd402186ff106e20f43e087d707160fd40df80ee808700445ca82f500be316c1e085570b3e03d43d587c1062e0c54839838b01da010c0ed81770eea1e141018279100d03d62cf859d00be316c1e085c10d7e28c43e8883707ea0fcc37e80d305560482060cd0d00be316c0088b951a3e03dc08290db0b222f7c41b82f30bba1eac3e081bf2062042477e8c1f01de0e2a051c72901e900f62be80c1100d00be69685c1007a074c044838301a1002607e8c1f01e203dc68f8a37012233d408e81bf15d60d845ca83bb0db200241f982cb005e160427e80c5026e04bc0fc80a31506381c758816f04be0cc418d412f852e09ac12d402f805e152c07d800480131f443e787c10c5a3f7c0f0858104be00343d28008823b03f460f80f101ee347c8b287d10faa1fec08e8ffb001904763e083bb146e160409b82e715d60d845ca82f50f5a46d40f040fd81e203dc68f8a3701fa201c080c30501f216b401c800d02de11b4080905481e32f7c0788c1f023a2baa078c01101ee347c5ca80f10b1e3894781909f106e20f40fc82890f8208245ad40f1972a147407b800d068e160427e85890aea05bc07890bd03ca201a08ecbdf207233d428e80f71a3e0e0c07e90450bba20dc41c81bf0f56) (ReplayFast.packedGroup 6 0x170405a83230166008400b826d153a2bc40208f6680430c8c1798aed15a62a6c81887ab004102ce53c801714f5013e05a80b68037000c7f5804f094e006c50680b71f3610c200dc4a701c2013c7f58fef000602e404280b70166139408b84fb0996145400d897c81733c247f540b7810a005c00440b38892214c2434073891a01ca038c48d00e101be246806e800b125400240b189360012057c48f000902b62a58004801b15d400640ab895e0032054c5af0019029e0bf800c814b160400640a38afe0032050c4fd0019015e0e18606800f0184003401d803a002432a8056803b177c02b86591bd60072010c3c70fa200841fa409f8a4e3b7a04dc65500a5006e129801a811f03a4559407b8caa0152007c07b120609c403d80ad075a0b845628233041e255c0048091011e03e432a8055185a003402880350cb6003a03dc0ad008a01ec1ef81550c7d01ee0088271015a0ef403d89ad031d01ee02287a5010a0eb400483690bae19540298051006a01b435e80f9001a02742c782f1020201ea047c30d0c1101160228095011e15aa04cc6550069023e047826b125e2642047c08f125e21ec17f864f0bd6028c26d84b2811f24bc05b408182fa0032024c081006a015c0288053005e01540348591213e069402480a6811b1954004400b8d7a31745a388368013002c004402d801600b2043c00b039d021600581148107002c4034081801620c203fc00b182501f600589ba80eb002c4b740718016154a037c00b0aa901b60058cb280d3002c5e5405d80162cda02bc00b170101560058cbc80a7002c61f40518016332a025c00b136900f60058b568077002c58d403980162d8a01ac00b19b100be0058c0a8057002c586401d80162bf200bc6350009004e27b800c8017005c092800b0026023c00b8587003a01a438e80dd01a900760058017120600740058013011e005c369802b01a219a433b808d0b6613dc0fa846f1f4a2a0454790908057005c00988a3011d007600b8013011e228c00580171206032200bc00b0026023c028801d0056024401a80168057002c2c3802f017e00bc01a800b0026001454a802b182900d600586dd0c0d00be00e800b0026023c02886dd005e0eec3038016805f002c009808f003a01442c380350142005c4bc8039040a11bc51987c90cfe098200bc02b002e00bc04d831f00e222d201ac01700162e74071401d8016004c0478051002e0ebc18280290e22007401d84e709f613e427a8035007a214c195403d801a00ac02b84f3063d00ee0058013011e00ac01d90391f72177c2f587af1e6d00ee0058013005600d4237844f0016004c047801700521c441d7801106560264025403580a6002a00ec00b0026023c18283af002e027c00e894d02fe45c43b5843307ba19ec3ca821702361884103401389be005c015800b00262f0c1dd8b9d04de0c945e74033840a1112009c00b002600ac26f81630a8e21e481c8082805f00ac10540138486004a00bc22b0015004e071800b802611740054013802600ac0058089153d004e005845d002600bc015854f0a9a150c002801709be340a017c08509be140404280810026002c015802f03f2263417082ed1cb237e2017c06d034200ac2a68c0510c634845098059122637c484f81b101a60aac043401380161174009800b034200ac67b89cd00fa00bc623803500661ad40058279081a0d541fe873d098606c403f4035877a19f442a402f8026002c2df80748027002c009837b02cd004e26f800b08ba00ac6238389005e004c1c4402f8056002c22e8017222d004e015800b08ba2f4403681a10056002c22e8cf7006a088c1e386b5091a1b7422a81f900260cb431d802e802701b40d0802b0016117467b803508aa07640fc8223078e1ad413c86dd0b8607040ba8f0308e200ba005c013007600f400583b700b9002e01d80c10342002c5a286591969002e009800b00a100ee00982130075002e4108fdf001500f605a80139202153c00284df00561b7401e8013034200ac036808500aa15345aa8d2117b6314c81884750f521eac7ef87d1015201ba02ac02b0a9a14045704013814a021408486dd005601b42a68a9f00aa06246028b550102004c821816510c604cc39a89070f721f4c054c2892255029601586dd007b153454f80ff0312286401e409b805627fa038c8230f5601c204cc2750bc501b603685850e4e0374015806d016a004457d80b5002200ac21f406d802202642808a6280171ad41958f9b08ba06bc4d6800b00d9026600883ab0646151c2a681a1002200ac36e838111a22e1422e9135007a00ea03bc2e7025d01560d0802b00a901b6806805b077a3ff425e86fc8077049403b403989ee13e43518385069d00ae32a803b007200ac1dd8091012a30dc3ed8547187500ee01d8039005602440368cbf0112151c666406d8056240c01c403b80da00e4015809121ce20844158fdf0fae026478a85890076026c00883ab0eb22de204dd165037e026a01dd0e705ea00ec75940998056022404c8509007200ac0488547180501fe069807e81330fbc03680390056024404c867d077a0d545fb809f001a38c4856409980560eb43ed80b280db17bc01980a4807300ac04c801100720224015403980a2208c03681f901561eac0d0802b0152195401c8c4116d230ec86c80b08073)) (q (ReplayFast.packedGroup 6 0x1f4c7c0403787ea00dc1f940658cb60192036c5dd006e3c0a032c00b0036016c52c40518cb6014201bc1ad006d009e39f87b9107a1f4c37f83f5004e0fca020c5d705e60f1c35e8041066e09640d887bb0f7220143e9861f07e6019401b4051801600a4023801b0022016c1918ad314a607fc34382cb1be100be00e85870a2a1a7c028401d8b0e064c00e4025865e009200bc655004a00bc00b8a7080cf089c15589768047175c03381fb0402034c03681ff05e61b04011806300ca0cec3dd88050bee187a011c0d30046019a036c1b105e61b0426185931dca20dc41c87ab102e1ee48188735021e1dfc0e240678bae0f1c17986c1213e36dc12c88db13de17740fd81ff040220dc11381ad01a61eac818810f05a5017e052805e801f003c0338bcc801f003c04b400984da0022035c00f177101a6007827c80cf003c106405f94d6002200fc01f00110176370800880b7032c0044057801e213202ac00f0e49014e3f0800880a3412c004404fa04a0022025c6cb001101263648008808f003c0724045801e033201ec00f07cd00ee0078a9a8073003c54c4035801e2a72019c00f149500c63cf8008805f0dfc004402d8a1a029a015c0730f9a01ba014c721001100961e78008803b1e04004401b9e12002200cc587007e44b4215401786da002200acf770011004e8288008801f204c004400d801a02bc0588e18801b385c0028fb68017070c004c0090016039c02b40098012002c041800d0035002600b80e70012020c00780130caa00d41e0802e8027020c00e801301ce003c00b8009001600fc32a8055006a00bc02890af03ce05bc0df804e8027020c0058013003a00fc2378a330032039c4bc87c9002a098433585bc803b1c9c0058fbd0105005e00480170135006e192802c802f08ac00540158026006a005c0110016020c00a865901ce007401c85df002e084c13b8601005600ec3d288d903f2069c04240158016020c2ef80e7006a0174008801d002e084c300808700a607e4045400b801e002c019400d80fa26b4046400b808a002c00a800d0052014a00ac3bb012600540128957185a029403c400d8016003419580090caa029404480dd0062019a006c00d0016022401e804700cd00f601e80478caa017a01ec0a1011207e413c80e7009600d40348051078200f404286bd008e007417a90bd0f5a3ac44a78e9503560704152865d0175011e36c80a105fa086403581190102306201ec5e50f4a2b0412f8eb100390036008800c8063028401880a900ed00c60528031015601da006c3bf06520eec0738045001e002c00e845d00120da432a8035014a022402480dd0a3a02841a3858900620034055816f217a0b9c0fc812e80170114007800b006700a4017400b81ce002c01a80298caa1174004400b805213ac00580e7001e0ca41f386c1079a0bdc0198bad0dfa165c32d803d04be3c2c3e187b910060cdc2ea82230c2e192c042850310963cfc03d8008807b0f3436086fd0cb62eb42cb858905ee1934327868911b21a8c34e85030ab200243db8655067229b402a40338d820f3417b883710721f043b187b91e16175419b825f0f4a194404285030c1618647df4029801e01b403f8655007a002400e80b510960cac1c4808503f2404c62e400b801600cc32a8009016a00a2019c08900a1002e005801d006600f632a821b001100ce03483610059002e17a800b0012195402983c10a7e015401e808505da02b2005c02d0776002c1de83c100b601d401981790c0a0cac2b1804702260a54335866d0879002e275884b00160212045ceb104fe253a02fc2110011013e5f0802c80830bcc360880e807f01047bb803e808301047bb8178808312447bb826f010500ce07380330caa00242ef8017014a05e430085ff09b60f946f5900c8067161400b8587014a1bac017806d00a6014401a83c10022007417a80330012020c1708665010a00f635e85d7013900ce00b802f078202942c3806d09d6161402886eb0016101c04240298caa1964004845d0079005e00780e7002e017c0414017853600a2007c2310112005c05383af001d005e1d78017001f09c400783a2802f05bc00b803300a2163c00783c3032a17c433e80850956196c1938ebb08d100ce301808c802f180c019400380061e7c00b403f8122020a00dc0a30061000e00d800306f225e4041401b8006005c01f823500361a74311855f0846192a00dc01700060de400d804108ae199c23f4041802e00fc11a80030b92157c33384270c4d00fe00d8017007e1a7c35184f51fa500fe00183790b0e006c01f84c708421724807809120723fac045888304ad00fe14080168037112c041844d094e005c00182e10036095c11a84448037113400185e0802f039c00b8041003600ce04c80088037039c22e80350cb200e200bc041002e006c019844b011a0142019c01b0082005c05b805108ba196401e401b808200fc020844b0106006c0208033012a014a019c0410896023200dc0410036013c226844b0012020c32a8003006601a2027c041007f05e405b401b809e0f1c1948041010a13d400984fb0a1e00fc00d81bf005a05340b2404f80820f2c016404183861c847848fbd10f1008600980a30a29005e26f804f141a3fbc02786e7003e0cbc6d58da30d9a05247aa81090e463b5c40980110b06) (ReplayFast.packedGroup 5 0x62002400284df001a000429f8031002a00240c040018066002c1888003000200c400340018622000c32a80310001003600d8ae28013004400140058022002c0188003000a006c004400581ce006c0018ae9002e003401380050006003c84f8df11226016448381b109860aac06980611166036a007c0270036000c0ff8a5b0036000c04480ad15c5003600d800315e100060008cb0801300045644007800233ca002c0310006006c01a40038006001432b801b0012000400a89e2800b000c00380030bae009c002801b001e13a429f8013001a137c01c401381ce006c26f8ae6801f0004001800501ce006c0138acd000201142eb8037122600340ff84ef00be2942006c03721ca4482003c02900ba006c32a8ab2800700a4005801b000601740008ac715a614fc26f8ae080070004013800505e6039c005801300362b1c576803b00d600dc4898fd11dca25dc0fc82cb106e20f411187ab0fae095c81883f51dc204240df819f02de01341e88003075e066c5704005802e004c005801b14f1000e0b7802c8003000401488f28003039c009802f000e003c0008007000600fc01e85c1039a008416a8049000e00fc248801b011d000e000803d000a161c014804f02721a7c0018512800f00a402785870d3e144c00085c1007a00fc8c880030272010c03440018002001600d80548003002c018803f0002006401e81810912001c00f800d004a000c70f80051f7d001e00880470a122f5468483ab16ca340c85f800702b607b474a80670045000600c803d0b0e00a401f8507009e1a7c28a851305aa007400184a71dbe387c78c8071019e06b43f5802b2112000200cc03d005200fc00c858700920b5402040498b0e00a4027869f0a2612840018050803300f4014803f0b0e013c34f80490a26145400c80030095014604f8fbe80973efc16a809e801b0094006404180a61452007c491001e195402b4037800e196c00b801300b6002c1ae4007800e00ce008802780360c8a003c0330082018c03280070bae0bcc32e865f0d7a0f1c0138735026601b401b85890fa2205c273852900a2012c29b404180ca001c179865d0cbe00cc80e84f1008100ce032865b00b6006c01940658cae001e0058007003600ea003c06505e61af40398617044a01bc39a807505de200c7b6903103fa01dc7818529037603cc8ba80070ece13b43b0811080ef0194039807505de3f2a03ac6bd0cbe1974032861700de1cd41e382f30fa620e41fa83f31b6e06c41668289062a1ea439c852901e6040a037c3c700dd01ce1e382f3203a01be3db87b90f56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29439 : (runProg 6 (evenMask 217) (s29439,get4 s29439 0) p29439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h104 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29439 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z4623,Z884,Z884⟩,⟨Z1639,(R Z5532 u102 102),Z1639,Z1639⟩,⟨(R (R Z2608 u116 116) u118 118),Z6822,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u84 Z187 84),Z4191,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1082,(R Z4813 u12 12),Z1082,Z1082⟩,⟨Z1808,Z5671,Z1808,Z1808⟩,⟨(R u120 Z2913 120),Z7010,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4334,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5216,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z5790,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7347,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z644,Z4482,Z644,Z644⟩,⟨Z1443,(R Z5371 u102 102),Z1443,Z1443⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6342 u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3472,Z7667,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,Z4667,Z915,Z915⟩,⟨(R u65 Z1689 65),Z5576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6856,Z2651,Z2651⟩⟩,⟨⟨(R Z296 u102 102),Z4219,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1128 u118 118),(R (R Z4838 u12 12) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u104 Z1845 104),Z5697,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2957 121),Z7122,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4372,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,Z5249,Z1336,Z1336⟩,⟨(R u44 Z2193 44),Z5842,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7477 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4523 u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1496 u125 125),Z5424,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2423,(R Z6542 u28 28),Z2423,Z2423⟩,⟨Z3545,(R Z7738 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3983 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),Z4730,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1729,(R Z5607 u102 102),Z1729,Z1729⟩,⟨(R (R Z2692 u20 20) u56 56),Z6916,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4260,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z4859 u12 12),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),(R Z5726 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z7209,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z529,Z4414,Z529,Z529⟩,⟨Z1370,Z5271,Z1370,Z1370⟩,⟨(R u44 Z2244 44),Z6002,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3341,Z7533,Z3341,Z3341⟩⟩,⟨⟨Z778,Z4554,Z778,Z778⟩,⟨Z1557,Z5452,Z1557,Z1557⟩,⟨Z2454,Z6719,Z2454,Z2454⟩,⟨Z3591,Z7784,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4017 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,(R (R Z4788 u12 12) u102 102),Z1028,Z1028⟩,⟨Z1768,Z5646,Z1768,Z1768⟩,⟨(R (R Z2848 u53 53) u56 56),Z6971,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4306,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4883 u12 12),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5756,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7266,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z589,Z4443,Z589,Z589⟩,⟨Z1423,Z5306,Z1423,Z1423⟩,⟨(R (R Z2318 u46 46) u61 61),Z6190,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z7612,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z827 1),Z4587,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1594,Z5498,Z1594,Z1594⟩,⟨(R u121 Z2541 121),Z6772,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z4643,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1644,(R Z5536 u102 102),Z1644,Z1644⟩,⟨Z2616,Z6833,Z2616,Z2616⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1089 54),(R Z4819 u12 12),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1816,Z5675,Z1816,Z1816⟩,⟨(R u57 Z2939 57),Z7024,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4343,Z440,Z440⟩,⟨(R u121 Z1277 121),Z5228,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2140 44),Z5801,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3247,Z7377,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z681 78),Z4494,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5376,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,(R Z6442 u116 116),Z2401,Z2401⟩,⟨Z3500,Z7677,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z4672,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1698 65),Z5588,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z6863,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4226,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z4843 u12 12),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5708 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7152,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4380 u102 102),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1341,Z5257,Z1341,Z1341⟩,⟨Z2202,Z5855,Z2202,Z2202⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7495,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4530 u102 102),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u126 Z1530 126),(R Z5432 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2432,Z6570,Z2432,Z2432⟩,⟨Z3563,(R Z7751 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R Z4770 u12 12),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1746,Z5615,Z1746,Z1746⟩,⟨(R u117 Z2764 117),(R Z6922 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4271 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,(R Z4863 u12 12),Z1177,Z1177⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5733 u102 102),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3046 121),Z7224,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z543,Z4420,Z543,Z543⟩,⟨Z1381,Z5279,Z1381,Z1381⟩,⟨(R u44 Z2250 44),Z6038,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3355,Z7567,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z796 78),Z4563,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1564,(R Z5458 u102 102),Z1564,Z1564⟩,⟨(R u104 Z2488 104),Z6725,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3608,Z7800,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4025 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z4793 u12 12),Z1051,Z1051⟩,⟨Z1777,(R Z5655 u102 102),Z1777,Z1777⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6979,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z387,Z4315,Z387,Z387⟩,⟨(R u84 Z1225 84),(R Z4889 u12 12),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2086 57),Z5762,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3200 126),(R Z7281 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4448,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1427,(R Z5341 u102 102),Z1427,Z1427⟩,⟨Z2323,Z6206,Z2323,Z2323⟩,⟨Z3425,Z7622,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),Z4594,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1603 u79 79),(R Z5510 u102 102),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u121 Z2548 121),Z6787,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z4648,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1655,Z5545,Z1655,Z1655⟩,⟨Z2621,(R Z6842 u28 28),Z2621,Z2621⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4206,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z4826 u12 12),Z1105,Z1105⟩,⟨Z1822,Z5681,Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z7046,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4348,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1288,Z5237,Z1288,Z1288⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨(R Z3258 u125 125),Z7428,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u78 Z689 78),Z4510,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1475,Z5397,Z1475,Z1475⟩,⟨Z2407,(R Z6486 u116 116),Z2407,Z2407⟩,⟨Z3506,(R Z7703 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z944 84),Z4685,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1704 65),Z5596,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6871,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),Z4232,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z4849 u12 12) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u117 Z1914 117),(R Z5712 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7181,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z490,Z4386,Z490,Z490⟩,⟨Z1359,(R Z5261 u102 102),Z1359,Z1359⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨Z3320,Z7506,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z714 7),(R Z4535 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1539 126),Z5437,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2439,Z6602,Z2439,Z2439⟩,⟨Z3569,(R Z7758 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4000 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),(R Z4774 u12 12),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1758,Z5626,Z1758,Z1758⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6931,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4276,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z4869 u12 12),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),(R Z5741 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3056 121),Z7242,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z574,(R Z4427 u102 102),Z574,Z574⟩,⟨Z1388,Z5290,Z1388,Z1388⟩,⟨(R u44 Z2259 44),Z6110,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3375,(R Z7590 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z800 78),Z4567,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1580,Z5467,Z1580,Z1580⟩,⟨(R u104 Z2500 104),(R Z6746 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3615,(R Z7821 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4030 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u117 Z1058 117),(R (R Z4802 u12 12) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,(R Z5661 u102 102),Z1789,Z1789⟩,⟨(R u120 Z2857 120),Z6986,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4323,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z4897 u12 12),Z1235,Z1235⟩,⟨(R u57 Z2097 57),Z5773,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),Z7308,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z611,Z4466,Z611,Z611⟩,⟨(R u84 Z1431 84),Z5356,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2339,Z6270,Z2339,Z2339⟩,⟨Z3441,(R Z7641 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),Z4599,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1614,Z5515,Z1614,Z1614⟩,⟨Z2564,Z6800,Z2564,Z2564⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z4652,Z907,Z907⟩,⟨(R u1 Z1663 1),Z5558,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z6849,Z2629,Z2629⟩⟩,⟨⟨(R Z269 u14 14),(R Z4212 u102 102),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1124 u118 118),(R Z4831 u12 12),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 Z1832 44),Z5691,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2952 121),Z7089,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4364,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5241,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2187,Z5826,Z2187,Z2187⟩,⟨(R u126 Z3291 126),(R Z7459 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4516 u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1485,Z5419,Z1485,Z1485⟩,⟨Z2415,Z6522,Z2415,Z2415⟩,⟨Z3522,(R Z7721 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),Z4691,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1718,(R Z5600 u102 102),Z1718,Z1718⟩,⟨Z2680,Z6895,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),Z4248,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z4853 u12 12) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R Z5719 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z7199,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4396,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5267 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2239 u108 108),Z5974,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3325,Z7516,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),(R Z4547 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5444,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2450 u79 79),(R Z6646 u116 116),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3575,Z7770,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4007 u12 12) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4778 u12 12),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1762,Z5638,Z1762,Z1762⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6953,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4286,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1212 120),(R Z4876 u12 12),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u104 Z2061 104),(R Z5752 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z3060 121),(R (R Z7255 u28 28) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z580,Z4434,Z580,Z580⟩,⟨Z1392,Z5297,Z1392,Z1392⟩,⟨Z2308,Z6142,Z2308,Z2308⟩,⟨Z3385,(R Z7596 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),Z4582,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1586,Z5480,Z1586,Z1586⟩,⟨(R u57 Z2521 57),Z6761,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4044 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1076,(R Z4807 u12 12),Z1076,Z1076⟩,⟨Z1796,Z5665,Z1796,Z1796⟩,⟨(R u117 Z2862 117),Z7002,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4328 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),Z5201,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z7326,Z3231,Z3231⟩⟩,⟨⟨(R Z623 u14 14),Z4474,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1436,(R Z5364 u102 102),Z1436,Z1436⟩,⟨(R Z2346 u125 125),Z6314,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3447,(R (R Z7650 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z864,Z4616,Z864,Z864⟩,⟨Z1633,Z5523,Z1633,Z1633⟩,⟨Z2576,Z6812,Z2576,Z2576⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z4624,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1640,(R Z5533 u102 102),Z1640,Z1640⟩,⟨(R Z2611 u118 118),Z6823,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z189,Z4192,Z189,Z189⟩,⟨(R u54 Z1083 54),(R Z4814 u12 12),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1813,Z5672,Z1813,Z1813⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7016,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4338,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5224 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z5796,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3243,(R Z7356 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R Z651 u79 79),Z4486,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1447,(R Z5372 u102 102),Z1447,Z1447⟩,⟨(R u126 Z2386 126),Z6378,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3473,(R Z7671 u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z4668,Z917,Z917⟩,⟨(R u65 Z1692 65),Z5579,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6857,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z302 7),Z4220,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,(R Z4839 u12 12),Z1129,Z1129⟩,⟨Z1848,Z5700,Z1848,Z1848⟩,⟨(R u121 Z2961 121),(R Z7130 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4374,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1337,Z5251,Z1337,Z1337⟩,⟨(R u44 Z2194 44),Z5845,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3302 126),Z7478,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4525 u102 102),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1497 u125 125),Z5425,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2428,(R Z6546 u28 28),Z2428,Z2428⟩,⟨Z3546,(R (R Z7739 u28 28) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3984 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z4731,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1736,Z5608,Z1736,Z1736⟩,⟨(R u117 Z2757 117),Z6918,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4263,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z4860 u12 12),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z5730 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7217 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,Z4415,Z535,Z535⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨(R u44 Z2245 44),Z6006,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3351,Z7546,Z3351,Z3351⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4556,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1558,Z5453,Z1558,Z1558⟩,⟨(R u44 Z2461 44),Z6722,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3593,(R Z7785 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4020 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4789 u12 12),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1770,Z5652,Z1770,Z1770⟩,⟨(R (R Z2849 u53 53) u56 56),Z6973,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4307,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z4884 u12 12),Z1222,Z1222⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5759,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R Z3119 u116 116),Z7272,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z593,Z4444,Z593,Z593⟩,⟨Z1424,Z5312,Z1424,Z1424⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6194 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z7615,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z828 1),Z4590,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1597,Z5502,Z1597,Z1597⟩,⟨(R u121 Z2542 121),Z6773,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z4644,Z897,Z897⟩,⟨Z1649,(R Z5540 u102 102),Z1649,Z1649⟩,⟨Z2617,(R Z6837 u116 116),Z2617,Z2617⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4200,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1092 54),(R Z4820 u12 12),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1817,Z5678,Z1817,Z1817⟩,⟨(R u57 Z2940 57),(R Z7025 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z450,Z4344,Z450,Z450⟩,⟨(R u121 Z1279 121),Z5229,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2151 44),Z5802,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3255,(R Z7386 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z683 78),Z4496,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5380,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z6450,Z2402,Z2402⟩,⟨Z3501,(R Z7691 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z4674,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1700 65),Z5589,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z6866,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4227,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z4844 u12 12),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1871,(R Z5709 u102 102),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7156 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4382,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1352,(R Z5258 u102 102),Z1352,Z1352⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨(R u126 Z3306 126),Z7501,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4531 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1533 126),Z5433,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2433,Z6578,Z2433,Z2433⟩,⟨Z3564,(R (R Z7752 u28 28) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3992 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R Z4771 u12 12),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1752,Z5618,Z1752,Z1752⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6923,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4272 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z4866 u12 12),Z1182,Z1182⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5736 u102 102),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3047 121),Z7227,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4422,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1384,Z5280,Z1384,Z1384⟩,⟨(R u44 Z2253 44),Z6058,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3357,Z7572,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z797 78),Z4564,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1565,(R Z5462 u102 102),Z1565,Z1565⟩,⟨(R u104 Z2489 104),(R Z6729 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3611,(R Z7801 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4797 u12 12),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1782,(R Z5656 u102 102),Z1782,Z1782⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6980 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z4892 u12 12),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),Z7282,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4452,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1428 84),(R Z5352 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2332,Z6210,Z2332,Z2332⟩,⟨Z3427,Z7634,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),Z4595,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1604 u79 79),Z5511,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6791 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z4649,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1656,Z5549,Z1656,Z1656⟩,⟨Z2622,(R Z6845 u28 28),Z2622,Z2622⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4207,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R (R Z4827 u12 12) u102 102),Z1107,Z1107⟩,⟨(R u44 Z1826 44),Z5686,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7047,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z467 78),Z4352,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1296,Z5238,Z1296,Z1296⟩,⟨(R Z2183 u108 108),Z5810,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3259 u125 125),Z7438,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u78 Z690 78),Z4511,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1476,Z5401,Z1476,Z1476⟩,⟨Z2409,(R Z6494 u28 28),Z2409,Z2409⟩,⟨Z3517,Z7706,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R u84 Z945 84),Z4686,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1706,Z5597,Z1706,Z1706⟩,⟨Z2668,(R Z6872 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),Z4235,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z4850 u12 12) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1919 u102 102),(R Z5715 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3018,Z7182,Z3018,Z3018⟩⟩,⟨⟨Z493,Z4387,Z493,Z493⟩,⟨Z1361,(R Z5262 u102 102),Z1361,Z1361⟩,⟨(R Z2236 u108 108),Z5958,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3321,(R Z7510 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),(R Z4536 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),Z5438,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2441,Z6618,Z2441,Z2441⟩,⟨Z3570,(R (R Z7766 u28 28) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),(R Z4775 u12 12),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1759 u102 102),Z5632,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6940,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4278,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4870 u12 12),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2021 71),(R Z5742 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3057 121),(R Z7250 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z575,Z4430,Z575,Z575⟩,⟨Z1389,Z5291,Z1389,Z1389⟩,⟨(R u44 Z2263 44),Z6126,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3378,(R Z7591 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z801,Z4568,Z801,Z801⟩,⟨Z1581,Z5471,Z1581,Z1581⟩,⟨(R Z2503 u108 108),(R Z6754 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3616,(R Z7830 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4032 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u117 Z1064 117),(R Z4804 u12 12),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1791,(R Z5662 u102 102),Z1791,Z1791⟩,⟨(R u120 Z2858 120),(R Z6992 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4324,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z4903 u12 12),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z5774,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),Z7309,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z615,Z4467,Z615,Z615⟩,⟨Z1432,Z5357,Z1432,Z1432⟩,⟨(R Z2342 u125 125),(R Z6286 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3443,Z7642,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),Z4602,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5516,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2567 54),Z6806,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z4654,Z908,Z908⟩,⟨(R u1 Z1672 1),Z5560,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6850,Z2632,Z2632⟩⟩,⟨⟨(R Z272 u14 14),Z4213,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1125 u118 118),(R Z4832 u12 12),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z1833 44),Z5692,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2953 121),(R Z7097 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4366,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1326,Z5245,Z1326,Z1326⟩,⟨(R Z2188 u108 108),Z5827,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7468,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4518 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1487,(R Z5420 u102 102),Z1487,Z1487⟩,⟨Z2417,(R Z6526 u116 116),Z2417,Z2417⟩,⟨Z3524,Z7722,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z4692,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1723,(R Z5601 u102 102),Z1723,Z1723⟩,⟨(R (R Z2689 u20 20) u56 56),Z6905,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4251,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z4854 u12 12) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R Z5720 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7203,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4399,Z519,Z519⟩,⟨(R Z1365 u28 28),Z5268,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2240 u108 108),Z5986,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3326,(R Z7522 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R Z4548 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5445,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2451 u79 79),Z6662,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3577,Z7776,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4779 u12 12),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1763 u102 102),Z5641,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2825,Z6959,Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4288,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4877 u12 12),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5753,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3069,Z7258,Z3069,Z3069⟩⟩,⟨⟨Z583,Z4435,Z583,Z583⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨Z2310,Z6146,Z2310,Z2310⟩,⟨Z3386,Z7599,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),Z4583,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1588,Z5488,Z1588,Z1588⟩,⟨(R Z2530 u53 53),(R Z6762 u116 116),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3627⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4046 u12 12),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1077,(R Z4808 u12 12),Z1077,Z1077⟩,⟨Z1797,Z5666,Z1797,Z1797⟩,⟨(R u117 Z2865 117),Z7003,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4330,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5202,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z5782,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7332,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4476,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1437 84),(R Z5365 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2347 u125 125),Z6318,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,Z7654,Z3469,Z3469⟩⟩,⟨⟨Z873,Z4618,Z873,Z873⟩,⟨Z1634,Z5525,Z1634,Z1634⟩,⟨(R Z2584 u58 58),(R Z6816 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z4627,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1641,(R Z5534 u102 102),Z1641,Z1641⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6827 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z194,Z4195,Z194,Z194⟩,⟨(R u54 Z1086 54),(R (R Z4815 u12 12) u102 102),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1814,Z5673,Z1814,Z1814⟩,⟨(R u120 (R u104 Z2924 104) 120),Z7019,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4339,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z5225,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z5797,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3245,(R (R Z7360 u28 28) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z679 78),Z4490,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1461,Z5373,Z1461,Z1461⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6406,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3491,Z7675,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,Z4670,Z932,Z932⟩,⟨(R u65 Z1694 65),Z5586,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6860,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),Z4221,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z4840 u12 12),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1851 104),Z5701,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2962 121),(R Z7131 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z481,Z4375,Z481,Z481⟩,⟨Z1339,Z5252,Z1339,Z1339⟩,⟨(R u44 Z2196 44),Z5846,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3303 126),Z7489,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4526 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1498 u125 125),Z5429,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,(R Z6558 u28 28),Z2429,Z2429⟩,⟨Z3547,(R Z7742 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3986 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),Z4732,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1740,Z5610,Z1740,Z1740⟩,⟨(R u117 Z2758 117),Z6920,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4266,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1174 71),(R Z4861 u12 12),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5731 u102 102),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3034 57),Z7220,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4416,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1374,Z5276,Z1374,Z1374⟩,⟨(R u44 Z2247 44),Z6018,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3352,(R Z7555 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4561,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1559,(R Z5454 u102 102),Z1559,Z1559⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6723,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3595,Z7786,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1047 u53 53),(R Z4790 u12 12),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1771,(R Z5653 u102 102),Z1771,Z1771⟩,⟨(R Z2850 u56 56),Z6975,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4308,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u120 Z1223 120),(R Z4887 u12 12),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5760,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z3120 u108 108),Z7275,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z594 u108 108),Z4446,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1425 84),Z5320,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6198,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,(R Z7616 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z830 1),Z4591,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1600 u79 79),Z5508,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6777 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z4646,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1651,(R Z5541 u102 102),Z1651,Z1651⟩,⟨Z2619,(R Z6840 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4202,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4824 u12 12),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1818,Z5679,Z1818,Z1818⟩,⟨(R u57 Z2941 57),Z7026,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z460,Z4346,Z460,Z460⟩,⟨(R u121 Z1280 121),Z5233,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5805,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3256,Z7405,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z684 78),Z4506,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5383,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,Z6462,Z2403,Z2403⟩,⟨Z3503,(R (R Z7695 u28 28) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z4675,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1701 65),Z5591,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R Z6867 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4230,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z4847 u12 12),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1909 117),(R Z5710 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7162,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z485 78),Z4383,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1355,(R Z5259 u102 102),Z1355,Z1355⟩,⟨Z2207,Z5862,Z2207,Z2207⟩,⟨Z3317,Z7503,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),(R Z4532 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1535 126),Z5434,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2435,Z6590,Z2435,Z2435⟩,⟨Z3566,(R Z7753 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3996 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),(R Z4772 u12 12),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1753,Z5619,Z1753,Z1753⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6926,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4274,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R Z4867 u12 12),Z1196,Z1196⟩,⟨(R u71 Z2016 71),(R Z5737 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z7232,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4424,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1386,Z5285,Z1386,Z1386⟩,⟨(R u44 Z2254 44),(R Z6062 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3359,Z7582,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z798 78),Z4565,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1566,(R Z5463 u102 102),Z1566,Z1566⟩,⟨Z2490,Z6741,Z2490,Z2490⟩,⟨Z3613,(R Z7815 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4027 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z4799 u12 12),Z1054,Z1054⟩,⟨Z1787,(R Z5657 u102 102),Z1787,Z1787⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6981,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4319,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4893 u12 12),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2091 57),Z5769,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3203 126),(R Z7290 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4462,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1429 84),Z5353,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2334,(R Z6226 u116 116),Z2334,Z2334⟩,⟨Z3428,Z7636,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z847 65),Z4596,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1605 u79 79),Z5512,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6794,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),Z4650,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1658,Z5552,Z1658,Z1658⟩,⟨Z2623,(R (R Z6846 u28 28) u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4210 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z4828 u12 12),Z1108,Z1108⟩,⟨(R u44 Z1827 44),Z5687,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2949 121),Z7062,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z469,Z4362,Z469,Z469⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5239,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2185 u108 108),Z5816,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3260 u125 125),(R Z7447 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4514 u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1481,Z5406,Z1481,Z1481⟩,⟨Z2411,Z6498,Z2411,Z2411⟩,⟨Z3519,Z7712,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),Z4687,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1712,(R Z5598 u102 102),Z1712,Z1712⟩,⟨Z2669,Z6873,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R Z4851 u12 12) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1934 54),(R Z5716 u102 102),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3019 57),Z7195,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z512,Z4391,Z512,Z512⟩,⟨(R Z1362 u28 28),(R Z5263 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2237 u108 108),Z5962,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3322,Z7511,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),(R Z4545 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5441,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2444,(R Z6622 u116 116),Z2444,Z2444⟩,⟨Z3572,(R (R Z7768 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4004 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4776 u12 12),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1760 u102 102),Z5636,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6947,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4279,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),(R Z4874 u12 12),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2022 71),(R Z5745 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),(R Z7251 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z577,Z4431,Z577,Z577⟩,⟨Z1390,Z5292,Z1390,Z1390⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6130 u28 28),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3382,(R Z7594 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z803,Z4570,Z803,Z803⟩,⟨Z1583,Z5474,Z1583,Z1583⟩,⟨Z2507,Z6757,Z2507,Z2507⟩,⟨Z3618,(R Z7832 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4042 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1067 117),(R Z4805 u12 12),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1793,Z5663,Z1793,Z1793⟩,⟨(R u120 Z2859 120),(R Z6995 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4326 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5197 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7314,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4469 u102 102),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1434 84),Z5361,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2344 u125 125),Z6306,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,(R Z7643 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z856 65),Z4614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2572 54),Z6809,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,Z4656,Z909,Z909⟩,⟨(R u1 Z1674 1),Z5566,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,Z6853,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z287 78),Z4214,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1126 u118 118),(R Z4833 u12 12),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨(R u121 Z2955 121),Z7101,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,Z4367,Z476,Z476⟩,⟨Z1328,(R Z5247 u102 102),Z1328,Z1328⟩,⟨Z2189,Z5838,Z2189,Z2189⟩,⟨(R u126 Z3293 126),(R Z7472 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4519 u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1490,Z5421,Z1490,Z1490⟩,⟨Z2418,(R Z6534 u28 28),Z2418,Z2418⟩,⟨Z3525,(R Z7734 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z4704,Z961,Z961⟩,⟨Z1724,(R Z5602 u102 102),Z1724,Z1724⟩,⟨(R Z2690 u20 20),Z6908,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z326 71),Z4255,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z4857 u12 12) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R Z5723 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R Z7205 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z522,Z4400,Z522,Z522⟩,⟨(R Z1366 u28 28),Z5269,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2241,(R Z5990 u28 28),Z2241,Z2241⟩,⟨Z3333,(R Z7524 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),(R Z4551 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨(R Z2452 u79 79),(R Z6666 u116 116),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3579,Z7779,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,(R Z4014 u12 12),Z88,Z88⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4782 u12 12),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1764 u102 102),Z5642,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2842,Z6965,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z365 71),Z4290,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1217 120),(R Z4878 u12 12),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5754,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3071,Z7259,Z3071,Z3071⟩⟩,⟨⟨Z584,Z4439,Z584,Z584⟩,⟨Z1421,Z5302,Z1421,Z1421⟩,⟨Z2313,(R Z6162 u116 116),Z2313,Z2313⟩,⟨Z3388,Z7606,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),Z4584,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1590,Z5492,Z1590,Z1590⟩,⟨(R u121 Z2535 121),Z6766,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4047 u12 12),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1079,(R Z4811 u12 12),Z1079,Z1079⟩,⟨Z1799,Z5667,Z1799,Z1799⟩,⟨(R u117 Z2866 117),Z7006,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4331,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5206,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z5788,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7334,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4478,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1438 84),(R Z5366 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2377 126),Z6326,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,(R Z7658 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z881,Z4619,Z881,Z881⟩,⟨Z1637,Z5526,Z1637,Z1637⟩,⟨Z2596,Z6818,Z2596,Z2596⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z4628,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1642,(R Z5535 u102 102),Z1642,Z1642⟩,⟨Z2613,Z6832,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4196,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z4816 u12 12),Z1088,Z1088⟩,⟨Z1815,Z5674,Z1815,Z1815⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7021,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z436,Z4342,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5227,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨Z3246,Z7364,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z680 78),Z4492,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1464,Z5375,Z1464,Z1464⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6418,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3498,(R Z7676 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,Z4671,Z935,Z935⟩,⟨(R u65 Z1695 65),(R Z5587 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R Z6861 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4223,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z4842 u12 12),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1857 104),Z5707,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2963 121),Z7139,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z482,(R Z4379 u102 102),Z482,Z482⟩,⟨Z1340,Z5256,Z1340,Z1340⟩,⟨(R u44 Z2198 44),Z5852,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7491 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4527 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1499 u125 125),Z5431,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2430,(R (R Z6562 u28 28) u116 116),Z2430,Z2430⟩,⟨Z3550,(R Z7748 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3988 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R Z4768 u12 12),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1741,Z5611,Z1741,Z1741⟩,⟨(R u117 Z2761 117),Z6921,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z334,(R Z4270 u102 102),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z4862 u12 12),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5732 u102 102),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3045 121),Z7221,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4419,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1379,Z5278,Z1379,Z1379⟩,⟨(R u44 Z2248 44),(R Z6022 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3353,Z7556,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z795 78),Z4562,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1560,(R Z5457 u102 102),Z1560,Z1560⟩,⟨(R u104 Z2482 104),Z6724,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3596,(R Z7794 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4024 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4792 u12 12),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1776,(R Z5654 u102 102),Z1776,Z1776⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6976,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4311,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1224 120),(R Z4888 u12 12),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,Z5761,Z2083,Z2083⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7276 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z595 u108 108),Z4447,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1426,(R Z5329 u102 102),Z1426,Z1426⟩,⟨(R Z2321 u61 61),Z6202,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,(R Z7621 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),Z4593,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1602 u79 79),Z5509,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u121 Z2547 121),Z6786,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z4647,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1654,Z5544,Z1654,Z1654⟩,⟨Z2620,(R Z6841 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4203,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z4825 u12 12),Z1103,Z1103⟩,⟨(R u44 Z1820 44),Z5680,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2946 57),Z7035,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4347,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1282,(R Z5236 u102 102),Z1282,Z1282⟩,⟨Z2171,Z5806,Z2171,Z2171⟩,⟨Z3257,Z7417,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z687 78),Z4508,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5391,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z6470,Z2404,Z2404⟩,⟨Z3505,Z7699,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z4676,Z943,Z943⟩,⟨(R u65 Z1703 65),Z5592,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),Z6868,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4231,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R Z4848 u12 12),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1911 117),(R Z5711 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7176,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z486,Z4384,Z486,Z486⟩,⟨Z1358,(R Z5260 u102 102),Z1358,Z1358⟩,⟨Z2226,Z5868,Z2226,Z2226⟩,⟨Z3318,Z7505,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),(R Z4534 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5436,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2438,(R Z6594 u116 116),Z2438,Z2438⟩,⟨Z3568,(R (R Z7757 u28 28) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),(R (R Z4773 u12 12) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1754,Z5624,Z1754,Z1754⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6929,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4275,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z4868 u12 12),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5738 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),Z7241,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z573,(R Z4426 u102 102),Z573,Z573⟩,⟨Z1387,Z5286,Z1387,Z1387⟩,⟨(R u44 Z2256 44),Z6102,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3373,(R Z7588 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z799 78),Z4566,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1574,Z5466,Z1574,Z1574⟩,⟨(R u104 Z2495 104),Z6742,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3614,Z7820,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,(R Z4028 u12 12),Z141,Z141⟩,⟨(R u117 Z1056 117),(R Z4800 u12 12),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,(R Z5658 u102 102),Z1788,Z1788⟩,⟨(R u120 Z2856 120),Z6983,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4322,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1228 120),(R Z4896 u12 12),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2095 57),Z5772,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),Z7301,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,Z4464,Z599,Z599⟩,⟨Z1430,Z5354,Z1430,Z1430⟩,⟨Z2336,(R Z6254 u28 28),Z2336,Z2336⟩,⟨Z3430,Z7637,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),Z4598,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1606,Z5514,Z1606,Z1606⟩,⟨Z2560,Z6799,Z2560,Z2560⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),Z4651,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1659,Z5553,Z1659,Z1659⟩,⟨Z2626,Z6848,Z2626,Z2626⟩⟩,⟨⟨(R Z268 u14 14),(R Z4211 u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1114,(R Z4830 u12 12),Z1114,Z1114⟩,⟨Z1828,Z5688,Z1828,Z1828⟩,⟨(R u121 Z2951 121),Z7076,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z470,Z4363,Z470,Z470⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5240,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2186 u108 108),Z5817,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3261 u125 125),Z7455,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4515 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1484,Z5410,Z1484,Z1484⟩,⟨Z2413,Z6502,Z2413,Z2413⟩,⟨Z3521,(R Z7716 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z4688,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1717,(R Z5599 u102 102),Z1717,Z1717⟩,⟨Z2674,(R Z6883 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),Z4247,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z4852 u12 12) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z5718 u102 102),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z7196,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4394,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5266 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2238 u108 108),Z5970,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3323,Z7513,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),(R Z4546 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),(R Z5443 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2449 u79 79),Z6642,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3574,Z7769,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4006 u12 12) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4777 u12 12),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1761 u102 102),Z5637,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6950,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4283,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4875 u12 12),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),(R Z5746 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z7254 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z578,Z4432,Z578,Z578⟩,⟨Z1391,Z5296,Z1391,Z1391⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3384,(R (R Z7595 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z809 u79 79),Z4572,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1584,Z5475,Z1584,Z1584⟩,⟨(R u57 Z2509 57),Z6758,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4043 u12 12),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1070,(R Z4806 u12 12),Z1070,Z1070⟩,⟨Z1794,Z5664,Z1794,Z1794⟩,⟨(R u120 Z2860 120),(R (R Z6999 u28 28) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4327 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5198,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5778,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,Z7320,Z3211,Z3211⟩⟩,⟨⟨(R Z621 u14 14),(R Z4470 u102 102),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1435 84),(R Z5363 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2345 u125 125),(R Z6310 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,(R Z7646 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z859,Z4615,Z859,Z859⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5521 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2573 54),Z6811,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,Z4666,Z910,Z910⟩,⟨Z1680,Z5575,Z1680,Z1680⟩,⟨Z2637,(R Z6854 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u78 Z290 78),Z4215,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1127 u118 118),(R Z4837 u12 12),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 Z1838 44),Z5696,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2956 121),Z7112,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z477 78),Z4371,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1331,Z5248,Z1331,Z1331⟩,⟨(R u44 Z2191 44),Z5841,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u126 Z3294 126),Z7476,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4520 u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1495 u125 125),Z5422,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2420,(R Z6538 u28 28),Z2420,Z2420⟩,⟨Z3531,(R Z7735 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3982 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z4708,Z969,Z969⟩,⟨Z1726,(R Z5606 u102 102),Z1726,Z1726⟩,⟨(R (R Z2691 u20 20) u56 56),Z6911,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4259,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z4858 u12 12) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z5724 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z7208,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z523,Z4404,Z523,Z523⟩,⟨Z1368,Z5270,Z1368,Z1368⟩,⟨(R u44 Z2243 44),Z5998,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3339,(R Z7525 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z758,(R Z4552 u102 102),Z758,Z758⟩,⟨Z1554,Z5448,Z1554,Z1554⟩,⟨(R Z2453 u79 79),(R Z6702 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3589,(R Z7780 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4016 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z4787 u12 12),Z1023,Z1023⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨Z2843,Z6968,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z366 71),Z4291,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),(R Z4882 u12 12),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5755,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7263 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z586,Z4442,Z586,Z586⟩,⟨(R u84 Z1422 84),Z5305,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6174,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z7609,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z825 1),Z4586,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1592,Z5497,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6770,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4048 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u54 Z1080 54),(R Z4812 u12 12),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1805,Z5670,Z1805,Z1805⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z7007 u116 116),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4332,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5211 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z5789,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7337,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4480,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1440 84),(R Z5367 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2380 126),Z6338,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z7661,Z3471,Z3471⟩⟩,⟨⟨Z882,Z4622,Z882,Z882⟩,⟨Z1638,Z5531,Z1638,Z1638⟩,⟨(R (R Z2607 u116 116) u118 118),Z6820,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29439 ok29439)
