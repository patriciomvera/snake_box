import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31975 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864776894657298443) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 8412580087702768582708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 131957099724906) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107217) (lf 130851279847436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269899) (lf 1026943869671735392) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 1103472077786349576) (lf 5839151123) (lf 5839151123)) (node (lf 2056381) (lf 96768163708966) (lf 2056381) (lf 2056381))) (node (node (lf 1220629) (lf 9150611964845915668504) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 128651317035066) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195735) (lf 16845586458) (lf 123710025195735) (lf 123710025195735)) (lf 3162395)) (node (node (lf 119857170497674) (lf 1026906485403975708) (lf 119857170497674) (lf 119857170497674)) (node (lf 17248559295) (lf 9150593976835685220424) (lf 17248559295) (lf 17248559295)) (node (lf 2040039) (lf 16846143582) (lf 2040039) (lf 2040039)) (lf 3359063))) (node (node (node (lf 1335443) (lf 864791188308672519) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 126455917625396) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 1035945570495938646) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 96766955749396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 139275) (lf 810731499703140376) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 8486529194683838267446) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951382) (lf 1130525561388253192) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248952545) (lf 11409227818) (lf 17248952545) (lf 17248952545))) (node (node (lf 6641530511650192507012) (lf 98966515908636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642841239) (lf 123158187999296) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 1130517866685792292) (lf 1859683) (lf 1859683)) (lf 3195179)) (node (node (lf 4228112407) (lf 1026915279751823404) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 981902372551442508) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 1130534361910591562) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359083))) (node (node (node (lf 10000343173) (lf 13422911560) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 1080962875072053300) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712335) (lf 9150639022727563657306) (lf 1712335) (lf 1712335)) (node (lf 9224480056518695862450) (lf 107762206408726) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 864774699795087384) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333661712) (lf 105561572507706) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376087579) (lf 1130534357749841932) (lf 6376087579) (lf 6376087579)) (node (lf 3514795) (lf 114361960628286) (lf 3514795) (lf 3514795))) (node (node (lf 118209782161559) (lf 8265006121918684200988) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 8634112159970596012096) (lf 12953559221) (lf 12953559221)) (node (lf 8634112179769926238370) (lf 1130500274902138922) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424567)) (node (node (lf 1335331) (lf 119858310889516) (lf 1335331) (lf 1335331)) (node (lf 15503794371) (lf 131949851967564) (lf 15503794371) (lf 15503794371)) (node (lf 15906676909) (lf 7231871349203642138632) (lf 15906676909) (lf 15906676909)) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 15301959780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 8043645207327418089526) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1053967665586847844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130775) (lf 130852219371546) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 16643981370) (lf 1466419) (lf 1466419)) (node (lf 794701) (lf 1130494776001740822) (lf 794701) (lf 794701)) (node (lf 3211535) (lf 15972810840) (lf 3211535) (lf 3211535))) (node (node (lf 10268893321) (lf 123155772080156) (lf 10268893321) (lf 10268893321)) (node (lf 69823216672815) (lf 117661166649416) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012121219110) (lf 1103496269726875696) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178821)) (node (node (lf 10773132750418740527108) (lf 8855491092258906521644) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 14630764634) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192058031) (lf 81373255860236) (lf 132507192058031) (lf 132507192058031)) (lf 3441023)))) (node (node (node (node (lf 548871) (lf 11543085067) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 8265042163909842763828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 16107159664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177937) (lf 7674728317161321299980) (lf 16175177937) (lf 16175177937))) (node (node (lf 24740152582149) (lf 1080989264223535204) (lf 24740152582149) (lf 24740152582149)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1130496974085505032) (lf 14430134419) (lf 14430134419)) (node (lf 2007277) (lf 114360350015526) (lf 2007277) (lf 2007277))) (node (node (lf 29138736029701) (lf 9150666008041444212760) (lf 29138736029701) (lf 29138736029701)) (node (lf 103915996881045) (lf 7896107289032050409536) (lf 103915996881045) (lf 103915996881045)) (node (lf 123160269373654) (lf 1130517866014703642) (lf 123160269373654) (lf 123160269373654)) (lf 3293467)) (node (node (lf 1946378253) (lf 8486313016404165951532) (lf 1946378253) (lf 1946378253)) (node (lf 1597507) (lf 1035937873914544200) (lf 1597507) (lf 1597507)) (node (lf 2040037) (lf 1130514569895690302) (lf 2040037) (lf 2040037)) (lf 3277151))) (node (node (node (lf 1089541) (lf 5100748811) (lf 1089541) (lf 1089541)) (node (lf 1450151) (lf 12080627764) (lf 1450151) (lf 1450151)) (node (lf 44535388872717) (lf 8412724223781565628506) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 114359142055956) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 100065759117336) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 9150639002936354357302) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 1130493675819008012) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 855777393594843178) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 819740897981153308) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855784546461073558) (lf 131954281152576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (lf 3391789)) (node (node (lf 15100780697) (lf 105564659515436) (lf 15100780697) (lf 15100780697)) (node (lf 11953832472922519257092) (lf 1035947767908483148) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407411962027) (lf 138003608223832) (lf 131407411962027) (lf 131407411962027)) (lf 3162479))) (node (node (node (lf 11074117765) (lf 1138764) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 12214288438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 1026943868799320160) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 130851950936086) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 8265042148516679974936) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 622650) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 1130494775867523092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 111063828348996) (lf 3211529) (lf 3211529))) (node (node (lf 963870386017198226) (lf 8043681221830785957916) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058205) (lf 1080969472141819968) (lf 12685058205) (lf 12685058205)) (node (lf 195719848542244) (lf 1130511270018580522) (lf 195719848542244) (lf 195719848542244)) (lf 3473723)) (node (node (lf 3422871587) (lf 128654404042796) (lf 3422871587) (lf 3422871587)) (node (lf 14430101699) (lf 125358687682646) (lf 14430101699) (lf 14430101699)) (node (lf 69826572574827) (lf 7674611221371986198536) (lf 69826572574827) (lf 69826572574827)) (lf 3408249))) (node (node (node (lf 10268778629) (lf 16107044875) (lf 10268778629) (lf 10268778629)) (node (lf 95119232770189) (lf 8855301946572114755638) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595529) (lf 1053968765098475622) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577650871) (lf 765702102512386084) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 8265105198911463276568) (lf 3422773267) (lf 3422773267)) (node (lf 3557187603) (lf 1035947767908483130) (lf 3557187603) (lf 3557187603)) (node (lf 53332690034775) (lf 16845553686) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 909831584239665214) (lf 3178773) (lf 3178773))) (node (node (lf 32437673631771) (lf 131951865233436) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935550638) (lf 126457259802696) (lf 105565935550638) (lf 105565935550638)) (node (lf 16040911015) (lf 1130525564072607792) (lf 16040911015) (lf 16040911015)) (lf 3457353)) (node (node (lf 12148056227) (lf 100067638165556) (lf 12148056227) (lf 12148056227)) (node (lf 1646789) (lf 131956428636256) (lf 1646789) (lf 1646789)) (node (lf 1080995317913796782) (lf 91268860657676) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 10200743947)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 963869282075770932) (lf 11745419427) (lf 11745419427)) (node (lf 129207314768067) (lf 8634058128869695373398) (lf 129207314768067) (lf 129207314768067)) (node (lf 16174948529) (lf 6051225691885624573972) (lf 16174948529) (lf 16174948529))) (node (node (lf 81000834017446539126980612) (lf 1117021359777448042) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 12214845494) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 16845438984) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 7231979452087373643814) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182836929063844724740) (lf 7084324429206577840156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 12885524544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 12684861595) (lf 7379517379178834346028) (lf 12684861595) (lf 12684861595)) (node (lf 1614019) (lf 14630469708) (lf 1614019) (lf 1614019)) (node (lf 1974473) (lf 1103512763341062206) (lf 1974473) (lf 1974473)) (lf 3391845))) (node (node (node (lf 4630585349) (lf 119856096297018) (lf 4630585349) (lf 4630585349)) (node (lf 1351817) (lf 963869284760207412) (lf 1351817) (lf 1351817)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 936830092259754004) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 8633895965198249279512) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 1116992771602710582) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287234073) (lf 16442818572) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 107763951239216) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 8633895967397272535068) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 963875881829974080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15772459235) (lf 1130507971215212582) (lf 15772459235) (lf 15772459235)) (lf 3244337)) (node (node (lf 12953264273) (lf 109962706092076) (lf 12953264273) (lf 12953264273)) (node (lf 125357748953282) (lf 119855223881804) (lf 125357748953282) (lf 125357748953282)) (node (lf 9224444023324234301610) (lf 7453115184498247565320) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 14362001415) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1035927976698921014) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1053965466563592288) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 936831191771381782) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 1080947480969445400) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 8456339514) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868874) (lf 16845537300) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 130855037943876) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 963856087936237596) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 981894675969966152) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676933) (lf 1130525563669954602) (lf 15906676933) (lf 15906676933)) (lf 3277119)) (node (node (lf 11476983971) (lf 8265123224305089069100) (lf 11476983971) (lf 11476983971)) (node (lf 117661570236610) (lf 136353804124246) (lf 117661570236610) (lf 117661570236610)) (node (lf 69826438324303) (lf 104462731952136) (lf 69826438324303) (lf 69826438324303)) (lf 3506553))) (node (node (node (lf 13490069641) (lf 16644137080) (lf 13490069641) (lf 13490069641)) (node (lf 130304007577741) (lf 109963377180726) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670280) (lf 1080992561886003306) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 25233924214) (lf 114360215797796) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013707411) (lf 9150548914451132366872) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1026943867054456890) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451415) (lf 137998776336406) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293461) (lf 8781587032269226901566) (lf 3293461) (lf 3293461))) (node (node (lf 85231410240267290920763402) (lf 8634040082585348653084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819284142) (lf 13422805064) (lf 12819284142) (lf 12819284142)) (node (lf 16577847527) (lf 16443277380) (lf 16577847527) (lf 16577847527)) (lf 3391821)) (node (node (lf 12148121765) (lf 864790088797077556) (lf 12148121765) (lf 12148121765)) (node (lf 1646729) (lf 128658162139236) (lf 1646729) (lf 1646729)) (node (lf 1076488969238724782) (lf 765688908372852748) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1035911486507892760)))) (node (node (node (node (lf 1597573) (lf 12080734260) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 117659824472116) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173196812426) (lf 8486511197877514797142) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974899) (lf 90169885884436) (lf 974899) (lf 974899))) (node (node (lf 702640716170477700) (lf 94568200896536) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702695) (lf 8855419040162426601526) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631447) (lf 1103496267042521096) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884026638398) (lf 792726998811541546) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 99516339626131) (lf 8264916049926136627228) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578662) (lf 1080969471202000960) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321425) (lf 16845668388) (lf 15101321425) (lf 15101321425)) (lf 3260711)) (node (node (lf 846763051944411276) (lf 864785690750566444) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663171) (lf 15704342604) (lf 1663171) (lf 1663171)) (node (lf 61030076604459) (lf 1130534361507938372) (lf 61030076604459) (lf 61030076604459)) (lf 3359079))) (node (node (node (lf 2483200005) (lf 12885426183) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 1008905281033994292) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 8634112174264247173210) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 7453223278585886048278) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 10201022488) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 1026926274868150330) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691792317210438467608) (lf 1130514566540247052) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3318163) (lf 130853695766576) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181766) (lf 10469457948) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814629418) (lf 8486529200181396406336) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007363) (lf 134701315194918) (lf 15504007363) (lf 15504007363)) (lf 3424565)) (node (node (lf 105563586494608) (lf 11543347244) (lf 105563586494608) (lf 105563586494608)) (node (lf 125357547602052) (lf 123153758814284) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726117) (lf 82472499068936) (lf 15906726117) (lf 15906726117)) (lf 3457393))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 100064014319670) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 8634112179761805312100) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 111061009776666) (lf 7986798679) (lf 7986798679))) (node (node (lf 1450129) (lf 123155503644696) (lf 1450129) (lf 1450129)) (node (lf 12953460881) (lf 15301640250) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956382669815962) (lf 1130525562193559572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 13959364688) (lf 3260685) (lf 3260685))) (node (node (lf 1261056275853262868) (lf 1116978477548535836) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823350956079) (lf 1053952271081635912) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 126458200178882) (lf 126458467762266) (lf 126458200178882) (lf 126458200178882)) (node (lf 110621361574202983892762670) (lf 130851011411976) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3416479))) (node (node (node (lf 221195) (lf 1053962166686400519) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 981884780365316150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8855446076609906933904) (lf 1130480481410842632) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056427) (lf 7453340379872779288612) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 8486511163792654336024) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1053968763756265530) (lf 1482805) (lf 1482805)) (node (lf 105784551419033653416149022) (lf 1130494776270176282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 8781650089261079969866) (lf 3277079) (lf 3277079))) (node (node (lf 120407060603027) (lf 981870489130188828) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 963880279876485192) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 16846028880) (lf 1892581) (lf 1892581)) (lf 3342673)) (node (node (lf 15369412773) (lf 1080962874132086836) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 128658296356966) (lf 1663051) (lf 1663051)) (node (lf 202317723713584) (lf 107761535320076) (lf 202317723713584) (lf 202317723713584)) (lf 819740897712504839))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 864790092957876276) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 136355146301546) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194321) (lf 7231979437793722482700) (lf 16175194321) (lf 16175194321))) (node (node (lf 1400971) (lf 1035951068926492768) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (node (lf 12470404365078690807826) (lf 1130493675550572552) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105589) (lf 104464745218086) (lf 2105589) (lf 2105589))) (node (node (lf 29138736029715) (lf 1026904286380720152) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996995749) (lf 136347898544186) (lf 103915996995749) (lf 103915996995749)) (node (lf 123710025195727) (lf 1130507970409906202) (lf 123710025195727) (lf 123710025195727)) (lf 3195163)) (node (node (lf 1286173) (lf 1116978477951549468) (lf 1286173) (lf 1286173)) (node (lf 12953559217) (lf 1008916276150272072) (lf 12953559217) (lf 12953559217)) (node (lf 1892553) (lf 16443621486) (lf 1892553) (lf 1892553)) (lf 3211609))) (node (node (node (lf 1597587) (lf 864791188308672523) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 128654940913716) (lf 11208532105) (lf 11208532105)) (node (lf 5167996997) (lf 9150666042126304673878) (lf 5167996997) (lf 5167996997)) (node (lf 2023669) (lf 104463537258516) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 1026920779055136822) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 1130534357481406472) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952513) (lf 122057199960106) (lf 17248952513) (lf 17248952513))) (node (node (lf 702645114753925252) (lf 8264952078723155656732) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 100617327796375) (lf 125357211287616) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 134701180977188) (lf 6913040483) (lf 6913040483)) (lf 3244331)) (node (node (lf 6375596055) (lf 1053936877918699564) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715075) (lf 1008923970718318668) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407546245347) (lf 134704133767248) (lf 131407546245347) (lf 131407546245347)) (lf 3391851))) (node (node (node (lf 11074084997) (lf 1026930675532202056) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 864791188308705334) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 1053962168028708954) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 111060741341206) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 900803493458673688) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 109956263641146) (lf 11879702701) (lf 11879702701)) (node (lf 6107586635) (lf 1130485979774369812) (lf 6107586635) (lf 6107586635)) (node (lf 3547567) (lf 12751405118) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 864776898818342940) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 9150620994035402981440) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 16443064362) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 2617548835) (lf 123156845821996) (lf 2617548835) (lf 2617548835)) (node (lf 14430101705) (lf 136347898544204) (lf 14430101705) (lf 14430101705)) (node (lf 1080994218402152620) (lf 7674593206973476683784) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473779))) (node (node (node (lf 9740205143286557491204) (lf 15435874311) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 8412580088802280210486) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 1080989263351119972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 8191210137324945391642) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 1032250) (lf 3691421747) (lf 3691421747)) (node (lf 794653) (lf 1130496975025029142) (lf 794653) (lf 794653)) (node (lf 3244303) (lf 130856782774366) (lf 3244303) (lf 3244303))) (node (node (lf 10268876937) (lf 125354795368476) (lf 10268876937) (lf 10268876937)) (node (lf 96111964126363120197550110) (lf 119860189937736) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1612353545167495206) (lf 1130517867491098672) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3195205)) (node (node (lf 10773348923200854310916) (lf 1053936879261270060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852041) (lf 125359358771296) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411994831) (lf 7453160222693544607756) (lf 131407411994831) (lf 131407411994831)) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 11543863340) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 8486403092794760036404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 16644030584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177905) (lf 7674755338759085572108) (lf 16175177905) (lf 16175177905))) (node (node (lf 42334217805837) (lf 1117018061242564708) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1103478674856214536) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 11140792358) (lf 2007229) (lf 2007229))) (node (node (lf 29139004465157) (lf 1116976278928293912) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098981675319574692) (lf 8043681241621995257920) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123160269373646) (lf 137999044771866) (lf 123160269373646) (lf 123160269373646)) (lf 3178789)) (node (node (lf 1946329101) (lf 810742499382820908) (lf 1946329101) (lf 1946329101)) (node (lf 5033730115) (lf 1053952272424058952) (lf 5033730115) (lf 5033730115)) (node (lf 1876169) (lf 1130517868430622782) (lf 1876169) (lf 1876169)) (lf 3318163))) (node (node (node (lf 872488965) (lf 475143) (lf 872488965) (lf 872488965)) (node (lf 1368201) (lf 8043744285419708792884) (lf 1368201) (lf 1368201)) (node (lf 5436448781) (lf 8486511200076538052698) (lf 5436448781) (lf 5436448781)) (node (lf 2007219) (lf 9932832788) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 7896026202248525037592) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 1053942376819408950) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106505241) (lf 1130494775330652172) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 8781505956480817807402) (lf 3187075) (lf 3187075))) (node (node (lf 810733705035423876) (lf 7084369465202851627036) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1107989974220161190) (lf 136352327729216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6913024035) (lf 1130500274633703462) (lf 6913024035) (lf 6913024035)) (lf 3440941)) (node (node (lf 12953297041) (lf 8412580083304722071596) (lf 12953297041) (lf 12953297041)) (node (lf 11953940561512599404548) (lf 1053962166686400588) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407411765419) (lf 138004682096728) (lf 131407411765419) (lf 131407411765419)) (lf 3244399))) (node (node (node (lf 13221601413) (lf 119856096297036) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981860438154) (lf 981884780365168694) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040714443) (lf 8855473106447699329120) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 7453340372176197894166) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 9150485864056349065240) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 123151745384506) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 1130496974890811412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 114362363281476) (lf 3227913) (lf 3227913))) (node (node (lf 117659959230615) (lf 8265042150715703230492) (lf 117659959230615) (lf 117659959230615)) (node (lf 12684992669) (lf 1116998269160849472) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 1130514568553513002) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522875)) (node (node (lf 11476967587) (lf 131952938975276) (lf 11476967587) (lf 11476967587)) (node (lf 15503843523) (lf 126458199326806) (lf 15503843523) (lf 15503843523)) (node (lf 69826572574823) (lf 96766150443016) (lf 69826572574823) (lf 69826572574823)) (lf 3424633))) (node (node (node (lf 110511187370117) (lf 16107266160) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 9150449851752004452406) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353743) (lf 9150666050922397696102) (lf 132506252353743) (lf 132506252353743)) (node (lf 1117028512710705334) (lf 792723700276658212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5570256915) (lf 8412679151501408124952) (lf 5570256915) (lf 5570256915)) (node (lf 3959873587) (lf 1053962166686400570) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701915) (lf 1130507970141470742) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 8191264200311683235902) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 136349911810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886466742) (lf 128656283091016) (lf 12886466742) (lf 12886466742)) (node (lf 2023655) (lf 1130534360165761072) (lf 2023655) (lf 2023655)) (lf 3162443)) (node (node (lf 15369281699) (lf 8043600170231632674868) (lf 15369281699) (lf 15369281699)) (node (lf 13490495625) (lf 136354475212896) (lf 13490495625) (lf 13490495625)) (node (lf 8855513644349823500462) (lf 93467883945996) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 10201686040)))) (node (node (node (node (lf 1138821) (lf 94567329153068) (lf 1138821) (lf 1138821)) (node (lf 12282290339) (lf 1008905279020564532) (lf 12282290339) (lf 12282290339)) (node (lf 981897982089117834) (lf 8855419057754612645974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419117745) (lf 84672327663636) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 95118293082253) (lf 1117024658312331376) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 963870384271835190) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856315822162) (lf 1130507969201946632) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1720444884563640414) (lf 7674728331454972461094) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10182836931262867980292) (lf 774704902915325980) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098981675319459988) (lf 981890277923455040) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510338137) (lf 1130496975964553252) (lf 6510338137) (lf 6510338137)) (lf 3162407)) (node (node (lf 86322065875085) (lf 100067101294636) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 15033172044) (lf 13624713411) (lf 13624713411)) (node (lf 2040009) (lf 1130534361105285182) (lf 2040009) (lf 2040009)) (lf 3424613))) (node (node (node (lf 1409392645) (lf 128652189450298) (lf 1409392645) (lf 1409392645)) (node (lf 1450121) (lf 8265123228703135580212) (lf 1450121) (lf 1450121)) (node (lf 5436465227) (lf 8634103167064992415834) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 1071938082557329428) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 8855256894083166552088) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 105558217064506) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769369) (lf 16845471756) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 111062486171696) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 819740902544556060) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 8634058116775067467840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 1103489671985922086) (lf 15369789635) (lf 15369789635)) (lf 3309873)) (node (node (lf 15100747921) (lf 8043681230626878980140) (lf 15100747921) (lf 15100747921)) (node (lf 109964384813188) (lf 1026943867054456908) (lf 109964384813188) (lf 109964384813188)) (node (lf 9224435015574619766954) (lf 7674476113383164837896) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3375473))) (node (node (node (lf 7231862348606289805445) (lf 14362001419) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 1053942375476838454) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 9150666047623862812768) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 91269800181786) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187977) (lf 1116976278525280280) (lf 1187977) (lf 1187977)) (node (lf 106114751766673) (lf 14362001466) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126021967331868826) (lf 1130507970007253012) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 114362765934666) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 1026906483658948636) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956091) (lf 1008916274136842312) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676901) (lf 1130534359763107882) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 12013887651) (lf 8412697176895033917484) (lf 12013887651) (lf 12013887651)) (node (lf 126457663258818) (lf 14362329174) (lf 126457663258818) (lf 126457663258818)) (node (lf 69826438291535) (lf 111059801817096) (lf 69826438291535) (lf 69826438291535)) (lf 3539321))) (node (node (node (lf 13490135177) (lf 1032203) (lf 13490135177) (lf 13490135177)) (node (lf 103915460010125) (lf 8043681236124437119030) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322158224) (lf 1117021358905032810) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161176) (lf 11006574628) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 963853891597418520) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1053965465221333050) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451407) (lf 1130525562327777302) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 999903577189843006) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 8486484144393913319452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 8043744296414825070664) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 16443326538) (lf 16040911015) (lf 16040911015)) (lf 3178833)) (node (node (lf 11611185285) (lf 900818886352912436) (lf 11611185285) (lf 11611185285)) (node (lf 14027399365) (lf 131956697071716) (lf 14027399365) (lf 14027399365)) (node (lf 1974385) (lf 7453277316283856453644) (lf 1974385) (lf 1974385)) (lf 1053925885017407512)))) (node (node (node (node (lf 1204363) (lf 1116991672963498036) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 119858847760436) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 8855446079352376918102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 7010501419716539875348) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 7895981166252251250712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 981884782781349942) (lf 12819243183) (lf 12819243183)) (node (lf 14430134423) (lf 1130517864806744072) (lf 14430134423) (lf 14430134423)) (node (lf 17249018097) (lf 104465013653546) (lf 17249018097) (lf 17249018097))) (node (node (lf 99516339658901) (lf 6715425576528734748700) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512784544503578646) (lf 105561572606016) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248821471) (lf 1130507971080994852) (lf 17248821471) (lf 17248821471)) (lf 3309863)) (node (node (lf 2080595991) (lf 900814488306401324) (lf 2080595991) (lf 2080595991)) (node (lf 1728707) (lf 16107044940) (lf 1728707) (lf 1728707)) (node (lf 58830516477995) (lf 1130517869235929162) (lf 58830516477995) (lf 58830516477995)) (lf 3408231))) (node (node (node (lf 4630683653) (lf 12886040640) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 8855464075059188760628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 8855473103149164445786) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 91269531746326) (lf 1859795) (lf 1859795))) (node (node (lf 113261375783050) (lf 963853888912834584) (lf 113261375783050) (lf 113261375783050)) (node (lf 11216124835161333678124) (lf 1035933474257109050) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103972048137830297584074776) (lf 1130517865075179532) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326211) (lf 7231979457584931782704) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279781031942) (lf 1008892084880883740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 8634103152771341254720) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 137999850078246) (lf 15504007331) (lf 15504007331)) (lf 3473717)) (node (node (lf 123155772539024) (lf 981879282807177260) (lf 123155772539024) (lf 123155772539024)) (node (lf 125357748953220) (lf 125352782102604) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906726061) (lf 7453160220494521352200) (lf 15906726061) (lf 15906726061)) (lf 3482023))) (node (node (node (lf 1122313) (lf 15033171979) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 7379562420672666271798) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192781) (lf 8855473108646722584676) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 114359544709146) (lf 7986798647) (lf 7986798647))) (node (node (lf 1712273) (lf 125354526933016) (lf 1712273) (lf 1712273)) (node (lf 16174817457) (lf 15435874362) (lf 16174817457) (lf 16174817457)) (node (lf 794715) (lf 1130534358286712852) (lf 794715) (lf 794715)) (node (lf 3293453) (lf 122059750096976) (lf 3293453) (lf 3293453))) (node (node (lf 1261056275853262856) (lf 85770363306012) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823350956063) (lf 1080973869248512072) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029808365607) (lf 1103489672657010736) (lf 61029808365607) (lf 61029808365607)) (lf 3473729)) (node (node (lf 55528894275619) (lf 1026915281496997932) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 128657491050586) (lf 1646665) (lf 1646665)) (node (lf 132507192090855) (lf 7231979435594699227144) (lf 132507192090855) (lf 132507192090855)) (lf 3359103))) (node (node (node (lf 352267) (lf 1053962168901124186) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 1053942375476985910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898621072) (lf 1130484879457419272) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056411) (lf 7453367401470543560740) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 8855446045267516456984) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1117019159478976570) (lf 29140480991253) (lf 29140480991253)) (node (lf 105785658228184424664121374) (lf 1130496975293464602) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 999913472794493008) (lf 3293463) (lf 3293463))) (node (node (lf 85772310036618) (lf 8412724189696705167388) (lf 85772310036618) (lf 85772310036618)) (node (lf 21475369008) (lf 8265123239698251857992) (lf 21475369008) (lf 21475369008)) (node (lf 16712081639) (lf 2007128) (lf 16712081639) (lf 16712081639)) (lf 3195219)) (node (node (lf 15369281669) (lf 98964502691892) (lf 15369281669) (lf 15369281669)) (node (lf 50033081294923) (lf 131956831289446) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792661942320) (lf 111060070252556) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 85765799510023))))) (node (node (node (node (node (lf 548869) (lf 85770362912779) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 900818886621462580) (lf 56628540137507) (lf 56628540137507)) (node (lf 99739700883462732043010058) (lf 15704506474) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 7453340366678639755276) (lf 16175194289) (lf 16175194289))) (node (node (lf 1663115) (lf 1080987065200279648) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1103473177297993736) (lf 14698602707) (lf 14698602707)) (node (lf 2105581) (lf 107763280150566) (lf 2105581) (lf 2105581))) (node (node (lf 29139004465171) (lf 8634112137980363456536) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996995733) (lf 900825483691229248) (lf 103915996995733) (lf 103915996995733)) (node (lf 123710025162959) (lf 1130511268944838682) (lf 123710025162959) (lf 123710025162959)) (lf 3244315)) (node (node (lf 15944730714125) (lf 7379508371979579588652) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559281) (lf 1026930674659786824) (lf 17248559281) (lf 17248559281)) (node (lf 16175112393) (lf 16846274670) (lf 16175112393) (lf 16175112393)) (lf 3277145))) (node (node (node (lf 1597603) (lf 12214951990) (lf 1597603) (lf 1597603)) (node (lf 1368229) (lf 131953475846196) (lf 1368229) (lf 1368229)) (node (lf 42336231399437) (lf 1080981566769725526) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 107762072190996) (lf 2056437) (lf 2056437))) (node (node (lf 385041) (lf 819738698957897752) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 8855473083357955145782) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 1130485979237498892) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248821441) (lf 130853293113386) (lf 17248821441) (lf 17248821441))) (node (node (lf 810733705035423890) (lf 8412526031313100505116) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 105015642742935) (lf 126456722931776) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 1130525563267301412) (lf 7181475939) (lf 7181475939)) (lf 3260715)) (node (node (lf 6375858207) (lf 94566456180780) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 1053959967663112268) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407546245291) (lf 1130525566220091472) (lf 131407546245291) (lf 131407546245291)) (lf 3441003))) (node (node (node (lf 13221568645) (lf 1053952273296474184) (lf 13221568645) (lf 13221568645)) (node (lf 129204361715875) (lf 900819985864540214) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040730831) (lf 1080983765792981082) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 114359276273686) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 109961363914776) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 13422362682) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586587) (lf 1130488178797658132) (lf 6107586587) (lf 6107586587)) (node (lf 3383707) (lf 122058542137406) (lf 3383707) (lf 3383707))) (node (node (lf 100065759912082) (lf 900805692481929244) (lf 100065759912082) (lf 100065759912082)) (node (lf 12953559197) (lf 1035933475868033088) (lf 12953559197) (lf 12953559197)) (node (lf 55531981545509) (lf 16845717546) (lf 55531981545509) (lf 55531981545509)) (lf 3359035)) (node (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 15503843529) (lf 119861129461846) (lf 15503843529) (lf 15503843529)) (node (lf 1957999) (lf 747672310840082440) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 9740205143287027277830) (lf 15435874315) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577771) (lf 8486367065097252634678) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461298454544) (lf 8855491124144743727206) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 91270471270436) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 10201579544) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 1035945568885194810) (lf 3959857203) (lf 3959857203)) (node (lf 630813) (lf 1130500273559961622) (lf 630813) (lf 630813)) (node (lf 3260687) (lf 7453367415764194721854) (lf 3260687) (lf 3260687))) (node (node (lf 84122707067016) (lf 126454307012636) (lf 84122707067016) (lf 84122707067016)) (node (lf 96114251522628260181950494) (lf 123158724870216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1892579) (lf 134701986283568) (lf 1892579) (lf 1892579)) (lf 3293509)) (node (node (lf 10773348927598900822020) (lf 1080958477025542188) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1477229061658451976) (lf 126458870415456) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 131407411994799) (lf 7453223273088327909388) (lf 131407411994799) (lf 131407411994799)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 1035922481624170540) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 900818889976905780) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416439491) (lf 8412697199984778100822) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507057660081) (lf 8781559983183671934988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 80999653353768227677749252) (lf 1053968763756265479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1130500272620437512) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 122056931524646) (lf 1941693) (lf 1941693))) (node (node (lf 83417800140907063963435012) (lf 6715389547731715719196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675319574676) (lf 8265042170506912530496) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123160269340878) (lf 1130525562596212762) (lf 123160269340878) (lf 123160269340878)) (lf 3195173)) (node (node (lf 10537361557) (lf 819749694074175532) (lf 10537361557) (lf 10537361557)) (node (lf 5570601027) (lf 9150666034429723279432) (lf 5570601027) (lf 5570601027)) (node (lf 16712081609) (lf 138001460691006) (lf 16712081609) (lf 16712081609)) (lf 3342687))) (node (node (node (lf 1409359877) (lf 475147) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 8265105214304626065460) (lf 11879620745) (lf 11879620745)) (node (lf 5167947789) (lf 8634085152666482901082) (lf 5167947789) (lf 5167947789)) (node (lf 2056439) (lf 130851816718356) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 8412535036313332006936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 9150666024534118629430) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 1130496974353940492) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 882798991359115306) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 12885934144) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7181459523) (lf 16443031590) (lf 7181459523) (lf 7181459523)) (lf 3178801)) (node (node (lf 15100780689) (lf 864785694911365164) (lf 15100780689) (lf 15100780689)) (node (lf 125907571876035) (lf 1080983764853276748) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444023324234498250) (lf 1130534363252768862) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 136348770959436) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 1008906378532044854) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1827023) (lf 1035951068054077536) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 8191210135125922136086) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187981) (lf 900803496814116888) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 128649974612026) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066955) (lf 1130500273425743892) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 13154058308) (lf 3260681) (lf 3260681))) (node (node (lf 117659959222418) (lf 8633977032190565351452) (lf 117659959222418) (lf 117659959222418)) (node (lf 864795044384964764) (lf 13422395464) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 195719848296484) (lf 1130517867088445482) (lf 195719848296484) (lf 195719848296484)) (lf 3211583)) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 15503909059) (lf 128657222615126) (lf 15503909059) (lf 15503909059)) (node (lf 69826438324327) (lf 7231916385199915925512) (lf 69826438324327) (lf 69826438324327)) (lf 3449251))) (node (node (node (lf 13490004101) (lf 16643981319) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 864791192469504054) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 1117019159881777254) (lf 132506252353737) (lf 132506252353737)) (node (lf 2039929) (lf 104464611000356) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 8634040080386325397528) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 1080983764853276730) (lf 12282405043) (lf 12282405043)) (node (lf 69825498701911) (lf 1130514567211335702) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 8781560010671462629438) (lf 3227925) (lf 3227925))) (node (node (lf 32437673615379) (lf 10470015004) (lf 32437673615379) (lf 32437673615379)) (node (lf 12886466734) (lf 131954818023496) (lf 12886466734) (lf 12886466734)) (node (lf 1892519) (lf 16443228222) (lf 1892519) (lf 1892519)) (lf 3195211)) (node (node (lf 99517413499043) (lf 8412535051706494795828) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712329) (lf 15033417824) (lf 1712329) (lf 1712329)) (node (lf 1080995317913600174) (lf 7453250294686092181516) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 981868290979348504)))) (node (node (node (node (lf 1204357) (lf 900818886352863239) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1026919677798481972) (lf 15503515811) (lf 15503515811)) (node (lf 1053955576127045770) (lf 9150566962934502342742) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9445818464107209818288) (lf 6272631656766815633428) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 95118293049477) (lf 136348771008632) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 8412697182392592056374) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 1103489669972656136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 882796792335859750) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10182836931263069331460) (lf 94568469331996) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1499191) (lf 1008911876090331200) (lf 1499191) (lf 1499191)) (node (lf 6510338129) (lf 1130500274499485732) (lf 6510338129) (lf 6510338129)) (lf 3211559)) (node (node (lf 10537312397) (lf 8633895976193365557292) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 15301640268) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664420122824) (lf 1103496271069052996) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3457381))) (node (node (node (lf 2483134469) (lf 136348770959418) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 9150566944242804670516) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 8855464095949909688410) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 7010456384819777716246) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 819738703521300504) (lf 1433739) (lf 1433739)) (node (lf 62125695672337) (lf 12885426234) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426767385) (lf 1130507969470382092) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 114361021104176) (lf 3260675) (lf 3260675))) (node (node (lf 84023517438318590189256710) (lf 900805692213379100) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 981890280339488832) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603)) (lf 3375413)) (node (node (lf 15101075609) (lf 8265042159511796252716) (lf 15101075609) (lf 15101075609)) (node (lf 1026930679425286276) (lf 1053965465221333068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444022773874507946) (lf 81372987424776) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3408241))) (node (node (node (lf 73735) (lf 14362435670) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 1080963973643714614) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 1080987064327864416) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800663) (lf 93468823470106) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 14630469690) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331803290) (lf 1130514567077117972) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195149) (lf 13556711498) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 1035913683047907356) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 1026930672914759752) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369543845) (lf 16443113520) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 15235113123) (lf 8486484153190006341676) (lf 15235113123) (lf 15235113123)) (node (lf 126458200129730) (lf 123159932829786) (lf 126458200129730) (lf 126458200129730)) (node (lf 110620845065368920025317422) (lf 114358336749576) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3187075))) (node (node (node (lf 900803498022609028) (lf 1138814) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 6936768500368374268044) (lf 900819989488533558) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080978823360086160) (lf 1117024657439916144) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 25233924184) (lf 130852890460196) (lf 25233924184) (lf 25233924184))) (node (node (lf 10403111059) (lf 8265123213309972791320) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1035953265466703930) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451359) (lf 1130534358420930582) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211543) (lf 1071961172301512766) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897477251082) (lf 8855419025868775440412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 8265105225299742343240) (lf 175926223028272) (lf 175926223028272)) (node (lf 16175128805) (lf 16845979722) (lf 16175128805) (lf 16175128805)) (lf 3211601)) (node (node (lf 15369347237) (lf 12080070708) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 136354743648356) (lf 13490495625) (lf 13490495625)) (node (lf 62129856716849) (lf 792710506137124876) (lf 62129856716849) (lf 62129856716849)) (lf 1080947482781679640)))) (node (node (node (node (lf 1335435) (lf 100059450884103) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 123157382692916) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 9150593984532266614870) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 91269397528596) (lf 811059) (lf 811059))) (node (node (lf 774704907479523466) (lf 8412490000317058220056) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040468655) (lf 8634085132875273601078) (lf 16040468655) (lf 16040468655)) (node (lf 14967038103) (lf 134699301928968) (lf 14967038103) (lf 14967038103)) (node (lf 17249018081) (lf 111062083518506) (lf 17249018081) (lf 17249018081))) (node (node (lf 99516071190661) (lf 7379508363183486566428) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512780695877238806) (lf 117660629778496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17248821457) (lf 1103489671851704356) (lf 17248821457) (lf 17248821457)) (lf 3326247)) (node (node (lf 4228112411) (lf 11543199788) (lf 4228112411) (lf 4228112411)) (node (lf 1859779) (lf 16643981388) (lf 1859779) (lf 1859779)) (node (lf 1630363545429098570) (lf 138002265997386) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424615))) (node (node (node (lf 4630814725) (lf 1035933474257108999) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1026919679543509044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1035947769519194202) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 8191120063133374562326) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 83571339903000) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 1053947873035026490) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 134699570364428) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 107764890763326) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834835) (lf 864776895462899740) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814563866) (lf 8855464081656258527296) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15772442819) (lf 1130525563401519142) (lf 15772442819) (lf 15772442819)) (lf 3522869)) (node (node (lf 123158188490896) (lf 1008900880974053420) (lf 123158188490896) (lf 123158188490896)) (node (lf 13893181635) (lf 1117021358502264908) (lf 13893181635) (lf 13893181635)) (node (lf 16175177957) (lf 675614716802023432) (lf 16175177957) (lf 16175177957)) (lf 3539313))) (node (node (node (lf 9739988966106397196292) (lf 15033524320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510458380) (lf 864791189114060854) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 1035953267077333092) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 10335485978) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 126454038577176) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 15704342586) (lf 16174686353) (lf 16174686353)) (node (lf 745549) (lf 1130488178931875862) (lf 745549) (lf 745549)) (node (lf 3326221) (lf 130855843250256) (lf 3326221) (lf 3326221))) (node (node (lf 10268893333) (lf 117658213859356) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 1117002666804346952) (lf 34638576148527) (lf 34638576148527)) (node (lf 65428391780391) (lf 1130511270421233712) (lf 65428391780391) (lf 65428391780391)) (lf 3522881)) (node (node (lf 55528894341157) (lf 8634112148975479734316) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 131956025983066) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090831) (lf 855758701897170952) (lf 132507192090831) (lf 132507192090831)) (lf 3383707))) (node (node (node (lf 614411) (lf 1117012563684425818) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 1116992771199696950) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 93469628776486) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 9150593950447406153752) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 126452293746746) (lf 169328347856932) (lf 169328347856932)) (node (lf 105785658228184424395685918) (lf 1130500273828397082) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326231)) (node (node (lf 119857237680266) (lf 9150593952646429409308) (lf 119857237680266) (lf 119857237680266)) (node (lf 12953575613) (lf 981894678385999944) (lf 12953575613) (lf 12953575613)) (node (lf 16175128777) (lf 2056280) (lf 16175128777) (lf 16175128777)) (lf 3277139)) (node (node (lf 125906229502117) (lf 7379562419573154644020) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829174317131) (lf 136354877866086) (lf 58829174317131) (lf 58829174317131)) (node (lf 202317723467824) (lf 114358605185036) (lf 202317723467824) (lf 202317723467824)) (lf 85765799510027))))) (node (node (node (node (node (lf 286727) (lf 11543085063) (lf 286727) (lf 286727)) (node (lf 56628540203047) (lf 109963242962996) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507191877809) (lf 7453367388276404027404) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1155085) (lf 123154631475296) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1130494775062216712) (lf 14430134467) (lf 14430134467)) (node (lf 2105533) (lf 111061815083046) (lf 2105533) (lf 2105533))) (node (node (lf 29139004497941) (lf 9150620972045170425880) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 109964048269376) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245099727) (lf 1130514567479771162) (lf 122610245099727) (lf 122610245099727)) (lf 3277083)) (node (node (lf 1946378261) (lf 98967589650476) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620231151792) (lf 8634112164368642523208) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1974501) (lf 1130511271360757822) (lf 1974501) (lf 1974501)) (lf 3211615))) (node (node (node (lf 873787397950750852) (lf 1116992772475125814) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879637129) (lf 136351522422836) (lf 11879637129) (lf 11879637129)) (node (lf 5436448837) (lf 1117010363788755030) (lf 5436448837) (lf 5436448837)) (node (lf 2007267) (lf 111060607123476) (lf 2007267) (lf 2007267))) (node (node (lf 253963) (lf 7084369463003828371480) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 1035927978309894198) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 1130488178260787212) (lf 53332287348761) (lf 53332287348761)) (node (lf 1157561459784024256) (lf 7231979454286396899370) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 810731505810817156) (lf 9150395794262824747036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322647) (lf 128655746220096) (lf 135802505322647) (lf 135802505322647)) (node (lf 6778806339) (lf 1130534359360454692) (lf 6778806339) (lf 6778806339)) (lf 3309867)) (node (node (lf 12953297049) (lf 7379562415175108132908) (lf 12953297049) (lf 12953297049)) (node (lf 55530505183301) (lf 1026940568519524428) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307900334283) (lf 1130534362313244752) (lf 130307900334283) (lf 130307900334283)) (lf 3457387))) (node (node (node (lf 10000375941) (lf 622599) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 100060658876470) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 1117012562812010586) (lf 1695947) (lf 1695947)) (node (lf 2007221) (lf 10067050518) (lf 2007221) (lf 2007221))) (node (node (lf 5435957257) (lf 7896107267041817853976) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 1008916274136809530) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107521051) (lf 1103472078591655956) (lf 6107521051) (lf 6107521051)) (node (lf 3178761) (lf 130854635290686) (lf 3178761) (lf 3178761))) (node (node (lf 117657945956498) (lf 109961632350236) (lf 117657945956498) (lf 117657945956498)) (node (lf 12685058221) (lf 1053947874377547840) (lf 12685058221) (lf 12685058221)) (node (lf 195719848542276) (lf 1130507971483648042) (lf 195719848542276) (lf 195719848542276)) (lf 3391803)) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 15503909065) (lf 123159664394326) (lf 15503909065) (lf 15503909065)) (node (lf 62129856929895) (lf 7231889363602151653384) (lf 62129856929895) (lf 62129856929895)) (lf 3375481))) (node (node (node (lf 9731907717) (lf 15704612970) (lf 9731907717) (lf 9731907717)) (node (lf 103915460059301) (lf 8633941017687197483062) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573321) (lf 9150639029324633423974) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 93469494558756) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 8043744270026546003992) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 1026940568519524410) (lf 3557187619) (lf 3557187619)) (node (lf 1826911) (lf 16442900502) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 882809986475393086) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 128653330300956) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 125357748158536) (lf 106115691372719) (lf 106115691372719)) (node (lf 1958119) (lf 138000521166896) (lf 1958119) (lf 1958119)) (lf 3342661)) (node (node (lf 11611185315) (lf 7379517383576880857140) (lf 11611185315) (lf 11611185315)) (node (lf 14027399365) (lf 128657893703776) (lf 14027399365) (lf 14027399365)) (node (lf 1080995317913796814) (lf 738667310608580620) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 10200743943)))) (node (node (node (node (lf 548899) (lf 1053936880133685292) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 12080218164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 8486484176279750525014) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952529) (lf 82473304375316) (lf 17248952529) (lf 17248952529))) (node (node (lf 81000833945388945089052676) (lf 1080992560946429959) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 16442785800) (lf 1761367) (lf 1761367)) (node (lf 1153058959936815292) (lf 130853024677926) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10182728842672787832836) (lf 774704901707366428) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098977826827436180) (lf 900825487046672448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610177982670) (lf 1130534358689366042) (lf 122610177982670) (lf 122610177982670)) (lf 3260709)) (node (node (lf 10537361549) (lf 7084369473998944649260) (lf 10537361549) (lf 10537361549)) (node (lf 5570650179) (lf 14362001484) (lf 5570650179) (lf 5570650179)) (node (lf 2040049) (lf 1130525565012131902) (lf 2040049) (lf 2040049)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 1138746) (lf 2483101701) (lf 2483101701)) (node (lf 1450149) (lf 8412679166894570913844) (lf 1450149) (lf 1450149)) (node (lf 12248998395249496195084) (lf 8855446081551400173658) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023651) (lf 7453340371076686266388) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 8486322012608304431128) (lf 1187979) (lf 1187979)) (node (lf 62125695688749) (lf 1080963974583681078) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769417) (lf 1130500272888872972) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 104465416306736) (lf 3219847) (lf 3219847))) (node (node (lf 30238247673875) (lf 100066027552796) (lf 30238247673875) (lf 30238247673875)) (node (lf 1107986125593821334) (lf 8634040102376557953088) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15504023779) (lf 16845684774) (lf 15504023779) (lf 15504023779)) (lf 3211569)) (node (node (lf 15101075613) (lf 900814488574951468) (lf 15101075613) (lf 15101075613)) (node (lf 125907571875973) (lf 1117012562409111628) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224444023324234498218) (lf 7231754255613330292744) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 8456339467) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 1026920777309962294) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1958095) (lf 8855491120846208843872) (lf 1958095) (lf 1958095)) (node (lf 8121147479) (lf 882787996242837526) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 10201169944) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 131948912148538) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 16442884116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 122058944790596) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 10469605404) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 963880277192048712) (lf 1564735) (lf 1564735)) (node (lf 15369789637) (lf 138000118513706) (lf 15369789637) (lf 15369789637)) (lf 3244351)) (node (node (lf 15235063971) (lf 11543756844) (lf 15235063971) (lf 15235063971)) (node (lf 15503909071) (lf 131955757547606) (lf 15503909071) (lf 15503909071)) (node (lf 61030076833839) (lf 7674638242969750470664) (lf 61030076833839) (lf 61030076833839)) (lf 3473785))) (node (node (node (lf 10268844169) (lf 16643981323) (lf 10268844169) (lf 10268844169)) (node (lf 103915728511117) (lf 900819986133090358) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085524113) (lf 9150666053121420951658) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161176) (lf 111061680865316) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403094675) (lf 8855401009271242670104) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 119855223881786) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701855) (lf 1130517865746268182) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277077) (lf 936853182003937342) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 8043744272225569259548) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550638) (lf 136352864600136) (lf 105565935550638) (lf 105565935550638)) (node (lf 16040911075) (lf 16845881406) (lf 16040911075) (lf 16040911075)) (lf 3244363)) (node (node (lf 125906229436579) (lf 819754096684089396) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399305) (lf 126459138850916) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317645164718) (lf 7674611223571009454092) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026904287253135384)))) (node (node (node (node (lf 1335429) (lf 12080021515) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 98964502839348) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173398212746) (lf 8412724221582542372950) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 974947) (lf 6493992585651732906004) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 85772107743256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8634058111277509328950) (lf 11879702699) (lf 11879702699)) (node (lf 14967038163) (lf 1130514566271811592) (lf 14967038163) (lf 14967038163)) (node (lf 1720444884563509310) (lf 936839987864404006) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516071190675) (lf 8043555121041219354652) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 1035933474257207360) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018385) (lf 16443015204) (lf 53332690018385) (lf 53332690018385)) (lf 3227943)) (node (node (lf 12684861581) (lf 819749698637578284) (lf 12684861581) (lf 12684861581)) (node (lf 15235326147) (lf 15435874380) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 134703328460868) (lf 1925227) (lf 1925227)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 105558217064459) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 981883683269722164) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1026940570264436826) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 8191048005539336503318) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 864774695634288664) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 981890277923356730) (lf 62126769446929) (lf 62126769446929)) (node (lf 12691900407449987498056) (lf 1103489670241091596) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293443) (lf 11811881008) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546404981246148614) (lf 85767007715356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 32439015923739) (lf 8634085138372831739968) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772475619) (lf 1130517866820010022) (lf 15772475619) (lf 15772475619)) (lf 3391797)) (node (node (lf 15101075601) (lf 900814491930394668) (lf 15101075601) (lf 15101075601)) (node (lf 1026930679425286276) (lf 1117015860944044108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177963) (lf 7453151213295266594824) (lf 16175177963) (lf 16175177963)) (lf 3441009))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1116992771199549494) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1117015861346893920) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 7453250302382673575962) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 119856968712216) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 15033172026) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126020317460381850) (lf 1130517865612050452) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244301) (lf 122059347443786) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 1080949679992700956) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956087) (lf 1035937872303718472) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074083391570215076) (lf 16845766704) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408193)) (node (node (lf 8338730055520019054755) (lf 8634058105779951190060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200178888) (lf 125358956118106) (lf 126458200178888) (lf 126458200178888)) (node (lf 110621361578709332299202606) (lf 9127526408) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3219847))) (node (node (node (lf 106507) (lf 1008926172627337306) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 12214435894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898670224) (lf 1103458883646619656) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140754200477940) (lf 7231979450987862016036) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013723795) (lf 981868290106933272) (lf 12013723795) (lf 12013723795)) (node (lf 819754100241744018) (lf 125352782102586) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825364418591) (lf 1130493676758532122) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227927) (lf 8781587038866296668234) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 9150566931048665137180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369022) (lf 9150548940839411433544) (lf 21475369022) (lf 21475369022)) (node (lf 16711999717) (lf 16443375696) (lf 16711999717) (lf 16711999717)) (lf 3244369)) (node (node (lf 12148056197) (lf 1035926877187293236) (lf 12148056197) (lf 12148056197)) (node (lf 14027399305) (lf 15301853284) (lf 14027399305) (lf 14027399305)) (node (lf 202317723713616) (lf 104463000387596) (lf 202317723713616) (lf 202317723713616)) (lf 83572212875288)))) (node (node (node (node (lf 1597579) (lf 100064886734902) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652258) (lf 125356405981236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436448843) (lf 1026938371241181270) (lf 5436448843) (lf 5436448843)) (node (lf 679987) (lf 93468420816916) (lf 679987) (lf 679987))) (node (node (lf 774704907278172292) (lf 9150359763266782461976) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745452199) (lf 1008906380545622070) (lf 11745452199) (lf 11745452199)) (node (lf 16577650839) (lf 137997836812296) (lf 16577650839) (lf 16577650839)) (node (lf 17249018049) (lf 114360618450986) (lf 17249018049) (lf 17249018049))) (node (node (lf 99516339626117) (lf 810733699934355484) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841255) (lf 119859653066816) (lf 105015642841255) (lf 105015642841255)) (node (lf 140752589668560) (lf 1130514568150859812) (lf 140752589668560) (lf 140752589668560)) (lf 3162411)) (node (node (lf 6375596059) (lf 1008900880973905964) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1032268) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 1130525565817438282) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457383))) (node (node (node (lf 9463472261) (lf 1116998270033264704) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 1035926878798266420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 8855491117547673960538) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 104463671476246) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 105563317338136) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 1116998268757737530) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376087627) (lf 1130525561656688652) (lf 6376087627) (lf 6376087627)) (node (lf 3482023) (lf 111063425695806) (lf 3482023) (lf 3482023))) (node (node (lf 118207768879251) (lf 105563585773596) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414162721943142426) (lf 1026926276613275712) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442787) (lf 1130534359494672422) (lf 15772442787) (lf 15772442787)) (lf 3359031)) (node (node (lf 123158188458128) (lf 117659287601196) (lf 123158188458128) (lf 123158188458128)) (node (lf 14430052547) (lf 1117024657037197388) (lf 14430052547) (lf 14430052547)) (node (lf 16175177901) (lf 91268592222216) (lf 16175177901) (lf 16175177901)) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 15301640203) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351104630041640972) (lf 105565330604086) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843385361) (lf 8855491123045232099428) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130791) (lf 122056126218266) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 128653061865496) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 16107044922) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745501) (lf 1130493676490096662) (lf 745501) (lf 745501)) (node (lf 3162383) (lf 14898937944) (lf 3162383) (lf 3162383))) (node (node (lf 84122774184073) (lf 119857237147676) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705591) (lf 109959619117128) (lf 69823216705591) (lf 69823216705591)) (node (lf 1612353545167495266) (lf 1130514568956166192) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3547567)) (node (node (lf 55528894275589) (lf 8855473077860397006892) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 136354072559706) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090799) (lf 7453367386077380771848) (lf 132507192090799) (lf 132507192090799)) (lf 3408255))) (node (node (node (lf 1155211) (lf 119856096591962) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 100064014467126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151171) (lf 1130488177992351752) (lf 5839151171) (lf 5839151171)) (node (lf 2056429) (lf 8781415882289246978086) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 1008889887871205400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 1080992560946430010) (lf 169328347856916) (lf 169328347856916)) (node (lf 105785658223678075989245982) (lf 16442933274) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490073)) (node (node (lf 981870491076804746) (lf 1008892086894460956) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953575601) (lf 8486511190180933402696) (lf 12953575601) (lf 12953575601)) (node (lf 1974503) (lf 16443490398) (lf 1974503) (lf 1974503)) (lf 3342675)) (node (node (lf 125906229436549) (lf 105565196386356) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 15436071014) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194349) (lf 9395961868) (lf 16175194349) (lf 16175194349)) (lf 864776894657298439))))))
set_option maxRecDepth 524288 in
private def p31975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x367c0cf81c7087a3f6c05e80c9018a03046cd8c97201a32e2277c07b1fee19e433d8f571f3a0a24128825304aa22342f985f505660ad42778d071a6a367c0cf8059201e10f47d244f59fd61c5a277c67b0cf216644f084ef00b240a443c44ef887616644f0807b0cf619e480b807f09de1acc38b900f1a6e33e468880d10882132402483ed08f230e459944ef80fe19ec33c86e30f5602b42ec819f09de13d467b8d09185a2ccc02480d1187306bc04b49e1997e34946d2807f0092026e068809a911b3fdc7ce828913c210ec2cc85d50f561acc38b888d1a7a223e02c900e911b19ec33c888f0afe22348158c38911f19ec33c888f187e40ae8079029899233e24f0c25504a6094403d8ff70cf219ec7ab8f9d051232e46838d351a3e367c02c900f009210f40cf87150e2e1abc35987030dc61eac05685d5019208e46cd807f0cf219ec7ab8f9d1a0e0344220809713c2060c6cf819f02e2038c7c98cd4a04f012404d5025810a105a80bc07b1956329c65f9017201d408e36f87d50da5404e33c80830542092c8098fcaa03b032c80e50218182096415e501f80fe00fc04b501ba03640760b08074a0371a0401f804103314066042843f082d401e21f9006a02f1c5c0cf86b3202b1b8c056501380fe19e4150824b04d208d2808c713201f071c105500d807e05847da500b87c2359a804c2510135401e03f867b0cf2105a802c59107a5400e1f88074a00300841274fff835e142a7fecf571abd3e760408f9c9fef11344f0c67b13bf127428747339b0a0a943998fcb1ffa400c1b68371064a086c6ab837301460a3c03d867b1966095480082b90e5a1cbc35586af0e3e1b544ef8f1f01b63fa405d8fc5031a10fc0c1808d000600cc11e859919a9277e33f867d0c2a277c2fa8cef033608946848d211f8a060c7fb49df8cf2277c7ff89e0a00736147fe87331f963ec4152836d06e20c9410d8d5719660dcc33d8255000e10c421b843d200202ec06d81b70a163692800c6791026203c2e6880c9fff17344f2400780f6095406080069ffb1ccc7e58fb11a893fee7ab8d069ff3017400081329fef030401a8ff5811a0ae436a8ff38fae1cba7f8c085087e02ea7d7cfaf01593fbe3e286f69fdb1bdc7f5c7c50dc53ebe3728f4502651cce1128fae8d731ae43994fe99fd234340d18cdc9fd3066c0cf8cf2800f0a2433d867905723e6c396800700ae1aac671871f1eae08f42cc8cec9fcf01e403d8cfa9fbf01fc04d4faf854a01fc7ef8d850d0219fc13b836d06e20dcc19280cd01763f4c7f38d4519d2355c680828f033601e4218807f00ae3e6c0628faf19213f9e6ab8fe71a313e4e03f81951f253f9e1298d449fcb1f543794fe380ba3e560568f950d8d3f863d687069fbf19e40e8824e9fbb0c541b98fd09fb70a1402c80ad1f361b8c1b986b306d61c5c18a82089fb301fc04c4fd7833604ca7eac2a5065d3f4e0c78fc49fa30ae47a882089f9f1f543894fcd8fae1c0a7e5c6810cfe19e413d827f01060a840e5824e9f931f5c3704fc785360dfc1b64fc58cf63f0e040817c9f831aac363805c9f7f03b40a24fbd8df21eb438c4fbb826601747dcc6f30faa1b1a7dbc7d70dd53ed61f780749f671f743df4fb18cf23e8e0418fa29f5f00fc04d4fad9e3e369a7d5c6fb038e08247d4c6b90e353e3e33d86791f1d3e9e3ef87a38fb21e8a7d2c71b015a1ae43734f9d8cf63e727d1c2a104953e8678f8dac9f3f071c1044f9d81ea06027cdc2b91f3302b47cbc72d1f2b1f5436f4f93808e025a7c8c67b0cf210e47c7cf571b413e3605883708f731f8c2fc86bf8d7e1ee2362c64b0d8a1a527c5c1f91ea93e2633d8f87810206027c2c44d0a1d3c3e3258f0e8e87113428f46c38d861d0a7b4cf690e893e0e7b786c58d8a1f6a7c0c141065d3dfe326866e9efb192c34b4f659eca1d127bdc7c90e6f1f6439b4f798c8e3de2362c6c50f8e19ca7bcc2ed06193dde3318f758c861a7c33b4f738c9619ca7b8c6c50ea93dbe32b86969edb1b143aa83769ed70ddc18d87550e7f1f7439f4f698fba1cd27b3c2e305fd1bfe098831a8d831b0437f4f658fba1f1a35ec6bd0e820c6a3c0c7dd0f011ce63e687389ec700840118540892b1974253813109293d8615082469ebf1a4c2fb847b8fb61f743d9447188e202cc23d4f5d802a008c1d94f5b8106072c150824884cf072c13382469eb30c1c07881209e4f0e647934f57810a111c1cc841a9eab191c1a0830a9ea7057407681209ea31c4c7a7c7d50e593d361a1868e9e9702cc0dd4f4987a619941e84f4781a6058c03a4f458f5a1be27a1c3d30aca15ac3204f41816e009a0e7c1cd039e190279fc665088e0f4a79ec44707a13cee069816103713ce622880ba9e6f18bc31d84a09e6b034c0b081ba9e670574798c0ed02453cbe28c844308f13cb633c8b009e57036416f4f29853a17ba793c085088e104a28ec51d0d1d3c9664b84c919413c7604283931e393c8e22083e71e430e441e94f1f8a32110c2854f1d887e104a78dc1ff03de009a78cc651096619ca78bc3450d1d3c560e882469e2719c42a48f118f921e463ec879088df119c23780ba9e1f19c434a8f0d8f8e3c2e3ee87da9e132fa42528bce9e0f19443394f05856617f2781c2eb06a20ce2780c1d1053e087a77fc2b304b53bf622c845d176d) (ReplayFast.packedGroup 6 0x2bfe0be8aff206e33f257fc6390c5a3e7482a902f065d05f60be8fc715fe18e43168c511a063604166904d155536066288d0315fe18e4316867913c60d7c8268994955719e4555835106be2d1a555c67915560d4c5334d1586ea3dc43a24c519f3a2bfc31c862d0cf20cb462882cd13c634544ca4c518c7218b41968aff0cf231445338b471a2b0d7c6b74c518c7218b41968aff0cf235bc1a9835115552bfe31c862d0cf23cb44d182cd157a3f1c6808f9d065a41720bec17d1f8e34520becd1518a205f46804af386ae294a419c221065505f679686390c5a19e47ce832d14a605f48228abc82fb19e4419867b15d63cb416482db05b22bfc0be80bb035e2bcc2758d81088635e422d8acc9a2b314468a905f1a0141867bd82fca0bf3e7479686810c7218b433e8679070e0cb455e905d94a641161ab8d6ea0870afc2f985e69a2b34041288fb12086355a628c2510c7218b46288fb11a023e7482a9043065e08a48228d4104ae089468a505b8caa13b434b4c5198a235ba82cc2e505f9415e6c4843b1b25414e040867920a541568238370a0a709340108f88a0a30704126504f8c9619c2628cc511a014136114832a98a319e4826835f06a22d1c33d8679188602040be81af09b63142826cf9d069e41341a98f9d010219ec31c862d0cf20cb454b8a6702fa06bc26d8a9ca09b18e43168679065a2aaa825c5231e25064e040867b03254126040867b005600b465a8cd3032703bc0c9817ea08f0aa414d8006a08b3f4c65750439f3a18e431682ad000e0aa41b8832f1fa60894627504185d60d7c19d4f93819a3e4a81fc6790552111481ec6030bd91f6e3ee87db1ef940ee37587d70d9140e6172833b0e8a1f743e386709e4b33ec2cc8d0698ff3c9463f5037855a001c81ac2a90cf2113c81650338cf240b2818c445017540be00382a90cf20dc410d844f0be11abe21c86aea03f032c80f502d8be215fc2f6502b81a606e27e4c0ad1f921c827e5c7d50e3d313e7e58c4f195940a633d86791eae352a7edc083054219e4125824f04a207047ed501d8f8a1c5a80dcce319963224809c15102653ffe06280c118f13f2e12c82551a251b2e3e286ca90f3016443c4fb38b3234d27ccc67b0cf210ec3574f8d80ae02b47f6813a800f19ec33c8f57000d3d1e06480ac800f001c6ba4ca98fba1d12638c1551b3930e633d86791ead3046150836c8f5719ec33c902489df3dec33842bb8e423fcc15e4007857633a439982bb0d6602e43168639065e0dac003819b034619ec68087ab1b01001e39982bb0d660a843168639065e0dac1b98d850876355c33d86790c6e35142cc800719663f4c68084ef1e3e36042648d7d0942124460844ef9b0a1ccc15d86b3054235142cc8c39087601f46ab82890cfe19f430a8d79019217d42774c4f84a632a2620c0411e8d30e63998d2e90f300b402e47ab9ffe3f12359c6390c5a0cbc1b842bb8e6621e415d46af9eae34d2355c7d70da9156e7cc82bc85770aec33d86791eae35d2277c1c700b219ec33c8c3f15fe3ecc0b786ab015a1cb437182bf0d660dcc38b836b066f0c547cf42bb9f1a3e747f384ef1aae1ccc6c2867f0cfa19ec33c8599066e33e47fb8d0d05760944129825519ee329c024855b0136185461f8c7109d6147c627409b80fe026a2adc07f04a219e42f985f50b960acc6848b4707da03442208c3908f10aee7ce81c700b20a2433c823d0e3e1c8435586af0e5a1c547cf831506d60dcc15d82b90bea172c0628d0913c631fc1f687aa866f36147c68733066e16647e58ff71a790cde6c28f8d0b323e747f384ef1aae0d3c2ad9013066e094c2638c409f671b7c38f80ad02de08fa620c67b0cf2310c2e58c3f0b1e161c6208c330a923df42aecf0b0f1d132e7fb8da4866f156c2ae81c700b2166414486810cfe19ec33c823d0e3e1c8435586af0e5a1c547cf831506d60dcc15d85cb13c6310c796827703ea132c19b81d918c215243108fb30f1d404e6c28f8d0b323f2e264867b0cf22f6a7c6cf9d1fce13bc6c28d5705121ccc33d86791a5233ec02c8f571fee3f2c6a58d510876067c26480ad0dbe1b8437186ab0d5e1acc39687030eda1c5c7c6901304120c541b58373057e405e2e585c71885404e12886790cf63d5c6a5843b0cfe19f4005800f038605cc20584051a26060c2e385cd0116311443f8cad0c2a40360688feb8092025a7c6c05908760a2405686e10d5e1db436f86ab0e5a3f6c15e800f0b8e102a277cf9d1b0a355c14487330cf619e47ab8ff709de21e46948d5119f6352c21e807d1f9601647fb8d51033e3e340568f9b0dc60dcc359836b0e2e0c541064fcb817a032406280c11a9a32248068cac9f1b3fdc6a884c9033e01f402c8f9d04a23e3405680bd019203140608d4d191232b480f83ef20353e36128807d00b21b8437186af0d661c0c3b68717041a082c18a800b001e3e341b88173080a02d40c1808b013a32b243cc67901060a84125901307e21eae7e5803f203913be7fb8f9d1b0a355c144873309de1eac2cc89e119f221e469e49e180f601640e3900f047a1c54446c7d70e4121e66c287331aae13bc3d58599087608dc03d82890d0219fc33d8679033e132443c89d704ee08c444680ad0dc61acc6978717201d22360628c908f5701ec7fb86790cf63d5c7ce8d071a6a)) (q (ReplayFast.packedGroup 6 0x43da7caccb504c6351a1fdd0c307f63e5406280c722123f1c8734f958cf243b48518f9522220a948448732a147445c88990a31f2b3e5486183fb2205444e88b85c507f619ec33c911320af3d5c82b5117a1da36148879110a22b19ec78f5111a1860fec8848f95a1da0fec7ca90ff1b0a10dc88a87331ab20a2488851159f2a0a647e390ed1f2a43fc6c28437219644427cacf951b0a10dc8898fc7000d444e8579111a18619ec876850f091e0fec03c80551b1b3fdc6758d8d01ce066c0aa902d815a3fb409a4f95a1da19e47ca828120593e561fd90ed0cf619e48878f951eae10cc6c4510f8cf24436154902c9f2b430c1fd807900aa3fdc6758d8d033605541f18f94a21319ec884510b8cf20a042f686031a6e0a146b151099e3e362a883c32506e1440e33d8f1f1f8e362a880c085083543b622690c287f7430c33d83fb017a031405f80c721ce421419a90ed00fe113488087ab1e3e440a882c3170b32294a881c44d069e139c31c862d0cf2366c26590fd1a6e0ccc18b907b14a616646d35101853202ea876c67b1e3e32ea873c67b1e3e358a842c67b1e3e3e3665d82631a9936766a9826319810fee861867b0cf2105c1fd4c718cf210dc8768f8e959b0f7c23043fb9f1a0674861867b18e210c41fd8ff719da36740aa8acd21fe368421b9084959b33b414690e71a690fee7c68c71066a19e41fd8401159931c67c6828d033a430c03c80550cf602b437187c50dee131c7fb844d19da143c073848f18e204d287fc67921d943e633d844d0a1e123c02a90f901ce04d40aa8daa8c0b0a6430250fd899633ba87dc05521a543e67fb8cf4a1bf067403c90dea1ef01540028060a1df110c2288da69f1b430c33d86791f1a105e0428449082d3e36861867b21de3e3421b843b210b3c7c6cd4f8da1de0a540ce90c300f2015433d80ad0dc61f1437b8f8d20e63fdc2268ce30a1e039c247813502aa353a7c6d0ef052a01e40ce8055015a1b8c3e286f7218619ec6b384c71fee11347c68cec9acf015433d8ff7089a338428780e7091e04d40aa8d3a827301548428d6719ca055409c50f5889a43ce06c80baa1e30a5403c819d0cf634a47fb844d1f1a338a877d0c321d619ec6d090ef08663eb2877cd5301063db469f834f215e067403c867b1fee113467a8f8d8a1e039c18b848f1f19424e37187c50e2e1b7c3ea86c71aa6020c7b68d3f069e42bc02a867921260a5c0e19095049e08240a78021062a0c5c0a28cf4a1d719e422890eb21db0a9c84450eb88a2067487090e51fee438c6948d4f19c643a60aa90e7862e3eea872c287052234aa871c679054640b2870c45120f719e483d50df81ce0c5c7c650c38cf619e47ab90c284c70a5c13150dd810a10fc06e80baa14300ac0484d1f80aa19e40418f6d049e34d401281c103960a4c68f80ad005e1b7c7d287d50ab2428286dc6cb0e45436622587aaa18713042638d9e9ea30afc7a88f9e9a4b015433c8f6d049e34f40e5829121863492657c0c5017e32ba86bc44520654356340867f0cf2020c125824f0176072c068827ea1a715647d2503d888a19e4151903ca18702b401790c29b2733d46c980e7066a05da868cceb19da433e85d840aa11b1a4484650cd99ea10ec67650cba1960a3414790bd1b25432e8398d47217a422a863d08b218d432681484c91aa1431e6a3828f1b25431605690c38dbe1f543638060a18305f47928d0e88171664205508b851a422a85fc6cb0eed42f633c9088a1770a3419a800d001e05dc201823ea1731b7c05650b7a11e0a1c6a34f979f2e02b285ac67b0cf210e47fd4f979f2e0afa859c67b0cf210e4858cf571b1142be8578293052a34c2857cd3f0522364a856cf571b3d428636390a0a157184423c50a98b322baa853c4a107b13e967d2820a8c0b19e430250a58b32351a851c5c5000d42861e983db00c1421e3ec87c18f82188259ac67b210e0d441ab8aee94c319ec5308b3506be2ada84ac0552129427e19a8362a13b1b2c3984f959f2a019284dc3e11b1942661c883d0a12f01540325095805e0172849cd5320de349a848c0551fc5423e14682831ab13f0602a8fc0a11b16646cf4193805600b4655819319911abe33d86790d5d422e14a8d52a11315a42f84fbb80aa3fe43c5871b0412002c0018fba9ff3015436786fb1ff13e4621e8f9089eb13d410650878cf62a6c1a98a4a8ea31eb43a84fc19f821b7a842cd59062e3392841c29b06e142063c58726a0ff41fc687506f839641ba83fc3351aa541f614b8d2884c701fc33c8263049541ee14e86058c0a17b283cd023015941de37080aca0eb350419a8d58a0e7020c7b650719ee20dea837c67901060984126506d80aa02fc046805f20d71b2c36b5069866a08ea833c29b06d9419603d823aa0c7055c0aa8cc2a0bf0d4c1ba4f6d8cf23db282ec1a303423df419d90558fbe1d1e3ec8746a09b1eb439250458e4e1e2c36d4feb80fe033c1368feaa05f3f1c67e4f718f961d627b6c1d1053e093a7a7c6070bd93cb61f684748e8b3db43a247cb8f9a1f2a628c6e701592bfe6818f9d19d52bce7ce8d0095570b9417f417d82fa2bfc6808d6f1f3a1a0433e8aab18a218e4316832c955718e4316832d06e619e45558af31e5931461c38c508e3f1c7c7a782b898a319e46284d81842e0caa628caab1579) (ReplayFast.packedGroup 6 0x5dc10485f306a20afa87acd890b3230fa86ec46509c2118a846c3fb00f2015484650cd8cf619e483a8d6b15d62bbc865c5c915d942f60c18098987719ec33c8c45187e173461d50a99ab243dc6b54605817202dc33c824f049607041288fd0800b0fec33d8679000a0a643028431215242f46c2843b2156037405d887f0ba221ea855c7ab1b3542a62188437086643fc7c746058c0a42a40ce8fc722063632854cfc70c0a001414c907307f601e402a90d3217a432c05686e30f8a1bdc85590a9219a43d2855cd8b1b0a037486e90ab0175433633d90cca1eb19ec6a98d471a9a1a4406e887f0175434e226844f21a643d469290a521ef19ec19a869115dd43d622784411b4d434e2208d4ca19b0cd457788310d2202ec06e8da69a7711442228da48c0b19ec69d8605033a066c7e389df9b1a277c67546059f8e34ec002829907f601e402a867b0cf2432c05686e30f8a1bdc30290ff215236146c78f5721ea42ae7cc8d88a1530a6483983fb0cf642942878d4f066a20c487a4d4f891e015424e8ce31a9e039c0aa8134a14b19ec33c8d511b5a3d5c19a90a91b3d181603c80551a76001414c90cb015a1b843eb876d20e60fec33d86790c0a42ac85246059a76181400250ab9a76001414c907307f6059c33d80d9017620c443f869120fd34ee7e38d3b089a363269dc00520e6113c86383fb00f2015433d8679015a1b843eb876d1a7642966a38d851eae44446c44d3b800a41cc22790c700f2015405686e50f5a1e241fd867b0cf234ec85190a5066a2bac57785cd0ada2ba2852c44d1aa1428e839867b0d222bbc27d83350a2e353a846c177000201826c6c19d033e363a002cfc7000913d627a80ac8b1b0a2c7cf40058cf619e4002858d1b1636342188f4f20ad3636002858d1b1a41f68848d8e9b1b00142c68d8b01ba0fec03c80550cf619e40cf8d8d1e9e42bc6c280ad0dc21f5c381876d1eae36247cc80bb052e351c2cc840b0812003427281729f3319ec33c8083214a21ea7a7c679053a3d3a6c6c0050b1a34962208d8a8b1b00141fd867b0c7218b433c858d0862349483d8f571fee0ccc8668d8d1f320c5c54d85d1152d363633d8fac9a4b19ec33c8d251f2236b421d90ac9a4b10c483d458d833a01e402a858d089a41ec85780ad0dc61f1437b8d670b1a0014226907b215e19ec287848f09ce437c78f90fc8b1b00141fd867b1a4a41ec2c68d3d1a6e34fc34880dd15de21fc05d833520f916360ce807900aa0014692907b215e02b437287ad0f120fec33d86791eae36342c6833515d64234577458d8b1a424e6d28d5101ba36a22c6c19d07f619ec34884ff10fe13ec28880d901760a5c6a6858d07b642aa2c6c51107f619ec5be84771a9e16342528c469b1b067403c8055015a1b843eb876d0e421c0c1fd867b1b4e424c7c780dd066a071c85d8405106205d411d808b0306094404e8cc09a4b067400283fb00f2015433d8679016e02e422790af015a1b7c3ea86d30d8e1c2c2208da51b4e1a4457783351a9a3e34837824f049600ac690801700420704128909503c202340a782f9020e060c0908cd6800b428c692800500f2015433d844d0a1e41ec24790af1b19430e3eb876c9a4b3494851c431086e10cc83d8f8e9a4b067400283fb00f2015433d86791a4a143c247907b215e02b437086e30fae1f1438187210eda1bdc87c8d671eae3fdc86f90d121e203646d4c083052e02ea692c44d000932fe87b8404800b0fec03c80550cf619e40028d1f197e363c698819f1eae362483d90af1b0a02b436f86e10faa1f5c363876d1a4a0e2400790f707b6428a68fc67b0cf210d421990ac997f00141fd867b20f642bc65f8d3d1a7e1a44577887f066a34a414b90f2997f19e433d8f5700f2067402a80ad0dc21f5c3b683fb197e0f8c8618da9066a2bbc68f8daa9b531b943d687890dc21f5c3b6819d07f601e46d49092a1870f6c03c819d00aa0e2400790a3a1a60f4a65fc6790cf63d5c37087d70eda0fec03c90a3197e0cd45778d851a3f102c8614cbf8cf219ec7ab86e50f5a1e2437087d70eda06741fd8079212632fc34884fb0a2e353c14b8d1f21da101422d8c44a227015405686df0faa1b1c03080031f4943b633c808304960b5c05d43c581b206ea002c3fb00f2015433d8679016e02e421883c51b1e067c7ab844f1b1242bc6c280ad0dbe1b843ea87d70da61db4692800521da351c888c599083e1022876c67904c6092c65a825108420242692c40b080a351c210826319690f1621883fb00f2015433d8679033a113c85780ad0dc21b943eb87ad0eda1e247ab83c51a7634946d4833508162bbc861c6911b3d36a633d8cbf0d2213ec22b8bb0997f367c6a8840504c6108465f4d2580aa0fec227843100f2067485780ad1a761b943d687891a4a0f141f183db0dc61f1438b8389001e36a424783d50ab2082a6d4c19d086213fc6d44d3b8dc21f5c3908703033a01e47c790932176430a692c19d086234f469f869109f6145c69d43c58cf219ec7ab86e10fae1db41fd90a3218634943488c4316fa0f1461e85c70b223112692c19d086202e405b83fb00f23492861c6e10fae1db4381819d086202cc05b83fb00f23e3c8498405066a107421081751b3233040c1804b013134966928d9f0816354227fc69109fd428e36f87d50d8e))) (q (q (ReplayFast.packedGroup 6 0x4e6074859b01d60fec03c80550cf619e414a90af015a1b7c37086e30faa1f5c3e286c70e5a1c0c3b68717027213ec6c58d311b0a3d5c6c4900f081615641c58f231b0d13ee1fd80e9046e434c857867b0cf20cd457587ab09f63ecc69f44fb81d2166c03c83fb066a05dc00080df0cf62bbc02a8f9f201e017418a8d1b029e05146c9413981d2166c03c8055052a42bc05686df0faa1b1c07580050272362c6928d311a8e435405884fb1e46361c018909b00c113ee04186790ab23e941f681c1049a09442ad85f308e904e6074859b00f2015414a90af015a1b9c3c587af0dca1eb43c486e30f8a1bdc00283fb027234fc6948d671a6e110469e90d509fe1a4427d80b1091e14442eb413981d2166c03c8055052a42bc05686df0faa1cb4075800507f619ec33c8c3b197e020c09c8cab017215646888d1b1886171c622855b0b2209441e980250499346e33d86790b9a172c83f8aea9a2303ac03c8055015a1b7c3ea86c7204e3c8c0308d9907c236aa65fc29501d200141fd867b0556354c86990f1214a1a4443f80db017530ee33d867d0cfe19e46a686151b4e32ac2ac9017187532ae04180ad0dbe1f54396867909ea3e9418a81c1166a093412882b88273020c075867902712bb6068809695d30934128855a956f0fcc23a4139849e04e412549df80aa02b437187c50e2e1b7c3ea872d0cf23e7c87d835720850a5607482950b3706748848d8c852b0a542cd8005211e03ac1fd807900aa19ec05686e10fae1c0c39089df1a620cd4418817702ea002c0c1823b04a209541298cab201a34424efc6e30f8a1c5c22280550cf2403c2ac86030bcd166e00280e907f61a0433d86390c5a19f46c5833506560e1c59a8ab6852b03ac07480050cf20a54222903d2216351c0ce910307b6180c2f680b108e90a5607580e90cf234dc6a68d8b0522020c151824f0496067409cc1c104a23522075c00501d6001c07580e9000a40fc6b140eb81d200146b183fb00f201546ac819d0b3635ac14a80ad0dc21b8c37286e70fae1f143d6878b0e061c843b686f70f121ebc075813920e6433c6a04139888235646b58295033a0fec69581391ad242a427f86911a82123c27d90d50a2202c42ebc9df0be6175c1f6855907ad277e22083ed08f103a61fd867b0c7218b433c80e9086210dc2198d1f1f1e31c48878f571fee362469a90eb066633b419a8317149503ae33d86791ff903a600280e9000e114c002867d0cfe03a430a83fb00f2015433d89df1abe03ac83990c720ea067405686e30f8a1bdc65f85f515d22bb485283351a9e143a65fc0e901d641cc863807900aa0fec22980050cfa19fc30a89df20ea067405686e10fae1db439087030dbe1f5436381670cf632fa075cd5f0cf603ac07490af13be114c002867d0cfe18541fd807900aa19e468d8d851a6241d42fa9111010615642ad8fa504a2414268dc0e9215e01e402a80ad0dbe1f5439689df08a6001433e867f0c2a0fec33d8d1b0bea3114576907f86a60afa68dcd1b010603a4857807900aa02b436f87d50d8e277c69f902700c20f8c6d5502780f2015405686e10fae1c0c1fd80290002000c01581731a9233040c18251013d346e07490af00f2015405686e30f8a1bdc37087d70eda1c8438186790cf60fec4ef8f571abe346c2878d6721f243c424e848f21be43426afc9df08a6001433e867f01d218541fd8d5f20e6431c83a819d204d41d633d86791b0a351c2fa8f5721e9409e03c8055015a1b943d687890dc21f5c3b687210e061b7c3ea86c720e6114c002867d0cfe03a430a83fb02ce19ec22690a5214632fa6afc44d1b1a19e433d83fb01d2114c002867d0cfe18544ef8f57215e02e405b807900aa357c6c28d890bea30fc2ad859904a2092c6a34d5f87f603a422980050cfa19fc30a844d017202dc33c8d1b049e092c0e082511a9234fc5748d3c9a9301e402a80ad0dc61f1438b83fb1f36082418a8b349a3701e402a80ad0dc21f5c3b687210e061b7c3ea86c708a6001433e867f01d218541fd81670cf642945748cbf9f1e354c83f90bb211a2bb422c840495d319ec2fa86911889277e22980050cfa19fc074861507f601e402a867b0cf235646b590cd033a3d5c14a80831eda357c0568d2b0dc61f1437b8ae9027235a434889df197d04e633d850f093a123c09c4cbf833a01e402a8295015a1b9c3c587af0dca1eb43c486e10fae1db436f87d50d8e0fec34884fb0bae117422d8cbe95d300140418f6d1a560a540ce83fb00f2015433d8679017211341278d6903821a447d289df9886171c62240e9a06a03a43e0c44f21fd03a633d844f01d203ae0ce819b13bd03a62cd844f00f2015433c80e91a62438c1428d47038e43ec2f885e7016a02c42f9855b04a209541298cb5204e346a074c59b0b8a0fec03c80550cf619e414380ad0dc21f5c38187c1066a2bac577817701d603a42b38ae90a52194c2af90870f351f062cd8287089e438c881856707b60f7c1e983911a91166e2e2800507f601e402a867b0cf235640ce8f57089e438c6af90ff1a8241d469590e5038e2bac57790fb015a166c57486e10ca61f5c2af87030f3605dc3ec80eb01d21f02888c5f51875440e03c8055015a1b8c3e287170dc21f5c38186df0faa1cb436383fb0cf234a46a3911300c2156400080030bce) (ReplayFast.packedGroup 6 0x3f8a1bcc137089e156c0408f9d053219ec0c080ef20660a8c01190e5058e18dc37383788c6f18b431b90a68dcf071c03d80550ab243ec80784390e3633cc66c878b062e05447fc42c799960b1c671455ba1ca001433d8cfd1a0e33e4062855b0a1e127466e8d0b034243a22adc00521c633ec0e3817d00fa33f406280550cf619e40758d0d216a43ec4ef85e70be6156c11c84bf15dd174669a837999da3354163c31702a23eea14ccfd3195d0a5684790b71a8103a60748d3719de335c0a88878826f00140be867b0cf2166c09b8d85052a16648584295826e0a5414b8d46826f166c33d867906f204dc83982990ba240943d741378cf619e47ab859b215e0de4002817d00aa19ec31c862d106202047ce8fc503021744199818301be03bc14b82c70a1e123c27d86e70b3234d46768cd5062e00b40a881370de61f54374810e8dcf3e746a58ce30342275a27dc05519ea354c69f81a1062e3eac3de42c7852e19ec040818101de037c7ce800502fa015407586e713ae40a427d8d3519da33540e38691062e054452c813304721be44cb87ad058e1c6455785c7041d275e33d8081030203bc06f8f9d000a05f402a807d087616646948ccb19c6054418b81330df21eb437280ad017e3f4c65646e7800a03ac33d8081030203bc06f8f9d00aa354c6d687bd00f63e4437c87ad0dca1b9c05648318cf21ebc041829704961f0616780ba8dcf02fc37347af800a43021bcc229000a1ebc3e080eb017202dc2cd867b0cf242bc4188f9d0302008406f80ef049e3d5c1bc844101d120c62208d088f8302e405b800502fa19ec33c844321de11246848d9b03021664010824f1a991ebe1148005089a03ac2cd90af018e02e405b867b0cf21ebc7ce81810042037c077824f1eae0de6218800502fa01541bc807b015a1b8c3e286f70f7a166469a8ced0e2633523dec05519ea336c3898d3e86f310c405c80b700aa016c1bc8d2919c601f418b80ad1fda406a3d7c0c7086202e405b800502fa015433d86791a1e3d5c7928d0720de098c125807d19ee329c12880ad005e108481180908f57068467a8ced0edb16646714713862e404a373cfd31981175e1488d288ba30204879459b889e41ea265c02d07f7054402e4295800a19ec33c8d031a8e020414a4379800a19ec33c8d071a960a56800818081d706840d28cf31f3a3432002c005017a031406380eb052a32bc6b1807f000e0aa481842959f8e03ae00280c7018a0fec07584cb052a439c8548d68852b08a426583fb000a031405f80c701d60a5405e867b0cf2166c65a8d8500fe401c6c48599088202ec16182cb0592275c61f8b3306f21d743af87bd1e09166e00280bd0cf60fec26583351062031c07580c5017e0a5422080bb0c7218b42cd44cb87f6001406280bf018e03ac14a867b0996439c6ac8d6b1ad21a442e88f231aba0fb48058b7c8ba3001406280eb018e0fec05f8295088202f41f6857f08e9132e00280bf1f2a08a400280bf018e42140758d9d07f602f433d86390c5a132c849869110fe02ec2cdc2c9065613fa265c3fb000a031405f80c701d6110414ac67b0cf2358c6c58da71f1a0cd487b8aeb1b4a16646cd8449215503ae00280c507f61a0433e80eb088a3d3c6ac85d701d611147a78005017a32bc03f80bb054e166a075c00501d3031c6bc4005800a03a40758006827301547a840eb81d603a433c8431221903a607583fb0cf619e409c80e91f220a54265833515d62bbc2e88fa0899703ac074867b0cf2415a074c4cb01d20a9c86b40e981d603a437390b320f91c0e0c181b88dcf0fec00286058d0219f42cd85d7870e13fa2cdc6390c5a0caa265c13901d610c407483fb0cf618e431686791b1643fc19a8d371eae366c21c90fd09960c5c1998a4a89ff2cd4530413981d619ec09c8f91052a102c21d8f1f09f719ec33c90ac881719ec7d0429581d603a433d86791b4e10ec7ab8d9a827303ac09c8d47205210e48758d50827310c487140eb800a04e4075800682ef015430240eb827203a433c82a906e20a5420584450be2086c33c8139055203a4075817705060a5420584450bda17cc1b6837300f2015488a8d3d033e3e5a205c7c11a6d0a560758177050604e41548371062a0db41b980e900f2015433c8f9f0e361c4c3c587d50dce1cb405682bf033e17cc69d85ec82ef04e415480eb01d240fc1b8831506da0dcc02a86791a9a020c7b68fb1049e34dc12881c1050a3f4209cc0eb01d200141fd807900aa19ec33c859b027241cc85b80ad0dc21f5c38187210eda0a5427d81771b1636147ab8d891f321664205800d001e05cc11e818304a2095465a80d1013905de86990b70b3601e433d8335106205dc0ba84ff0016038c07381830476094412a82530f56175c86890f71fee42922ebccdb1982349c0268aec89ff19ec577867915d619f433f86152196369a27dc29501d2166c03c805501d6001409c9073216e02b437287ad0f121b8c3e286f707f6351c6a690d309f60fb42b683d689f7354c1fd848f1a9e13fc852429581d2166c03c805501d6001409c9073216e02b437087d70e421c0c33c82a709f6175c14a8d8a8baf0a9c07483fb00f219ec19a883102ee05d400580e3030608ec128825504a6435c66b8cbb1a4243fc02680b3012d13ee15390730cf2353414ac4452111)) (q (ReplayFast.packedGroup 6 0x10cc7a340e9807e032c7ef40a78cf619e452981c1149502266808005014e01e407580890cf2020c14b824b04a2098c837819d026e08cc00280e9192d04de06e8441017503a60028ca30876321c02c80e881d702242278679052e43b42f640e9800a321c64d8c8318f20a4401a84210186035683c80908113022406a90c1033a066c6c68ff719d5035606a8d0321c203aa06ad0e11b1902267f3800502ee166c8608269014e18e43168333026e19ec33c8335011234d46768da100b2071c073831714b2294c34885cd1b3e083c226850f0e36123c3c586fb0275022619a86390c5a0ccc09b867b0cf20a6406a8089098e2bac0748599062e34fa044c3350cf619e440e881f1496294c20084c901d2166420180e71a7e36b422681c70a1e123c86f813b0df21bdc3d687c50d6a1c943828011047605c4014808904a2060c04b8cc08533001433c8c8718fa441465142698b36430431c862d02ee0ccc09b80050cf632246a38d2919c6354c02c80e7062e09a4226850f091e04ec37c87ad0e3208b468981c3041109a633d8d5121921a4454d41c187fe291a0bbcd450b3605dc860418180460ee20bbc233000a19ec33c8c93192e328c19a859915d63fdc63f4137826e0a341458d30826f175c6a340a78466324a002c0a71f8e04dc0028337014d04de0539037000a029c14c8733026e02041528fc506da0dc40d580bb08a20c941348ce5034635a209bc0a7000a0a941b8832520e609a47f483790f5d0016053867b0cf2070404280051f3a0604011841b01721aca002c1c1010a04dc13480a30152029c002867b0cf233e467e82c719f60a841b68371049e0dcc18a802502ee106a163c137000a33f467c81c1014e001c13480a30152029c33c82a908960db41b885ed06e60c542f981388383070409b80a7058e001a1fdc7ad0ddd070609b8269014602a4053800500aa19e467c8cfd07f6020c7d882a1049e09441b6837103823f721fdc00504d2028c05480a70cf21ebc67d82a906da0dc41b98315027217cc22785ec866f436439942699872029c13482990e6640d405342999f8e029a134c0a70c7218b413483371f3a0a641979082866f03140538005205d09a6053826905020cdc7ce86b2866f001468042c7814e3e7415486b284d3029c13490471f3a1acc0534269826e001467e8d0719f209a421c84331a1a44546844269800a341c03e80a700aa02b47ed86e30f5e33ec3e282a90e2e0cdc1b84137814e001431c862d05360dc4579832e814f001433d8679014e340c0408181004604dc20c8d88826f00140538aff1a0619ec040818101de334c0a88137053241240be807d04d234c48398d47052a16646c282c72122068c6c7837988a243fa163c43121fd09a603e8005014e2bfc681867b010206040778cd302a23f140c181370532412443c86c90fae1b5413481a31b1e44247e98cb50842023a134c137014e35640028aff1a0619ec040818101de334c0a8829910f21b1c3ea86f30dbe0a1403e80df00aa02b409a84310872123c2878d8e832717d423140a78cf219ec7ab800502fa029c0c990730f5e3e743d580a7032641cc3d7867b01020604077813705323e74845805504d233b466a8d4b005a054403d8fc1015a10c46388f911b363c7c6cf4269814e064c83987af0cf602040c080ef026e0a647ce908b00aa01f413480ad087210ec2198fad1b5909a6002817d20e603a402a86df0faa1b1c13485990996332a134c6df0faa1b1c02a84cb19b5064e0538137000a19ec33e867f215e0b1c0408f9d1f8a06040778193034203ac6728cf519da11342858f1f1fa606a430a8cef194a33c42fa842120c623420c9c137014e42bc163867b0102060407782991f3a174405390af026e0b1c7ce86390c5a0ccc1bc8193087210ec219840b1b4d064e829807d0cf602040c080ef01be0a647ce8055015a1b7c37187d50f8a1b1c37b87bd09ea09a40c98ce107f63322134c07d00aa02b437187c50e2e1b7c3ea872d0da60944002817d057a3e6c2e38b351f4a08341ff800303860c5c0488cdf04d2329227ac05519ca33343898d2a86f319ec040818101de037c7ce89d709f50b1e0028d0f0f5e33f46838cf900fa10ec16381a101d63fdc66e42c7818a020c002817d00aa19e405686df0dc61b943ea87c50f5a1b1c38b8789058e337418b84f50412171c0e08ae8858f03140028ff71a1a1a4416380ed198a21e40ab8d0a858f020c0028055058e425402e8cf7005200c40e5802707223412163c0051fee343402a814f028a051c18a848f041213f4685800309620182074c76d19e9029e22790ff089e04dc002867b0ab602047ce8fc50302060c0779033054603a405381a1034a03ac6728cc319c600b47e98f1f19e2329487e906304aa0f8c83640e9826e113c2ad80811f3a0a6433d818101de40cc15180df21ca01541bc850f091e0b1c6948ce1199234d403d8151026a1bcc37c87d50f5a1b1c37280e901590b1e227867b026e156c0408181004619e416390050bcd0b1e227867b06f2143c24781370ab602047ce8299030203bc81982a301be439402a8559058e403c03d81c70e3643ec3c586cf0df603a46768317027503a633d84331e3e03a21bcc137089e156c0408f9d053219ec0c080ef20660a8c872805506f234a40c98ce1199234f403d81510d5e) (ReplayFast.packedGroup 6 0x1e3671381571da9073e0e7820089eb1b2c0304337889e3c8214cc0c507c61e7a04cc2990092166c04c8e27030613d214cce6f018a0a0c12987ba84f309e43d68dd304620a0c19b8dfb0f1a39ba13cc2790532374a3dfc021028d0a66066814f007e400a13cc27905321eb60608dfa853309e414c8dd28f5702e41b44299817a00fc14c81951fb10a6601f80bd05323a1c11881c7050608f43918fef0ec6156406480a300b201ec3d581611c4e390c7698e6f1daa038c01c813509221ac42478ed70712110c1ec47ab807e032405e807507ee3b4a27fc5bb04ed09e674387c3038e0164141807b0f5636c412a8763047a156439190811fde407436d8209062a09e427e8dbb0336039c09a8c51091e10c41ec838907221adc01b8dde84f336c427f82791b6d1eae3df823102c6310406981c7050609d43d5833706e61d8c11e81b90e46060c80e82090cb6162c2c98dfb113a227c3d6904a8f7f37ec12a81c705061efa3d5c07b0f56156c12a8de48f7f08f484086db1c4e37ec3df82798066023213ac2790d1a09d23e1ce870f86071c03d80cd1f260654128855b06e606e40b18dd285770a0c15d823c8f871f0c6e943b787220fa41db47738ee61182139c049019a09cc3e2c197012d1f0e3e287c28fab03347ef47cd804203dc18682008f8b00fc06682988f873a1c0e38283047a1c8c37687bf1c4e038c3e182311cdd1f0e01c810e8f7f061c71347bd87220eda3ddc1c5005e1ec611e90db00b91ebe2dd827a8f5b00d40e2808d208a08f23d5c07b04a607142ad47a981b606ea3d3d0db00c11e3601a81c5047a420436d878c872f1ccc1bb4395872e0e5432047a1833e1d3a3cfc5f5086e118a3cec2a906dd1e6639f8734866306141984795850a1dfe060803504b21dfa3c9c785028d1e360c4808c8f170134093478981820a1401a81c304b2082438a8fcf0d561cb404682b903060dcc79d459b808e166a3a6c23f111a1d323c2c66906550cc6071829486530ca431983308ab70a0c2ad43ff851a0ffa3bfc0771fe91df602c8fa48ef7194481c4139850a04e23bcc19b20b91dc679f84a0852b0a3414a476d80f641a23b5c0c715991da603b906c8ecf01dc850476385162782030c05500c1017602a805c80c70154031405f80aa017a0b8c07902e1082602c8208812301dc048423d80f608f20b9c07902e5023603b808c880f01f4203417580f205d2107c059041d083602c820c826b015c09a413380ae04ca202c07d0809102603e8408811f01dc047423f80f608fa3afc7cd0f391d063e687408ebb1f343c947538fb21dc2394c7d90e511ac63e286b08ddb1f14376474f8faa42e2354c7d50d511d2e3ea87a88e7b1f543b547338ebe1d72393c75f0e951c863af873c8e3f1eec3d3471b8f761e7a38bc7bb0ed11c4e3dd87948dcf1f7437347118fba1e82386c7dd0f31120e3a984828e0f1d4c3d847038ea61e32380c7530ef11bee3a987668df31e2c38846e58f5a1b9237bc7ad0f111bce3d687848d771f5c35d46ad8fae1ab2377c7d70ec51bae3eb870c8c431f0c31046e78f7e1882241c77f09051b963be84828d771dec24140118d76004235bc6b700211ad635a80108d631ac400846ad8d5a0042354c6a900211b8e19a819d051a0d8a2c6c0590b191b8607380571fad1b7e0418f608dab01347ac42678106099a359c0db1e5d104e0428412813f01fc04f430f8c8e0c3a188c6470621105604284148833021420c45af8cf216ba127c083049d091e04182468493020c124424b8106092a357c0831e290936041824c89a719ec26945b38cf216ca26ac67b09a9135e33d84d689a319ec268409780fe025a04ec07f0139155e32285568b6319e42d845b58cf216d22d6c6790b590c36323830c8627191c189430b8c8e0c2a33bc6430ced05ee040817a82ff02040bf44d98cf6136231bc3991e7900160028c9e8c0b001464d45d7800a32322e8c0051925166e0ca80988ab71c7c11e44f5818a00b407184f489ff36dc0c28db089fb05747df44fb8a7a009a27ac87909971b243eb86eb021d106e0238fd888170d0c13b4403819a01fc85e8294880305840a243ff80f60cd411f87270f161b6c14a800101190de611e87210e4e1f5c3c5872f0db60ae404683730e050cde12a82531bc90a5603d819d066a0a540b843339fe61c82163c03f01963f6204cc07f019a026214cc07f2011019602c806507b21b1c2ac87d52021019602e806500620f6c84c8ee4852b098c11f42698a16143424284d684c74134383423b81b611d20bec29100b2067484f8f9f0e2e1f143a740d59d0e02b618b8e42814f1f5438040899aea35bc0448fc5031a3f4c03e81670c7218b47ce832d02fa19f411d8681070e02b427f840107fe029c839829519d2015c0d082630446313c68c8cd1196600e406080d484c708ec6ab40a78112059c31c862d1f3a0cb40be867d04761a041c380a681d701dc0608259006a0232056c07d1f8a06340c18fd31f3a001433d8c8d18fa3ffc63c8c7b050e015c0d0803304c6023436a87d70dc203ac0568c9b08723c7c6504263800a094412a9053191108ee119820a814f13fc1ff8ce9014e0c5c69740a7814e2972044c0890456082e0028c9083833f2411f40899a0235bc6ba8089098e1812053c0a706a629fa0bbc059041504ee37280ac81d7)))) (q (q (q (ReplayFast.packedGroup 6 0x95411f4cef851239fa204c3e307be393a11fc08d208a41920b7c573043d003e0cd80e702e1002621d8599051e030c210808f0da63f2c39e84070812002400786e302de08fa676d06b011933ae01d810e99d3020c15080ba99cb031402e44cb87c2132c02f436f85360dba671c6ad0d91338602b902c99bf14e4333864086670a0c15c833320c9337614181c504a608f266dc0f50299336622683d69957111c6554cd785da0d241864cd58cc619da138c271019e3f7a669c7390eb1333611c85c91d55332e1af8f829993148c2a44cc58ac2330e386878e8c4318842fc4cc182360c3265fc1f1061532ee34f868e996b1214269412b81de05ea092c12b002a0492659c5c90d2932be2db868e99570e641e947a58a8e1d743d2454b8d361a3a1ddc61d0a950ec61d880190775329e0258ca587260eca390c72105f9328e31e8556867b0d4c19e4ca18cd20cb264fc34103f20c4a64dc6a50a3d325e350868e99270b8c1ab831a99230d043474c8d85da0c3a644c3410619321e2738f7c990719a40a0832c98ff14c42d64c7d8f9219ca63dc6a30d1d31e629a8533004d313e7b88376988706b405d4c3b85ca0cfa59ac1cb0491278603e807b0b411e363e587a48ea30b341c347258f9619ca2d0c5250b411b8e03e843b0e9d181e03f80cd0175174e0258fd88ae3174c0cd85708ba7174c71a81a31cc5174e0d0819d034a38da2b8c19f033a39322b7c5370b5913ee0608425006e0242279c507090a1342201c0f502f50ffe07d817a86cb068418b813286c7121428084d0852b03bc137c18d02f509b62dc89e0815b05ec7e180fd09a101960328e9c8133012c7ef406580ca02640568c79017e053c3c68dfb1f260654023826f04d9083e0178060838314fc27d4175804603c407983d902d315bc2b88640815b396404c8e8700ca02b41b19067013201947438c79015a0d8c14a80d9038e053c0dc81bf0306065428c81691c8613f418a8ebf02ea37ec14e860707fe094416f41758516071c02c8335033a070411f87230e4a40747f08751041e05d41b284f30ba63be20b4c0e702aa05a21b1c28b038e0dfc1b142958132019474380ad1f8e0364201814f0372060c75f81c700b206740e0829501be039c7698e43086a051c24e8ed688070a2c0e383638dc63afa136c26d15fd05a614a8ee8815b3f1c0e38ebf02d2053c75f80ad038e03640dc8183189d02b60e3828b066a08fc3928751033a0dcc1b18315015a389c0a280e3002a100a3a6c29b05bd1b8e19a874d0dc522761ce839b0c8122361a4830a838301ec14683350381019674e80651cb1029618b80e10b1a3ef4099406580ca31e405f8dfb0b36029206ac0d51d7d02960328c79013202940638ed3053601fc09b47dd872a0eca052c06518f2031c05080a51d0e3b4c71380e3005a1f7475f4385870a0e0c34747dd838e016419a823f0e461b2c80e86b100c6223c1c483db0ab211041e9406580ca3a723cfc2ed06150196743809918f21e7c03247bb889a0f623d6c3e907a51e7e3dd829b05160dfc3cf86c70f591eee14d828b06fe1f7484a8b351cdd019672c809901b20192198c05f02db41ac0474169866237ea032cc791d0e0a2c0e38099188601940ce87bb1c0a00ac02e86c70d923f3c7e58fb70b1a08fc18a816902da13f40878e2e8f77067414581c70f763e4c71780e3005a017436386c91f963edc11f8169021d019604c8e8718f2310c14581c700ca223411f83351c0a00ac02e86c70d923f3c7db858d062a227427e8e2e911b0a2c03d80590e462234365901d20ee017484b888f086200c401583db0ab23c84703406581323a1c63c8c4318760a2c3dd807f0516071c03d80591f2638bc071802d00ba1b1c3a786a908620e2405d829d00ca3bb424e843d1dd530ee14581c700f6016419a8c3b047e060c391888d1fd61b2c80e9077212a017484b888f086200c41ed85591e4239ea44ec0e311390cc61988e2698870a2c0e38c431c960cd461d823f03061c8c365909500ba38e40158c7a98870a2c6218fbb062e3afa63dcfeb1bc51eee128826d0f7639e263cc0990466374a638cfa90b19313e14a80e31c4d310e0ce819b1c9530fe05f802b00b91b8e1b986e3062a13f406a4c3b98721b1c02e800100060a5261cc335051a029c7e58b33001608fa59ac0cf009209b47ef4b33866a06740b84aff824604ac078830a95e717bc2f68aef8a6e16ca576c5dd0175026604c8eb28c431afc3104aeb828e008c1e8409981323a72574c4510f850c8619383210c812b361548f3894c3113424e83d693c314c42d949df811a043437686d68133026472c49d7814e05ca3ebc7d7021923461728338913f10a4047489d830a043a43cc44107a120c617e87370eae0dd240fc44108e5183e30786090d1d2076058836c8fbb1e7c36347d987220eca3ebcfe50dd11f0e15485ee8f6304640f4802686f3043c15dc3fb0d6909e62d985310a7e080204cc09904f23a1c1bc80db018a071c1418ed31bf60954015823d05761c8c84086cb0db6018422c87668f5b01740158dfa8f3f071c7e78209062a0da21bcc09904f2031474381c705060de40a78dfb04aa00ac3d84379838e0de46fd455b89363d0a1bcc0c5050601ec12a802b06f1026613c80c51d0e071c03d80cd0132053c3c68f93032a09440dc83730ab5) (ReplayFast.packedGroup 6 0x3da482c4f6b8b8e2ffa3edc7db0ce53d86166827e9ebf17243624e359c6a3c1a7acc71f0fc61a527abc7cb209d3d462e58d189e9f0b547624f4d8f1a3dfa7a3c64b1e253cfe0fa827e853f074414f824e9e7b129446a4f3986be410482a86948bdb0a8c2f644f5818e13d2000c287000108fe03b823e9997195c66547b183ee1ec23e6c0ed0f9938f601d81109a1b194c71e400b80ee002a052c1a1014905d622781748273031409c4091806a024244fc0c3113d037606e8d0c9e5f0a6c879476980561da275fc4331d7d33061a48cc082df0a9c0b74f2586ae3dba3b3c0bf0ecd3c8e03c86790cf601f47fd4c7f8b7231fa133c2a104cd203e1a3880e9e3f1a746954f198236335a357c29f0d5d3c5602482009df315fc8024eed80f201ec61d4eeb88a23ba615180ba8f8b03343e24ee5809a04a232ac6590c9e19546364b8991ae137c44b4b87970e2e242e38b8a970f172c2e48b8699db00ac6764497892e3e12771c04101da057c0914ed78a76009a43cc39110f13b1635186149d7f0e2c20e84049d67159c6ce40d781ae3ed2676c0bf19da0172751c449099e142a6d2c3471b4938e61a586a11c7133960168ce48bd300646cc82ed024d179e2f380b90bd133162918cc90b9633120f2c1c30412079437587149d37129c2568bea9cff011473dc3f500e939e60dd8d6f0371361e32685231b0e19c2717ce2f0ce139b626991009cc71c541044e5f899e05fa692d06521023492690c4751a42325a72ccee31dae16647514e4f85660dea0cbc1970d1d39360c7817e8123096404847038f9e19d237ec4f90e061bf2725c1c30411390e11c8f029c7b172c2af4d518b960d5c68c454d9aa21532447c28b111d38e62df868e9c6f13bc7b34e358f921cdc7b34e2f8dce1f1a704c64b0d25381e1a98f7c9c0b1cdc17e4df78a46151a6f7c1dd0a9937962db84149bc70f7c0a88e409bbf1704347483185c620c26e9c721199136ee84e82bc8ddf1bbc1d44db78ca6172c7af4db1837e0d140dd4dad86ea36ae39987e49b4f40ec02e4da58b8207f4651cca306151df6142877c9b43066c0ce8f6a89eb118427a8776819700fc06580749b3f3d041e94d9d889e0f4a6cdc5370b691db615291068e130e4c20946d981c606140b9423f806a0a3c0e282570d621c8c11e400b8512030480a4001866a095436c81710002002c11f46d98e123f8484086d90eda000c046423f850608fa6ccc4870742190238ec15d028d1c1e2678f268bab01f42cc81c70efa05dc3b1871d056a1c1c2ea4d93989e19d26c7c46f0a3d36360b3833a9b17287c4b1810711b536260a3801b0175361e3e487910a8d35d633486409adf1a947a64d6b8a4a151a6b1c669094135662428cab09a12bbe1d3854690ff186433847a58a4a1e942ce43af8b8e14a42ce43ad875a0ebc013487180e605920c0c0150301219e1ab837690bb012c04f4855810a020c577482f870e209615685f8902739f474385991d1d1d763ae87b68f2f14942a487218e421e5a406c80d0115203e03f80830b8207f413e480d80fe020c16685f183e209d224ac1f10625022e417882501161a9424a88550cee21c44078597016e02d432f880d0be20dc440985cd06be3b1a42ac6a510ba215411c886710ef19dc438c0b7016a0214041862f0cbe355a42ec35f10e9215605a808306e23a6a24ac49510e1022e24a887110ba022c69a84db10ad022e0458854901711642fb408b8116139c4058841810a020426a408b811620942478279016e02d41b8850d034e020c0408e5f1d8a0d7c19a87f7026238f2405c80b10ee13b443f480b89d213c4443408b901602dc057808500fe007c00980830b2611cc1d9880310ba2124420808b08ae37bc7048239074e356224ac4951ac635a640184e51091359e78586949ac706bc42e4d5f8b7a1a3a24ac4e3092935760ee9058892b209404280811006069c26d87eb10ae3c6469a84d509ae1f1c42a84e708fa1e0424a4d5990ce09b44304d578b6616d42db85ee9aa7171434a484b89ca137c4254d518e261cea6a7c7c90ce135361a1807f01060b546a24d4b80fe02040cc4d4986be3c3a40cc7c90e6e416237fc8030fd6041c40c465d8cba1bfa69fc3471a7d351e35f85f69a8b16fc13d47498e3e1d22361c31b0d8619c26a0c5250a9134fe0f8827c84f309e469f4d3b8ca234ea69fc01b029a34d442b46bd8d7a1f8269ec6c3063534ee18d86730d871b0c3e94c918c8e324269bc1c70d5109e613c84df100534d604280811a63121426b483f8056017c835876684f320bc00d8145025a09e40d388251076209e32882eb06a23daa13cc01b105e053405a8d310d1a1a1c1a5834506920da4042807f0026020c6958827107e20441a88e9b1bee08e412b889104f239b2698c07f010213f40cc4d2b8cc219da694c6611ee91d663a0875906ed349e7158e5d030a37fa099cfb90265074e0e981d50c81349603d828318a1348604d834b1fb11eb61c887ac9a3f32d48804d1b823a0c4a68cc6530d29344e76683df1db1344671483df1c49343e22783d69a1b1844220847484c30a5c1308d0b8396091a684c04300e91f6e3ed87c69a0f1534682cf110ce1340e1df80269a0313745cc4cfd8f1a167a67dc5f919f31afc3e74cf7989e3c1a67ac4130b6933ce0158421011d33c62648404847f)) (q (ReplayFast.packedGroup 6 0x2ad41af8a5e94af0d5c1a98a56a2b71d043f0515981e203cc320515785ea0caa8aac2e505c629328a9c819209d45462758bdea29f0d4c7a8514d891a134a8a5c64d184128fe338904f147d45261a98f0ea28f2f4c47284ab16e1451625688e0a2872c7425688bea283172489fc3571e1d44f63c88d6aa277228c25a8a06a27326c425a8898a26f2dac25a88dea26b12d446a510b8036442a899c9bf095a2262898cbcd095a237a897c9bf095226c2896cb6b09522f32895cb0709522c72894cbd111c612ac5b7454d8a9a0bf24d9c9af09ba26ca893c52515dd4496325864f1849448e3258651155d448612c8ceca23f170c7e2511d8d3a335273ac2df046939be109832e9ccf399c73a85991cdd446e1c883d4a23314942ce5117a11219ba88ac1311c8d444e7f38a76a22343c4185510f86ae0dd2886c5c919f63dca885c013024e352a884c5c70abd34066808bdaa20f08941975105856636b2881cdab0d2944061ab8fed1f7141268248bdea1ff12945e450fd89c229da390c7210a9143ee33286411daf14e476b453b8a76009a3edc64b0fb51c0e3818548a1f30a1c0648f9aa0531a8c81450f7a0b61c9639287e0a1eb12944df50f183d207dc01350ef89c22e7a876c48719bd43ae39e86d28e071c4c3814d258506349263ec65118f943a621d8404a1cf19bc7888d40a16b13844674d6786ee2caa3d9cd670f65409e1ab85c9204d1bde09d86f709f1312e62590b518a943962e48f58a1ab077486a50e38aba35027d3d0e11f4e1a62609c4eb09da304a4e0c4db1381239e27584ed11cd3d667ac90e18a4a167a86fc2e303ba1e5a86dccd305fd43662708b94a1af1cfc18d50d585c6374a869ca8711b604c45e450d1913a0f62867c5c30d1d4336250844d0a1543068608b61094e2312845c64f2115432e2588b6ea193121c32050c78b9241ea860c4a30962235285ec7d50096066285dc5c91f7142e615985f8a16f1c343d950b58b8e3132859c4e1141d42c68568beaa15f17247abcf571c1142b62708b9ca157112420a50a989c22e6283ec5c920f9429e83c8cf91efd1f563ea8198a14b17242fb50a3802e00941d950a1969a13845b24cfd99fa19c284fcbed095e2dc284dc2e30ca20c62848d091164128fe3268a3ea127289c50e84af140d42462578b06a11b1124286508b8a52171c8194f95a11a3e54845508f89b62f72846cbc717d612a45b2508b97a2128c5b750898c9619443268aa6946f14a42e3859e945728ac51b84e9146128ae27684eb1455231e25984a5095e231a842c0af037d232646484ad096a2dd2464c8c9095223a2841c199019a06fa83fc5c91c1136b66d686949a8f1f3c22c8d46a0fb0acc83dccfb209d41e62e585f6a0ef113c1e849d193a213744de4def83ba192c6f74fe19fc20c026f7d04f185b3c4c3e4861d1c092ed60ee8d071bde1c8630c872097572ed427084db17552ed661684dd176930362758c0c976f138426d8ba6975f2ebc26e84db176d2ebe61884e1175d14ee333853b0c8141d602380cf012d41ce27884eb183941c626d84e117612ece5d984dd185141be5dc8548982f13c460b4bb99e2219ba4bec04f076925665dc895909c225f25dcc4e509c62eda4bdc3571fae144c1bb8dab1edd254e4bd84e109c6254a58acbb9162a13944a04bb989c2138c49e497b976613944bd497fa0de2ee4272897ea0df1384271895aa0db31242708bba942b247c509ca1309ca248a48fc4e109c6247a492ca1509ca2492835c5cd201a3e9c68c50699506136c542506389ba253a830ca7709ba2a0a7a7c5bf1e9d258683084db09be2582830cbd509c6257a822d04517c1417658f905789ba2c42829c5c5055a1852828cbd909ba2e5a826cbe109ba2e7a825cbd709ba2e52418c357106134166828d6aa09313745ce5043a086137426d8b92a08b136c5f65043972213845ea4f4d9e9a403281fca1b09ba283a81ecffb204940ee2e686530d2531f6171908718f940e627289b8a06b283c2728920a06712a433987cf0e36157a818c1dd205f148c3268f12a05b14a42e6855ea0530b6c1c350279b5a3ee2811c667065d3f9e7f38f069d8b0b6c762501b89ca2e5280bc64d0ce1404e2928f46813f012404f501183ba403e17182fca01b14a42e6859ca01740244a784e112c1402627184e51725401e0248fd8a00b25ac2728b9ca0032c44272893e9fff0b4413b4ffd855a09da7fdc43f0a3d2cc63278b309ff30e842a04ff782ce32d27fac43f089618527f9c399088e10527f7c5cd1a313fb61cb87e49fd307d413b4fe785c641827f1caab05fe0b8c5274f6186863d827f0cf7b0ce930362768c0c8e4b192c3924fdd868632ea7edc35119ed3f5e1ab8cf69fa30084011824f017244027e4c0230032049a7e2c6430d3a1a3a7e0c487004d3ef683886729f770b4413f4fb98cae0d5c34a4fb58d4a147c22985f69c5f14a43268e2e9f670d4c8278f6511a13eb65558fab9ef6413a7abcf570fc13ea62e586c49f4b03d40bf4fa18f461ed42fb4f3f859a3cfa7cfc6530b961a4a7cccf9918013e766888db49f33172c5fc4c4b8b9217346254f978b9217345fd4bc589d613b45e24f95894a12bc5b04f91891219027c7c4f118313e362e686c49f0b3dc43384f839a26375a2a5c6430a953db6169827e9977190c65d4f699876) (ReplayFast.packedGroup 6 0x490235ec6431f2a0504096868b055240a432186bd20e5490623986148d7b190c848864721260b8c35e909ea47f007c05b8ef885bb06cc2c881b105ba01bc08086830c861a247ca91b320e6036c30a85c5220148f63238643212619144e681dd17e9440632190912202427a91dc6450f7948e61d88c94a46f190c5478c0b06be2b826c7c5051b1d48d65f284b311b948ce32186472463289c471810712d548be080868b0c8e352c37f4f0989c22e5a611d0d917c51af61ab86bc91ef190c7848c2291cf239c47b88fea1c7438c659522d8b7614dc2d74cfd8a52171c67e522b86a23c0c1ba8ffd846e3ff2914c2ad0e3d489e8ac8026a44b07743905095818a42528b8d171004d46d622891b4a44712141cf52218056431290fc67b0d1d254626e8950a43b0d7c1758338a43717242cf521989ca02422edc5db0add242e2ae890aa2bf18c48af5217968a2aec1af8a64a42b02fc03052138546093a908c44107ad345678183511a2936ae6d58866a41f036c28f4cf999f217f240dc88b1022077440d520d8056023248bc4dd122d482e0738134a413039c0b9520783a6091a902c25505060ae243cc1d30dbd0f9e1f38878a40700ac02f439587f2134219dc2eb06750cce0e2825306650bde012802305ee0e52900c283057d47fe37d86dca3fb0d2c2dd8fc4a3f7164c06540f581ea051a8fcc0d3037d13e6223839907b104be09784f8a3af16e48eb45d9887a17628fbc05700b20c728fac5f71d7e44628f9c0cb0469102e2df840a9ff703b40a44c2d8a063fec2684721985a185c3904c2d985a19c26ddc0c51b760182231c43308c543de25290f6a3e32d0c013811706190e8631d84d309ae0e8485551ef8892104a8f6c63f0c661282877d13313991e1e32390ee89f313e40b98fcd0f0d47ae2e58d48905f172c664855d0f220d3c3da882ea3d311641d3875d8bee1d742a351e78fbe1f8c3d186bf075e107c2fd51e59e1e46fc83d51e38b92341488c841d0bed46fe1a791bea1f310d40d290f8a3c30d3c101832aa3bf1c6c3f151dd86821e7a8edc34123b307e43cf51c3882213422aecf510aba33227d0c0c9086a3e6a38fc5250e261c7c8e185489edf3e842ce4ef7887210d421e8ef68f3341cc84f90912126195c3cc46bd8cae1af47b741938192064a862c05521890cc60d184912315092e1f0842506610756125824703aa16b272fc0f51cbd132e01684ca86fb0e041be868e8bdb16ac2f651d78a6216ba8e4d1c90ead475674583171d85474e0628060a3a3094404651cf9e4a47366d5917e9b1b0bac6c651cb840e15828e4c747238f0b9419d4cf999f219c2788ccc91e223dfa671cce300c1471617583510631470e87081d9046e09da8e0cfd904fd46fe15683869e7f0d0c79f4cc58ca633128b0c34922c10246060809081bb0fb406e471d81da1c728dec69d0ced3ebe02b8fae85a70f7c018805e800701740018176858b0b4c16280baa377013c7ae8122a373010403a4cbf868e32fa8dbc3470d1d313e178830c94f7313c33849319262139453d51b5853a43ca86dd0db22fd46ce0a08164a3632dac2578be6a35f38ac6eb81511c8d46b613f827d058a093a7b6c0931ed91e5675b8e731bfe1e5474551ab86a636b28d4c081010a135a8d3c143230212828d2c143065d45c657d9170a347020404282691081463e09e832e80030304000518386a627ca8bdc63d0c5e0cb243ec21303ad213642684dd10f922961a988a4a29713cc05d5073a3062a3a618c04f024d2f168398bc518612d2e69a8415004d2c0e5818b4aa19340940444f1b8cd2432232ac655229507fe0ff8f1aa1df0bb466f4191832240de2808cb48baf40dc2eb4f91a2f60222767c25306e93a6630c86969cd719947c84e699d423adc12a8dfe8d233af476786911da137d68778bec9be302148c74de79bce3a646fa82571cd5379e6f3825304b237c26f3cde704aa39a28d0c35706a626328cfc35306754676221850ca33713845885199823606fa8a6c17922990a5e14b824a9aeb12146ba5197852e0a742d75195852e091a44fc037113d464e0e5824ca32303d40a2518f8726009a8bcd17915ad106620c85330726155a8c6c0b9048d462e0708134a3130b5413f51878542093a86bd09f2112413c8c187c705c6435a1cfc39f082546160a3832ea3072a142578a709e370d2478d508da11a135a8c0c44d07a5324e32b8c9296072c0c1a88ab0a2ff0d4c1bb517d85da35d23c9c793065110562468179082a42ac26b441589a2134c20a81791e811e668078799192545ee7fa90249a7b192c69e8f729e373c6c5a1917a94d7199c57d864094af295c535517b82320c32580c351160123261c88b42918f231c4645179895e2b128bbcb2b06a62b828bac32f22e703e432051718cd23e428b7c5b30bbe091a8b6c119004d2d0e17782f1004d2bee17982f5004d2afe22184728d3323142598b648bab0a4c2ea46938d261a643298afb06a62d0a535cabf06be29aa60acc1106552f162768c1491d32f1447450cb91c6432c5f5516b9dba1a447605143a2862caa8b4c66909120bd4320509fa13e302a8b3c6691f01459657190591451458e0a08328a2c3046c189515f8c7e0caa848d091165523d61a98338917b0d4445e48e9978e13c45ea48e791ce23d427888e891ef23dc27488f2a2bb))) (q (q (ReplayFast.packedGroup 6 0x152e2df854a9b0305ec26b4bb9977235aa6b0cad509be24e268fc4e109ca24ea51fc083010a09b2436c27d10c7033c7ec47e9868e07c413b42e986a6440c8bf410585d2041417f47e786a647248bf478988961f0a3c1c643180d1c660698d088e1b086c2ca43bb8f220eec7024625818e03146b044b7a13a0afa0e4c1c303920bf21d2c65109de403a17dc61d05f90b2e068812d887e11d2085c12d0c8a190c323810b1146289c50f84b50595042e085812d216a042c2598643215a042a16ec45b1739042e085812d0c862fac46c84b50d32160c5f281090206405c3e4864517c62e4c291864317d6193442c885b1b0e3c4c1d282fb03b61ad484384dd0dc9042e085812d05ba12dc472864311c6413c3e98733035e22fc8bf88b8896f042c096810102a6055c386868b0332189418a84b68e1b032c647462599ce323c6588233046208ac6aa8d170f1234b225bd19119cd0b7609686450c86164416e88db11c623842c188dd0e32239216ec10302120b7425b8583179512de096864317a219145e492252266405c3e98733096e0ab4166837b228512de3228bc90c862f4480b87c90e8e40bc0ed82fb03b2361c291864d025a4894899885310a21a2c3448277046e2e3c1d2801115a630ec84384c509050b76096922f0b22042c32286430b060b746048bf717fe1784605902f244a076425b89ce8bc306b42a244b78c9a1a2c34482c304ee08dc1208cfd18090b762c886430b06042408183db0c8a0b744378bf5180e12dc5fe886d0b961e0c32985230bc21ab431285470f1e1c342af46258a46194c1c68d0d0f361e4484382fb19911786321864517ea0b9c2f042dd8b0616443228683209e1f1c785862517de2fcc7cf84e705b91896096922f0b22160c084810307b6042c313868b0d1237bc3128865138e218c3f3852517f21c840ec87e90b5e09dc2d9844b1e511fa611b8adb1f6606bc59247e7a09e1f243c887c70c96151c78982fb03b61b9c354c38d0d5200443b0848309ba0ea2312d04f0f9e1c6c32586270d12148c35e89cb0786157c2e28f97180216bc1208c42821704b432286471b16042c91984b50c4a041c4a385830b2225944b689690e33148c80b86bd8f9e1aee38d8d0c8c4b48cc32386451b160b2e5038583144228a451f85230f9e1c6c2c88d0d1449042e0968647114604b444b810b09c62362085c12d0596042c2c1857f0d06189428f920f0d7518962808b88821704b444b87e90fce48cc082810b0c8e19146c588dd0c9a148c33887c90f2233246c382fb03b6421c26f838d090600422eacaef119d151634184799b1e02ea165c64711aa25740838a18825b0b2c2a2812d0c8a189c34586830c861a2423c806f036a3e542ca8567046208cc1e7838719d209dc2d78ff30d7911e60808643034e05940da81b11f2a46cc24e813f04f2190c7ca86450c4e1a2c34186890b2a15b42b38559079e0f3423c80bb05920e1c67485af02f6347c6bf8d2d1b0635546a18cff1ae63bdc0cf85d48a8b189416580692476190c165812d0c4a01bc2a286450b2a1c646b8864517920e9c5c747199ae20f746bb86bb879e11d22a2cd710c4a0b2c096814f0c8a18ac321864716c22dbc5038b670e42076c2a282fb0b2a08ac11985591a5a459c6aa8a71050a19440bb86710e2a1c643e486f3210e12e426d80e5071a1aea6b3c3e107c6365247bc28502ed1896165862510971914401c3b11ae118960808c8f025a0b2c312814f0c8a190c32383e116c22dbc5038b0716ce018c8d986c70b2a29c43908fcf0ab21e640ed835502ee15b469646258c8a00b401d92388bc3076c6e94513843e08d2165c07302020b2c401807307b6053c6478d7f07da00b40318d770d9a145c37984b885970b2c096864311ee2f1c5e885831796405c3e38f0b17a6144c7cf43d981b209fa165c3db029e1914323851103520b2c05c85e10b0612e4379884b07b22f2c3128bc914322574429885107121934291810b020a1ad40ed8f12909701cc0808803893a0592169c0c705a5178634182dc85971a0c16582dd87da147a165c1a9036618a422680bb2352212c401412d825a06d42c8812d05ba053c32286230c52424c91f8d6701760b2c2f084a1027e05840d483b102f640dc77c8f2700323f646588cff1ae635c46478d5500660614062824a9acf1a0c282846b0a3d1786849812d0a02139c7c08d8121ae17142f081a92202190c8d886930fca1ccc32192371acd46c63218c0aa20344047ab915189be2f82880cf5712d9435e34182cb0d12185428c812ca12718945e9912b1f0235b41a98ad29b03188c3158d809f030dac7c0857f06da02e41eb4f818c4618ac7c09073854a0db2530c645076118963218bd0825b0b7431186430c5216447ca857f247e04b4250918119561134011862501751e663288a7a8d7b189c34485ad1a2e350c6b98d83247a16648d84625889a189413486bd034e05ea35ec2cb0c86188c31586830d12207c30a85c5054e0aa4195910120e504b62bf86431f2a1a0c3448647025a050435e8a610882113c30a82d105b648f43cc4a618c863e540a090730c8e424c096868b213e435c1a783572052424235ec6431f2a0504839923f0afe0b7431480bb14c232ac26892410b8a1af484f91511a9245e28a8c64322a22faa920c2dd247e02ec16586830d12) (ReplayFast.packedGroup 6 0x4b0624290370a024b02962c34b201534667858d188ee312143b851cf964a173459346fd887a1bf25f6cbed239e2a12961c939020e22e23b8c77109a14b0620184a0a557304414f8328a4f308a414f8274851b0a441468e7c8ee3121465a84030ee149b6780821f054e475a639c501185a31ca92ac3530fb5293e0bd9036935b26b45275217852a40da8e3c353238d4856319862b0c7218fc8d8520586be416a549c6510c962a4a623cbc5188d480e32992aa956f0a4490b443f887e2ada8fec0c12409064e21b8192882b008420a4f6d868a3db2000c19d000146b620e8406a317189c93647878d3e49522f5c6790f0d0c9619292788ae715cc2f551898cf247f28bec0bf2405102e16a840a8bdb00ac90a444b889617b2198c15306611956336865496f716fc5bd45db8b6e176a2f4c6690bd11a4e7048692a2eb0bd48ba516f868646b2894c5b722dd40ce3279032882b005420a47cd802a1f326bac64722f92df633d8d748cab192c32a4b7b868646225b9d135225113b65b98b7d09da2dea37ec6fd23153ba62d685b3089e3ba295fc0cd0ba5482e0cd920aa57b095490652bb854616ac59a526d8c5e18f431a926ca51b45fc7b8928ca5730d4495a4159826205626afc6451abd4ade1a5854aa56b0bac32e4cfb99f619c2959c5cb1e1d4ac610d8328a4ab197c33b4ddf8c8a377a88ac4ad222947168e287631e053ae6291855e9d4b17041a182cd1fd131d61a186a324a931ce90784750a3d1ee615985cb0f723e7a637c1dd1ba5260e623816b130531ae7528e0104aa3ae2633cc6718d617346374c678b92172c6334c6d98da31d42e38c72a4331c54355921901d54abe3c98144a55b47c408e8f78a55714a42e68560a553452c20780baa54f148c7cf92a5a3be3432951c5b30b5a4a8615185eea53f1a9464847b38f6617da3aec5cb0eb944d694f84a922694a7e46284ad16c143068608b6511b212ac5e3529d8b963d448ef8560934f3ddc4d3529b846a0a96152821ea5331a7c1a0929786164a563198676a527172c83d529189c226e2919c5b9246549861a79260a51f0bac84351ff806e0ea48ff808e85f707743c8873705f615226a9c5210c2e354c2d7528ba5161f4a946c4b31ee54a261a9864b2512473434b528b8e6645fa944c4e7196a059c3f34d6396da0e9c5cd454d85ca1532681cd630286340a943c89d07a14a1600b802102454a0e05881b8a503047c08c8ed6a4ff259446e8107144149f6066809ca4f717248705279854a0da293bc43f082549d61f6881ea4e7038c2654cf1887233c2938c21322cd49be11c8a36a2c7085c1b391628e93167c3a483388f0f16ec7ee453b85da1e1c29d4d31825634c2936c89d07a949ae3508aec9d6316cc225870898af2f1462b4dcb9b963ad41ef8eb09f7716fc0f98fba995f0d443cc4aed8cf232ba2efc5df15d949a61a0831299eb02e467a5267868247740268f78a4cb0bb408e830ea4c70bb46415261846e0ce20acc67502b21b043e8525f809a010c0b2525d85da459a92dc64b17c146be1a381f10f3d20ce1a082ed23ba20cc1c34e9b92d2041c5124a1b92be041c50d4c459d3631142598bc69e7b021422480ba9c1f1a143468386988b3a6c5e84c2b9c8a38a40a88dd4984b13a46124c0f981e13b46154c2f985e304c62248d389c2234a6dccf3d11c536d68d78db51c1e055c6dc4db582aa054c6da4f3d9e7a236292ccf4b0a19495e318863f0659495616a8386a4a716fc23a475d8a461d728dbc647236d49462e385f6a08f411c1b6524f8b82155a926c5c523ad098e90e9041047a098c0b94d3d86be0bac09884ad1a79492e11c921c904b16ec91682770b8a2092924c63d0c5e0caa63dc435034a1d3a45ec2a9017522de1a28c7a914b229445e835706be22da923c3411ef149160258df0a487179c2f7844b0b65490601883df226548fe1f68caaa47b0fb431b46f9838600bc89981e30df21b3a91dc0bb003e0f4a91bc14f028948ce2988556a1970e44865522f8892133c2095217862e08220b4c16909f1472625e8f26a367006403a51b183a6093a203c4330716101a2f5c2a7089e17aa8b9c0f722e5468e2fa82bca34301141d95133818e0182881c2530ec5440629b83a0a1970fa47594699a1961a6425a84af11b12c0e1858f79009a048a57ec4b317c52a8e2df82d10fd1298e591835315b1294690b8afd06a22a9a527caa3167e0d4457b49ad935a298c1af8ab8935b0d5c1a98a4e934b485c1ab835314a12666460898f13320d7c4d648c1a342265c1a889a4917b229445e88c0914b229445a4a5794ae2c0a86dcafb194120fe44c8915020e261a387c3fb0e1d1dd605f883e88c7107423185990eea430c20350d7809e04a2231c41d08c5229e06383e308ca42fc02f48a5914a229a526c35306ae2932285c50b212602ea856ca9115c60d445964d4b89ca2e5a08dc11b1a953d961598d149e7f3c1c7b28f029a7f01fc0418d3e9e4b170479f485781920cca424c85709ba212213dc0b506e209ea6d5cdab1e491ebe03f80830f5d424e33d80b723453ece03f80830d0a1a1c13e4e1784ae095470b4d9b810a020c6cd4d4580fe020c6a24f8195e616c277bc2e521b538163518c909aaf02dc05a80850106355a13dc07f0106022c1a182cd0ea21a1413d475186861d426cac1f122c1)) (q (ReplayFast.packedGroup 6 0x277a052c30d05e20c4c7bc8e29014202342018e5b01c60be4143819d092a04546fe8033030a03040008e9f0d5e342c74482a300b2051476e814f021a1ba405386e302e64724769408d811a029418981f1022902960528eb5011a38a472280e101420be41a382730f8a407c738804b1baa30ac76590950d923edc71e40a5811a39140508e291fd60c4c1878c8d068e0d04177901f232a30ac74f836f1d8202941148e88811b02847148dfd011a39c4189830f191a0d1c1a082f105de05ec72d8185015a3ad48ca8e9f04ae2434487891106a203ee1b78ec0815b38a46fe80a1011a0c3c178817b1cb60614319863f06260d041a38e4505f20734493408d83e238a4722808d1d6a09841108e9f1d1202b47e380a51d8102b61168c2a811b38a46fe803300ee391405082f9055a030404681cb0d5e342c36f82a31d1202c41408ec11dba068418b80ad1cb6061407d814f039a06ec1a086a5070d03ee07087d70dc102b67148e4501c202841ff8fc3061a0d040e68faf087610f4250408d9bfa38a472280a105f23a7c04681851cb605ec00a802301f60c341a081cd125208c436b80a11c520be474f808d030a396c0bd80fb061a0d040e68fc301fa03040198e4501c2015c6bb8d791baa02b41ed805f0d8e3f940c084cf1db6068c4658135087a123c0b48edc83033a7c12a8ed309f63b2c0fc8180815b3a7c71482f9011a061472d80a1015a05ea250cedb099e3b4a056cfc301f603f40118d771af21284056844d1e85128626786371956199425049298d9624a46728dd492531bb40708e3d1d96246e1f583b2839b053c8158c2a811b09540608e2900663914070808d0dae1bb44bb810c81d739c418780eb04ae0bbc75a91951d3d045604f80a186920c4c0f880a101d224a2050c349061a0bc418981831c520be46ea8055005a04547228c2b01c2043437483fb0d9a017467280a1017e3ad46fe8261044201fc74f8e8913d643c208ace29005a0d24186831319ae060c17c8279039a46440c7814f1bfa3b6448d917d0d923edc08a41cd86920c341788cd7246e335c13c8e291cb6038c03c802d00aa0d2418682f1062607340c182f9021a1ba44c180bf018a37f475a8049044209840138e891d3e27ae1c48d36930738a417c802d0306396c0718da70219246e1f0891b00a23b2a494c349061a0bc41898cd705f224a47148dfd0c6618fc0c1822d1d6a249c4bbc1531db124a62008e44924f038406080331aee35e408686e90dda3f9436b808d04aa3a7c35788791d120d94760491b87c2232476548cb80f60a0c80a44a7891e231c5c084a7119521f66338c6c90eb3fb47a847e7918e23c45bb84b118391dee0fa924e8e8b076482c47358a462bba37ec2430a7e21f2330c3510e8a4b1a035c06b0cc20d2c4b0433b89c22552035c661091e0d2c1a38511149a3c7c0358a4b06a21cd43bd87e713d61d1c19d86fd12be0d444f58747067613046d547e78ef625b432883511236353a37ec2eb0ca236840b58a1b05d236ac37e88268ef7249c60587e71b561dec26089768e6b01ac5268a4b06a20bac78f866106960d1c43a892705fe1cd4654833b1dee260a43ac06b149a32bc525406b949a0d1c035834b0cc224a45098875125e2a0c0b587e693d71d5c1bb491b8e8e0cec0b58be090eb27ac26f891a80d71a1c6958a4b149a19841a5834300d62c54273917f0eae1d543a38f0b1c0e3a644b5877b82d62f7a282c353043b0ddc7b8904e80d70d0c3bd8a3502020d2c0a0868d0366059443a8a9b0c7a47b428280bb00d60e6477492ab058e087251ac34b0cc228d45f6d15112d928d65258a4d162a1a1c69584e70cc20d2c1a38a34962b1dec0a0834323da2a6a3bdc6610ef64132565c8e512da041c514477b868e0d2c5268a4b162a2fb4918877b09ce2b2a5f6ca4b149a0d1c1a583430cc22c543438a3509ce24da51acef717da2482493ca3509be249a5f6c35309be28d48e68f7c962b1a1c6954b138046006409440ff8c7a18ec0a180fe9537320c8399166949b0d0c1a58661127f24fc26f84e5162524f62f2856e843b0b0c118827480d705041a1893d24be01ac01f9181043a0ca47e392c8927b02d457d893c949719841a58d60876f01442aa83b69253292c26f892894272a6c26f89328def01e426484390ded250e0f381f3004d24ae962892b128525067ae90d6927b19a47ea90da92570d7c49548d79436235a450c93d2586228249ec10713e924de90781b89247137c5ef491fa0c6257a3bdc34b0d161a04343868d241e39e2330c6870cc20d2c81b84030a020d8c24284a10a3e199491f46618cc20d0c1a583470ef625fc48f84e312b224e4944893e8ef70d1c1a58a13069624f44918669068619841a5897f16422fac5428a4d17da139c65a81670ef5248e96592cd12460d0c1a58b149247248c1a583471429248e1a5892309c624da491c4851246134c2738941159747347034941869624f668f8aca92770d4c562492382ce4b4427392cd25960d0c1a583471246138c272893d12762c8249ec347143924ee82a8aca924724f4491893b128241567039055238d24f6270893d124224de2709289126d3a6659583531d32467a968c34b08064b3e24284a0a59b19841a58958a5970d2c4bf52c9982209d2963c35106754b161a98351126519861a592c50cc2) (q (ReplayFast.packedGroup 6 0x406e0798c30942717045095019895e2fa264bc349192d3ffe26f84e517513fde5028feb89ca24727eac6450cf214c48b448e791ce3b7a7decad3094a2b5a7dbc669234d0cee19d8be49f5f134c4b04df98a6604326a5cdf91791258e80d896298532f2c25688dc92cb352c4b2433b89c60cea0c0c18118513dc638e83289e6f406404441d583aa16c2786c2ed06593c0e767832e9def362c0ee883e9dd743fc5f14ecf85da051c076830c9d9311ac05d4e99914612b450c4e7997a612b44724e3d824a38aa70bcbe909c22e6a6fdc1b70175140e28180ba9bf312b446d453b8cce086c6f686471b1a14ea6f6c2f5231d334e82c8cd320bd36e61a986c49b570bb49238ccb01da0cba6d3d175230936360fb9264999743c48ee4cb59f72414c8874b75890e43ea5b2c5a71db125365ac84e512992c3642b85f696170ab48874b09825e2dba413c34120511de628092ce825f2f0c85081af025d198620885ac887b13b427584f116e904be538865101fa2dc4562812f087a42445868ccb0ce643dc27384eb0f922c2458587471b1a32d221ecb6521ee2d846d584e709d619847fb8b6285d308dc2df834b1ffd04be5628a7116e2060c0d48b07118a36ac69e851105d619445a682e9104e198426e843d0ef204ba6bcc5c91ab308e47ac4d4fa21a094c93d4d47859a47cc7b04ac38ec6426a54dc1af034e1a62549c5c9153529d6338904f0ca229d22f2c5e30bca02ea539c6370add074e0e9824c928b2a4c4a24949898e1682303c60704e925164a484dd128924b649684df14e5252e4a584e509c62d4a4a5c94b09c2251249ac93509ca2b0a69bc2c30f81347e05981b899fb07042da4ac7958e32a66548421083a37e2654cec9085237ea563cdfd1da6109476541999f0e066240cc819158d320e58284e11619282650484e1140931b60a6816498cf0acc67d4c45a322420a615c63f250d305e9428310819f033c04e4bdf83b233223cdc7a30f352f0e4a384e516992de60ec8d4096ef08e43a44b3386a20dda58ac2370b5d2a6e35f92290bf12a4e27284df16a129363da90b89497122c8e180268fcf07a4878853d0919129e25387e6947308dc9264a378b761a3a51ac11f22d928ce6a3866e945b03b40a34a2ba2e6051a50dc529221105662568158942707f413f49eb82ce4b1a4efc5c72171260e0538413097a05ca4bbc5011ab11e9620f87a492770d447678f02925719342e38cfa925303147de4927a3aa391a488c6a11219243e291854719863432486c5bf236d232e2d685b30546481a40cc4e115851ffe2e3816982d217da3fdd0f513851ec60118cd70f621e7a3fcc081017506f651581bd14651f5e341851e8f8b0fac266c0450fb10e7e2668449073d1e862e48bc28f1b193c549477b80f601dc03e8dec8dc73c6c8b846d9988a36e2246c67b0c82122e246848b004d169e77085f51d6d143e2728b9a89ab172477a4465886e17d423244a181b20dfc16f44958a6224f495143fb8f221e8c6b58423075d0e263268cfc86df14c43bd43259e0216ba139c3470929099e0418eea84c301e43d041cd8922482a0deca3909e228b20c0cc17189105c627584e916f105a620e859c8277206433741159e0e3c347dc41139efe1e3451b410da3023cda07dc041244d03de29e84110b6903ae03985948017103c00540c18c76169c26b40ad89ca2e7a052c4e5171d02864548a81095a2a3a046ce171bc1002e28184d4800338a417c80a1011a100c72d80e3014a0d1c1a0800b062a0bb464681151bfa00cc0c28001021a1ba41fd80a71f9e03041338325015a3a7a060c18501c601e4760819d16661b6474f84bd04c21abc68582a31d6a3a2419580b905023b7406080590cd204ec287843d1db500062018e5b030a053c2018e5b1e764a0c0dc8dd51a1602f406c8e9f1d6a000495e8ec10dae0c9480e80ad8b1a3a22005c0a506820d1c050808d0806396c17c8e2901d6008401180f7061e04546fe800b029e02b49418368815b100c72d81850066038c05687050dda044a056c4031cb63b040ce892b02e1002e0c2803301c6043437480a7001603ec75a400b830a038c019810d0dda1ba405380c1015a095474f86af1a161b7c1518e891d823b7402c819d001610f421d86d91db63b4c25e91ee81d702941a08687014202342018e5b1c5203ac0c28dfd019a06f40a6849d0a3d03f6583893b215903ae0528341011a02840a2814f01d601643ff87fb0ff23a241a883251d8103ae0528341068e38a4050808d0806396c07182f901d60c3c08a8dfd006603f408680ad0dd21bb4053814d01f63ad412a8e9f0396342c36f82a31d823b740ce800b087a127476d40fb84c203ea075c0a506820d1c71480a1011a100c72d80e305f20c0c1778e710072043437483fb014e1b340758dfd203e375484a8eb5232a03ee74f8b3301f503ae71482f9014202342018e5b01c639c401c810d0dda1b5c052834701fa03ac05640a59c52028404684031cb60be47bc8313061a09e417880a51d6a3fac13082211bfa3a7c7448033030a071c02c8169071243c20b4c0e300f21ad41fd9237021903f605f84011ba9029618981f1014902b6071818513bd02967bc830d05e202340528ec1028a053c319863f062638a405084031cb6038c17c8d771af2045443c8dfd1d3e00cc0c280c104aa) (ReplayFast.packedGroup 6 0xcce25f82ed0cce086c195832f069e019432390470666051c6d380ed0a4232340ec90ff224a41bc6c98b3c8667160c19944bf80ca448c33887c90e8e272c5464177807a05da0c4c4b511c101962c181890cce0bb410d832b069e019478c9167097e1fcc0568f5f1f751fce33681b51f2912fe176866704360cac19784bf191a419c0af8234897f199c10d82ed065612fc29dc0b506d912fe176866704360cac8238ded0a760e6c878425d84ba2dc2032c18905da199c10d832b065e0d3c2c18647116224c41a091dd24ce3b3c3e691930fe63d7c3ed88eb1f0e2524042887b097e01923f9d1dd03b20bb4333821b06560cbc1a08ecf0c960d3c4a48843096a1fcc87187ee9087211487188429293199c10d83cd1b5524c645882ed0cce086c195832f069e191c8238333145603d40a3863b0a4214e407681d306da323489a80b903b23dcc7af87db0f92139c3c884d31cda152403284bf18650cce176866704360cac8239067103a0db419980b5028522c6176866704360cbc32388b1068247749338ecf0f9a4134475c67b1a6a121487d48bb896a2392458c2ed0cce086c195832f208e0d3c3239067103a0db405a833303b2050c5158521226a1c0c6c98b3e82870bb4333821b065e191c0a190ed21e10cce64691b9046906262c1866d161225240c48333115706d444dc1a720150cce1998b4709522f8454043338f1a0ccc12e866f0f921e440da906d2016301419fcb7922c10cce4f1825d89522f4a0c4c9490b0622c43c6866d1612226c33787c70e7e062419983410d4a06bc12e8a5312610cce3c6889b0cde1f4c3998333132a226c199919e8313226c4f18c0515220d043c6866f0f921d1c3948967031109767af91bf221906263528c1f1206276c57b813105d608e469d833f069e06bc1c38981055a062412e489b895212d447988bb1156226c47588ed05d60d7c11c85c90a4a1d22458c9490b06231c3c6866f0f8e1cfc3e487a312f622c41b9899f15162a1c886927b21ce094c4c9499f933e294e8a088de933f2c3469e497b93c60d048368c051522259e3c690e717a623940ec91151ff60c4a458c78d0cde1f4c39987c71e160ccc4b38a9d1162299c9468a5292cf259c59b8b2f240a2af24b3cfdb12f62c044cf494992922f6c4b34b47968e2a2c199cf730f921e8c3258f5f0b9244344d6899921c20ad487382b304720cca5edc1b517b6192c5f08a871492264c5458a5f06a635e25f0c64b17c22c9c4e48f8516012f8632585c917c244fc55a89a922ba35625f0c9ad1e1d2f6e5718c05139e2a4411c8f65036a2cb24b3c9490b0619b4584906921ca0d045f08f73035e1f243c887a312ce24c44c98a871a9e35024b3cf730f921d1c0d786a506e645b45868add12ce410426f8167206e2f6a8b6d1e50b922fc25f0ca910ca219bc3e487470f462fdc6028ae3139e0bac11c85a1067e0fe4263836317c143964f18f730fa61ccc872915b132b294c8d38994a1cb278c5a3cf730f9243948cf49e39522194433787c90fa6439439989e316022d1a8add171132543963a3918ea0d312d489c89d1226e22a445c88e5047219441af90e49293191c4a4900b0692330431c81a70cda47024a4d00b12922034578c3cd12d9252680583490b0619b434c86470d4e45b44a44ae783ee013c1894949a2b641a44e086510cde1f243e987470f461ccc5738bab1292393c55a4ae796463cfc57884db15cd470635390cea34f299c82fc2b320bd2c061598375221e2c028cfcadd1fb62c9a8c7d159022a305a8b9c3531ebd45c652f907d152145b633d90ce92930bac7218239067e252458f5169935226744df92b91131456e4e08bab04722b5426d8ad6961b194433787cf0d7e1f243d190e70a4a3d7c2e4910d24360d7c586514195ba2f341af92b4a153172485c4c0192ea3eec800914101592ede5a18c009767456c6594715976e2eca373c10302ed14b608a8bf682ef1cfc098865d063a070c14881770e2a1ab4296847f0dcd04562e4811483df07bc5d64be7a1522f9a8accc0515c62cb472189cea223233c2568b8e8ce7237417188650ca230a47f38e350ce600e43e487c70e7e47dc5e581030262197418e81c3052205dc38a86ad0a5a11fc8434c01a3e2008488849cb980230244e5924b15bd45462e68114a28b3f5c604510983ee04749344c17982e2cb287fd145179d43f654284b31151247e48f84e521ef137c5c84fbb92ce13945cc4dd19c7e05546e84c0d850a36ea0c0cc0d03012a86328864d15413e3e1a580951f75294600b81e7238126964d28a50981f2a1c5f889c51c862c8a275cc0f09d63e3a57ecafd11b504ae1ff812b061922de2de8645116d42ce8598a1ca1eb43f4542496da1b607dc0f4896ca1b70d244468313023e2d0a4b6c349146a2d0c18640ad815a25b260bc9a9156a492c5934bad85de305a4baca7709ca24ba4abcbad12ae13744ba4bad89ca137c5d6496983f24582499ca7f09ca24ca34ac64b0d29143e287896892bb0d5c65940a5895202944ae509b89522f22841c3b11d9941ce1b589ad1d85418e11c8f3e9a7b236c5e48d3d15b1274625a88da938327044e85055827a37b41118164a0a74564091448989123eda815c6a51e2d3c267f983629c7b06bc71e4be59e122f925f4cbe90966238280fc1fb03d6009a1cac4e70729)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c45f7915117ed17c678387cf0e361f243c883470ca2449c5cb8af117360b442df871f0b9a2e7a2e7cb6922a22dc2296c48300ca149c2e785910a5a2fca2e7cf070f9e1afc3e487a300ca19442928bb90b22451408a8b9f0ffe2ffa293c65116462c94292866f0f921f3c3c887a30d7e35ac5889127160e16443ff8b2889870efc5a144838ca2042433787c90fa61cdc39984830986149c4338bf68a4f194433787c70e7e1f243d187470e6e1e442478d6b1a8213144c38e4313e91316808828e89872c8c4d4901113fd120e08484830a4e130c5ca84e120963c245f144c3891e194433787c90f2235046b582510f8e1cfc3d187470e6e0564147c03d13c2149432882e31ece076c63e91f7071a039435b86b521021b9426184c522321684963828f20c9149e241907307b6194433787c70e7e1f243d187370f22123c29289e11ad635042938591144a04545144527807a19441718f6703b631f48fb80e50d51120e328866f0f921e445918b11224e2c1c2c88b29161a2cb2102c2d10b7e2cba084c1091516042433a87c70e7e2c9c46f8bcd25722b720adc5cd152104260ad8109040a15e42c38a7115022a248458a8c863b27a45438311a44a264a102c10902b619d43e4879114e22a1c0bbd12714ed056e5bc8f070f9e1afc3e487a30f220814032831102ee2d1c0ad43118b0e0c745bc8f070f921d1c0848311181e2b62188c65106222ee218ec20500ca04241a381f10b7e0b44551827f046e032c002831d1222402a18ec3470b7e09fc06580051e0e1f243d18b3f17ca14a42cf85cd1be908161028f070f921d1c18e918f09050c76084820509063c1c3e7871b0ca20c742bc81f5160219cc510448391c22d1c5e7431d840a19b408489950b2908160848b791e0e1f1c39f87cf0e361f243d186510be615fc2c3831d21ce14945dc89e1007a08140928e2b24fe24842e782e303b6489463e8ef723ee0e3407282d10d6e3adc35c82bd204224a46ff80cb1bad0816328831d17720814188431d91b62d1c5e443119e0e1f1c39f87c90e8e19b458491691c860cca102c3b11d9a35ec6be8e39069642843738e470be2434a0acc9cb140d04260848a810c9e04242c88a8d02b2162c54341598cea1f243d18bb914ee108c88c85c9152104260ac88d516f23c1c3e487910f461f3c35f8159021201942c88177979e2f2c29489df071224ac4df8237055a1fa45c785c10ffe35ac5e4410982b23c1c3e487371432403c7b38109020605dc2c58bc882ef214c42886510a4a2ee40ed8c7d071a00445c784dd090505665bc8f070f9e1afc3e487a30f22149c03281590b22056e46e88e10a52277c1c4892b113208dc15687e9119e17043ff8d6b11b505665bc852700ca0f6c2c8858b1e0e1f3c35f87c70e7e4ae40ad817702b1056e1a3899d15be277c56d41599e0e1f1c39f92b915b619440ad8e2f17e60b8487381d9062204040ac41779e0e1f1c39f86510c3e12048fb820510ca2fbc87381771771081632881311e0e1f1c39f861f063a11fc24087d10d82056c102886917e62c0c873802f125228f2293c58316f23c1c3e7871b0ca20f6c2c8852711ba286c47045279e0e1f1c39f86511742056c43285271441056e0988f070f8e1cfc95c87d10d821f3c35f871b0ca214a42e789df0712171c9288561040a4194391815902b61b2c0169132974304c45128c9318112de652f88bf163a2d1e0a59114967f191c64b4b378b8e0ebc20f85f692df25bc27284df174125be4a8896e8b9f14a42e791ca8a4f1f2439b87c7201e149c7b34b2f84ee09fc78091f29607364c18b815a960314a41c485c7125608dc2b082ad04ea080c8f94af18b8e3ae2125c0bf049514be2978df8825f19b409747b186921ec2232c0c908c92af605f92bc89430a6c2504a9d8d3e1d4220ac02308292a4e2e391e694cf072c36f4a539d6216ba231c43308c528f602a8ce28bd3008c2f44a3b85da2c0a125c037049528060ab927293c730a45fe48799f6221e2265c157099526064c089cc8cb3196450d41ff83fe436a4cac0650cda15fc2bc8b09132a15644f18a0117e614b45914a018ca219d43e487a30f221f1c6a089e1224e38d44678527171d278e5f883b11d9a052c2f88e46932b19d43e48791144626544e5d127141d1b9e7fd8c448a4f00e439f82e323ee1b9a1d1c3a30a4e151a490c1251c56248445189e91432061c88a91911cb9267e22c8f04932b28f44f68a3b022a28024c0c9b1095e270a4bdc04f15fd25267fd814905e23222475c1f111d62bfa2eac8bf096a2c1a256c8b9095a2b4a10cc219058608d2032c57f00ca17546ca894912cf06d4805494980ca46bc2ea8d950fe517c61d385f114ed24c61d38b988be3233c0988b8e8bab01942ea81f104e60b3447583470be22bfa475c047008249e411a48b1879a2d0a43dc27f04fa21ae161824e8bab21ac0328cbf235e18fc2bf87f30baa2bc22f8c2730b06047c2b685f090d719b42c18b7300ca15e41d882730afe46bc58487f3023e15b42f8823301ba3e0a2f8ccbf03e208d406580750be202c490a4845a09e2a4c3e74843874e233a032c57900c91fce600850e8bab46a442440658afe019225fd13713a212d429285d486670e9c5644065897e0ccc78c80650a1d0cce03284bf0cce0bb410d832f06660d04767886b1291) (ReplayFast.packedGroup 6 0x2452252c58309f112061ca84e5122d0e5648984df13750de6327925b09be254219fccdf1dae29aa0f1c64d0c962ffa084d00d072a40ea008c1090022078c0d4897485af076439041e3802243d2089c35f1ea1004608980111f75044e08481a900222f9a082c08300fe09f2008c113021200440d487ff067d0046008833f03c6041408940118b0e0b5c3f981091b2a004216bc01102260b5c35085bf0ca20cfc33887d30e661f1c785904d236e32d41b58f36820b194433887c71e161f243a38105097e4132082d03713d61c7a008c33f022604240d4814f12c640d40088104867f40043e88112822b0e9c58341138226194424186710f921d1c08a89c31c862b5a08ac6510ce21f243a384e11041044e80581091b2a04240f18113029e120c08a833f0b82194433887d30e661f243a3806b0cda28745c983a509ba07645ea922b094a45e219fc109029e044c0f181150cda12bc2708b4d094a410a08ac115216600445f14115a166004486c4113a016044c2418109022a25a419f41158212060c241814f06f2161c70b81151be9044e80581091b2a42cc0f1806b0902161c1d281d90b82044a1bcd0b306f2308a252c5c100d6191433d868f0b0a1a9a0f1c109094a06a40f185870fe5149e4a284a912dd129625285270ca21ad433887c90e8e1fec7218fbc83c7129429381e30d6a04242e781a90fff194433887c90e8e1ffc27288219372390c56447ff922a390c49c45cf8ca23bac2928f1303b2458480544a58b9e12943f9471f95be42ec57145cf83c604246ca81768a4f149c0f186b500ca173a293c7d10a4d1c3e1a4900a8a4f402c387852703c51c3e0f186b502121c3c805833f867e1c7a387d00b094b04246ca81e2851f2b142548ad283c7078c25240a5814a2f0a0f1c1e3051e04240d4870e8fd32f3c2548b6c8e1f19b42c58f9483c7078c252c4a50fe5078e3e881e2898b194433887d30e66393a0f1d00b094a0a3c2a186b50212053c0c184c52166385c0f1857917c91316859834b051e170425283a503b2044e2bc8e1717ca13147fe811283c7194433887cf0d7e277c0f144c597ca24ac70b41e383c62672252c587051d11fe2708ac883c70e9432886710f921cdc7b3803905c61f1c39f874720c60d449638f3f0636039c0e281e30e1e043a147c109051e11fc81a81a91432129450e447f829e004477581a912c50d5684d8b66851f1ad408484c5206a04160a789630ca219c43e487371ece0e9401c87c70e7e0b8c8fb87d30e661e8c3a38525177227841bc90df03b631f4272810509be0a3c23f8b331b261ac41aa87230ede419487090e90b41131626287d183520422262c481142a120435a8109029e254c80483788903308c0c186b50212053c85983798ca2439c5dc803d0ce21f243d189e10a4a1f1c39f87470e6e0b8c7b381db18fa47dc262847f09020de238fcad920c62712373c0af016a0b7a372c5c9101505de1a385bf04e607c41688cbf023a09fc0bb8fd88d6b400408481a909051aa61af8f5e8a4f25a40844483a3362c8219fc6510cde1f243c8833e821304242418a8a897f0d5c3cc448382122c9c6578adc82130424241866d014243f4784906085770acc87f40118ca219c43e487371ece0e9401c87c70e7e0b8c8fb87a30a4a278468281db0576421c08284e509be0e3435a80110dca1bec25483a88907194424186710f8e3c2c29384bf0b0e1aa225fc6510ce21f243c881090dce12fc09746e78a4e120c32886710f8e3c2c2c886a991ca257447045278ca2120c0848caf096a19c43e38f0b0cda2c2457183571f7232cc2e68adf0afa2b6a241c66d0212450c2ea8b2d156a35241e391ce857700e433887c90f4614944f08d0503b6421c072838d057633aa16bc67b122105de2df80b105ae485413b415b8af207d42e0858b165d04262418a8b090625d4241810900ca056c0bb91170f921f3c3e387a30d7e3c2c29386e70d521f4493782b30e3d1f464cb89991ebd1b9e3738a548a4f263c5348a650a4e290a0bbc15b0212019424181768dcf2a9455783531fdd05de12891170f9e1afc3e38f0b02ee2a345448a49229e2a420bbc821104629a43608a6c82b7161c24181090dce05dc032899315122a1c524867504721f243d1815b21c105de35086471c720b442df867b06d63e42084c483021205dc8ad8a8c8d5326348548a58863b393c46041778b0e120c18e81098906042403586750f9e1c6c354817703ea17042bc858b165e0ab4546908916021c7e8868aa682ef042424186a9150e19d43e48791151a1c7c0bb812e8e3f2a442e485830be11b9e24190f48d5319d43e4879100d6161c35481d91a822a1a360c5c9221a3d7c83f90f90bed120e241810917ce3c2468046a98afe08122e7c96522a202b2296ce9b11c1120e29685cf09061aa42bc86510cde1f3c35f86c1022a273c4ef8bfe8d8330248a88bfa8d5314b432885cf0cde1f4c39987cf0e36120c08481f50b8215e4035858b165e0ab4328910f17fe2c04604467393522ca4592926f1569187e22e92508be3179c770452d8a5a19442e7866f0f9e1c6c24181f50af2162c5948b011649173e2c384828a4f08e408942058b220812241c48300ca149c2968f070f921d1c2e7915122b1173e4e38e4315b514b6328866f0f921d1c60b452789060194293852d0b9e)) (q (ReplayFast.packedGroup 6 0x378c48b47db8bda1b3c35c82bf23fa33ba384c4fd189e051237cceef07be3b9a29cc53907ba371c6e682551b5d18b633c85370c1739ac5ba80268af732ac6ce8c7e8aa71c2495145399b9e36cc12a8dc884e344e44e641ef8e3207ba04bc53904e2025c1a08313034e1c6229ccc4104e30d04138869f253219dc31685390aa632ea29cc2710d3e19dc94c857b0b020d04319830d012e06540d781a7218207641d884710c6e2b1c7c1896e881339442048dbc84e30d041388ae70fb109c629c834123b214e404b8da5011607fc29982710d0a07e42ab42718a72025c6d2808b03fe0064012860b035e3e542a183410fb607e42bc923319461ffc12682710452375c76c8e731d4237fc74582570df11f6e04b860b035e24a2305c097035e15ec2384539812e069c2bd85390c16165441086a512522c22305c6a508e114e62bd83410c8e025c0d38b73000a1a3c2ca8821101a25b4305822f03e20e1c2e181ab0a72009431b83cb12f1182e2bd8595012e20344b68539004a18dc2b3856d046a0b348ca88ee88b72e345ae845b170115ee2c383b106821a8c04b81a7035e43040028c910c160e1c3ed857b19aa24823edc3410d46025c0d381af21820014648860b070e1f6c66b857f12411f6e31b83410d46025c0d381af21820014648860b070e0d3c323860f0b3615fc7c183d519b20e6c26887da91df16d42e148ed91e623bc7af88ec92d7342c4c785b292a715a411a48dd8c6e254a463c6371a1e31fa206c40d01750de61bc866e904f209c0f4857f05491f6e5638b5d16be25ac3ed482184362372253c5c306f9128e25388c70945025e410834112f60c4c3238f550c7a010404b86790c66259c829497b846220824bcc6df117a16d2410c0970682191c4ac897912ce025c1a0897b132e47745d6882112ba48cc2ca49bf9d16055471d4997812e25e44bd81f10c6e343c8c585ad0b6a299c707497b92f225ec4cac56d0469263e1b88e0e931b16ec7b0497b83e207a404b89790c6e14dc2b3856f0b6a1b7c707497992ce025c1a082cd045e2eb47aa83130c7a465457f80190c6e41dc2da497387623e0a4b7cb5f16b62d5c4178b5492d72d7c5a884f1169d257634f85810ffd256e9198df104d925663518aec92ab11d42228ff1016e33f24a9cd0f0b6923de47b8dc307c23a4a47bc3e307ba37023f9cefd180d1ea692185ae8c130a8c12345ff8b5e16c404281c0812f0d042ff809703df310418940978682025c2ff8bad23ba07bc35182db0afe1ffa2ffc0970e32025c0f781f10b1e2dcc47b857f03ee089430485ff24fa1fcc6da84b68c1307bc04b8b73000a381228ec6090a3a1ea204bc341012e08c40b18312812f07bc351834105b615fc04b91dd03633d5417787fe812f07bc88481b103e2025c112858f036a3e542bf814f1a1e12de16d85f306e612da4a8cdc51d2a0f7c74b49299f2a3e0a491ce651bd2095c73e492190a20f5a48bc0c5057e427402e429185160a4c1488eaa922b44b460141ef83de3eea46ac5c111a907be1a0864712ce07bc1188f55062618e4319863d0082414a488c0230032048a2e3caff062507be2e3866d12ce2dcc1a0891103de01940fc8c9f23b63e2c4068aff0c7e013c65186850ffe0b2416c900b017630b488b83798f9e1c6c1bc4913816206ea001c0c5050a0ae439886cb203a000a488c66d00ca16522e3c3730b8d23de1a0894911e30bb441148e58cce0caa46ec34105da199c78148d5862604743238a1304ee3f6405891b0918315ac44e8f41250d13b61548370887b10f4276817117052266016802b1bc11ffe94d83868ff70d04323812315fe0bc40798f63045e19043e8c5d7070d12c62e487b289471f4425884a311e11f4647e84ab18391e1e76e8ed30b323a7a32fc1c3243223da32cc8c111a9171e1a087870ff61a942e38b732532197c33b45c78b8e17c41a0865905da199c10d8f028cb3252472388e317a204c454745c792261ffc2c087d11292226446e865915022f4c569835f05d6171a32cc1310cb123762f389111ed6392244cc8e5115222e41af82eb1131171e2c087ff1796171c4df479b95b208e44e24659951229244c986590f3649ba44cc5810ffe237444c85c78a52171c5bb49138fa22f3c60488e112922a3409885811223179c7cb8e488ff725641a0869f0cee4a5c32fc6330cbe1fec1864787836a1e1a475c2391399236e491896a8f0f1e1c4ac445788ae2efa3c3c3411eea1e1c31985e7061a058c46d8c4b1dc237644a583e122363b4246dc3410d3e4a647ba8633061a1e1c2f388db11d62e1c08e8341036207c4117809725220e1c7ad8c6a91d7117446f84a31796171c2388edc91bf11c476c48db86824a647ba8633061a058c08e8b6d029e236c0d881f1045e089404b84b691b7128c5e744b79dc2375c75b8e8b1bfe0a4c06284b7187d235660d8c5509e230ba460cc13184a30ba429c50d10a302e41b8447781b611da411c30b061a013479845f190fa17c2410c97b06251ffe1a082cd11d609ca3fdc04d0fe7048c01183d48fa30d048ee924705da198c51d80ed220d1c7e33481410ef11ad680c8b6c8b9f2e2425a894489bf19ec6ef437986f21c7c35a85cf205a137c4ad471f89ba13944bc902d12e51ad67ff89548c3f187c32c8ba28b9f2ec48168ba88b0b43dc4a744afa072) (ReplayFast.packedGroup 6 0x25521a0c8a5068112261ea918123d90d0637c8ddc85570e641e483cd254509ee1e98d9d195602e40ea42698b6e44a42d6422185be144a0ffc3d7231a2372045c08b036a226c0454097848e1ea2045c0010b220d040458647012e327c139830d0c7207fc35290ce83ff025c1a0808b062607dc923830d035e20345a182f10c7e247c07bc4111b01025e04581af068203dc51d801b0002022c3528097060e208c0ff836708de06dc3a180ba83ff0e1c110832881ef022c0d780f6824707640d840f7812e08c404b81f70116048c07980ef06821a9418381f90002191c07b83870bae160c2c9891f206e19ac94f87fb018219020d8c9630a1e25942ae80ac81ef08bc04bc08b0d4a00043238f550c7218cc31e81af20a601b404b83410f3e00042c181b0812f00043238f550c7a022c1a0879f04f618cc31c81af20a600641648097059209ec352846f0b061eec28f4097836e00041e180ba811700042c88001068214e4186859305e209a40f89247011607dc5a181f903d2025c4a482ab069e1b7c42885830f8607fc07b86d903b208c46da85990912234a0ffc3410a720c3415583ff248e0004134809710a625242c9863f09a61b640ff82311b690aae29c9247012e25240008341061a164c178826903e2022c0fb8b4303d215c42c1822f1c1e06ac28e824d0bce170c11282aa8b871b6410f892721e9147628e84111fbe06622b8c539012e0d0418682f10c7e05ec92c8fae812f0d0429c830d04d207c4923808b03ee025a07bc0f71f0e1f5229cc0010b2209a429c900b023215c441087870fd609a40fc81f10a7220842e187d10c8e0df2244c6550cde1f1c78587c90f221664476848920b6240a3f5c1f70ffe07c40f486df03ee355c665904301ee2ba45254787844a3dc22b8c00104d207a42c181f9102615c41df85408ae3204c1348787000207a40fb85390b061f441a78593060e07e40ec86470dc615c43f58c0717fa302c448888b0ca6438a3f5cbe9246a2bf43f5855d110d15c600081e903ee160c3e88593060e07e40ec8570902709a43c3800103d207dc29c900b0232160c3e883070c8e1ffc30547eb89661faa305cd570dc515c61a783410c8e2df43718d57070215c45d790710c16423a3ffc1c12126410a3e8c6790bce08bc00347878a7219a41348307044a0caa32cc53d0bfe3d042f7460b9ebe2eaa2ccc8fd11f623fc7d488f88ae3220c4438881105e221229cc53904d207c404581e903ee410c245829509e5156e29e85b48a3b14f428e44eb8a1213aa29cc26903e2022c0f4900b146a0efc000451d8b5a16cc151896a89e7423426944eb8cb23b7a25bcafd205e48d2253c40f09e51036206914a8913439c664890486e313ac61e84e918410b662758c4c854b2f1462b8c4709d2309a134c00107e200047aa859323ba2034177863f06820c4c13482350b060a9478088c9043e383c13b811f017206340ca84c30db214346f384d3138109a600091dd101a0b2416c900b21b60ef405d41ff8a12239a04bc4c30003025c0008341036e06d40fecd0900ea010418941e584ea09fc2dd91b0812f402c0d38001068207ba000c001035e07948ee8097045e19f41a087d0812f00040f2924703fa04649338097003a007c2bf8d9e812f00040f282ed012e19a4323924712da121c6cc818d09ae410a0fec1e5235e07948ed81e5012e0bb48ee864703fa02dc00f8669044a156c19741fd83ca499c17680970cd200043239247023225b478d853d072a1a7c253883283cb00040d781e50c720d04185867d045e1f420f2c00103ca09a40ff81fd1b4a203c1c890da84d31a8c48641ff901a0794000834112da07c4166802506e10796045800103ca07fc0128341012e069c38483cd091207e47c58c9f046a47b40c6926d089a3fcc1344489812e00040f2808b0682069c38481ab05923e2c05d844d23d907960f2858f03ca2c241a08001034e191c34c860f12e50e56323859516ea25b20f2c08b0002025c4b68d2903c90dc64ae8291846a15b42ca428b874e26e209bd14b208500a61d38b9280030d0480586a500021f4400083410c7208bc18540018002025c33482ed201600a41978341036a086c51d80d580461222014c341036a23c2000c341201604dc0da802911e6191c04b80d503f207dc000830d0c1614741a0900b0d4a0e1c1b88851055218542db900b036a1a9409187fb00463d22000c097201604dc06a81f703e20d0435281b70c8e00a480381b50e1223cc1c385f31e3e0dcc31f8633060e2d0c413887906e22c241c882a90a3a36d43ff84b704e2000429c413785b600a601481f10052402c1a0808b026e0c3417880971e3e07e487881e5879a165209bd00b026e022c01480971e3e07e43058594826f08bc014d00b012e0354166802881ab20341a083130d4a182c0d8402986fe0b241a0831320ea3d541779195201606dc40682f10c7a025c78f8511091e0be427e8295206e02ec1e7813719560f2444c8d9d2302087c6cf85b50ae200a42ca85431f76396440987871cce0164654839501aa37ac72a82911d3a030c37b40d58516079406a82570b32380247bc67b0cf24322479c3411a8a022a305c647132a013418381e90aca182a0d8c341036123be7228ec1062e3a22464c913043d226657388c88fff23dc4a84001913200046e58d11050a))) (q (q (ReplayFast.packedGroup 6 0x25b431f82ab05bb10440c684d6854f0a4415342ab823607f404590490f760aac134c9e321fe39e42e582688557418467b905c82df0dac0b742a784320884153823483fb00d40338f1f023618f46ab896d0032130c2ca85b90555046e01a81fd1982046c44682310b020c342c18b730c8e07dc08c81e9000a230216cc011209109a67878e78840b1f0452b41fd823600d40338583035207f44b680b707a107f600c85830b0215e417882ef01160dac08d803502920b741c8856d0ace2dcc493820514e6156c0fe85bb1a160c1c11880b10a3a0d02102c36b0022295c5548aad09aa2ac20fec2ef14e6156c2dd8247232a02c40fe899482df249c830411b806a046c1868119111a07dc0f48579197e019c78f808b0b0608c410285671b3600440b7420586d6191c31683950022295c2e8411b806a019c31f811b03cb46a416c83628237159c04580671e3e00d41e6896d1b3600444264067806a022c033811a82df020c1b58891102220d444a889314ae3332033c03500ce0814045816f04d2163c0f242698032008c01285b7044e17fc2088268840b15fc1024269848e02c47ef82688737148c2af8cc30a91078660188eb15c103f60f08f971f31019e01a839d05ba05bc045836b078203f41df83bd0b260fb4289801114ae21f40338ef085a32fbc5fb85cb17e503f601a816f05ba0f0404583cb05a216241cd80fd1bea385c5f28be70a5234348ef8f5081fb26b407e89a50a8e1e3c785871109b237d21e5c39d004a31fc2d685950d0a16ec69581fe87830e74045836b07820f341e5858108e23e5458485130022295c3f98eee8a270064011801f004a16b42ad85bb048e02c47ef82690a1a292a26ccbe70212410a168c08b00220dac52b859510fa25a434c8ef484d346640cc416f806a022c0b7811b92da046c842416f806a0b74012839d02de09a42c7808b03c909a62ed8269040b07c46ca820482df00d40b782d10b02179a168c593073a0b74227858125460f5c3428d2a82df00d41cd82dd01160dac0b780110bce295c1e083cd05a213620b7c39102de0dc60fc923282df00940b7839b073a0064011808b06d600d416e8089089e191c2b3859505223ca495183bf07e216ec33582d1046a3f7c44e830703310b7604282d9873225b2168c4d108a21432148c0b1016617ba139c5e7038216a42d180b50cb1089e29e826884330a7416f41e5802242c20f0cc091ed630120bbc37105b104ae4b2902f2009019e5f582dd180d00d6033879b01160a4465f81f104e618fc31e80350b0e15e42e0880f1b4a1e645db8393046e05dc951812b0166106c13f82ad200225d468a8d6082ef1e6c0f885c10f3232fc17786330c7218fc43588d4825704ac63f4035852207c401a8539201500d61488cbf05de07c4033803505a205dc2df8aa304fe09042bf82c70a2500d6805808b0f86160c148806701160dac1d88b090df215bc008822d0b2a32fc17786330c7218fc13981f10f36053c32382f90ab2078401a8e7683c307843e881e483c3058c10c403584a20b0c431824f1c063a9c01a81c503c21c2c3758fcf0d92223c61f8e91044e376a2b7c067052207c43cd85bb1a7e2edc2ca85bb0ade09fc3e8c2c7132915be2dd87d1073215ba3e8c2cf0bc91e66436827689b33e5428482a51de508b61168bf482574a8c228812b09b10a463cc858f0f32402c0458647052240123e6c5010ee11e66033808b0f36191c3cc858903f20c4c18581170c7e18e4319863d05de01b42b84799a016022c3cc87c38a1e400437c80ad12ea25942e581b1227e076429c90048f33022c2c0900520021be43cc89748f7742b48ae835306ae29223cdc1f71a351c26011801f08b5171e011845b88220f0e2458d8084fb3b9c7548c030f3608b61d38b9c81433bf422d406da46616e46f888ca80cf019c8058593011608b465f81f104e616442e3804700da401400885bb04fa09fc1e18237055a1c248a180a11a2a12b2384c8a920023f6c45c406d80ce164c11681f10b8e01b4045836b0f76295c38487868f77019c8058593045a07c413985c700da32fc2c8808b06d600442dd83c31ff61be43c343c38c7a18cc1e383c325464b047934291a4d60042116c08b0ae2402c116864724d508b60458067052207e411688a503b2160c0d842bb9212241c4858900845b0a44045836b0f761be40fc87c301161e1c11690051d863abc87782bb22851f0e3e681488f83450c05083571cf11eee14881f903b2022c03383c709b606c22ccc5e70b311e1e6e88ec289b726b452b902f13490a460458067175a171c036821fa5063cac11a8583043d06060c08c3709b63122033c29103fa019c11885c6891322cc45788ad0aba22d2148c291011602bc0dc429181160dac8058291197e07c4139853912221c2437c8ec316e647b4226918104321f044ca4291a0160a441868633237a022c148830d0c660dac80587091b6a22943c38b731d850d06584836b0b2a0f340a48b731b6a0d02148c911052207e418585791f7e1222148c91120160a4478f858107a91e1e3bc8b888523022c4888d1f1df2022c68f836b11ee4a0c32385951e5615942b5829103ee414a37cd001215a0d5c4ba45478a46151c39a833314ee0d4458845d78bce00442e1ca570b3321f476345718022401229cc69d252d147623a80b9048e) (ReplayFast.packedGroup 6 0x7a408f827d054e0aac7b98f7f18b90aae3e487cf0f8e1e8c35f8f0b05560aec59e8ab913562ce49378b3a85770aec62c8af522e6316a15dc2bb1112317c084c48b02110aee8a785cb21722682155cc5d18c62bdc4ed926f18c10a9e10c803505da22340f48cd7023e046478c808b052218c48d48a4b09ce2fdc3928bf70cda0b44349429185da022c32387e70a7634d40a3832c84fb022c0ec829104fa19bc87387c90fa61e443998cc918d2319457c89dd20be2d02148c1e903b2335c08f811905da191c14886490caa34d43f3429199ae047c08c82ed0116191c33787c90f8e1e443c085491992148430d8d5716fa292c273849318422c7492a8ae484fb185c381427b8cde439c3e4879119922fe2123d0511e22412a10cc03505da022c32382470432199c10d8065065619e429b853b1b4e3c6c40e836d18222df42f28cf484f3114495142738c9a439a134c99d156a2b8c56d82578b9642e2123c03505da022c32382190cce086c472806522ce19e429b864106da02e42c18c2a8433022c10c4227981203f46dc8ade844319cc593421f81fa42e44ce89c7229e273a10cc675042b1f1c78587cf0d7e02b4800850f12ca172c8a790b913390816045926324ba085c1b641ff9272139456441fd8a6216e403641f1863a0dda0f7c8570bf1079623d90b8823b047405641d39e1e048e4b285cb0a1d047684486710f8e3c2c4b2850f200235444ba411b9b02247a07dd0ff180d01b665583370b59019e3d08bbc806b019c2c8808b006a0d24033858f0ae200d41a380670d1a01b4038ccab04f60094113406d8afe019e0368593024607f40458035069201b42c5812300ce076437c81b080cf048c03680350692022c03380710235019e045806d006a0d24033807180e601c40dc4067806a0c14091806d0d1a0d1c1a486810116191c0e9866b03ca045c08e80fb0a7e019c86841d3806a048c0e9806d068e0d24346808b242e079408b811d01f614fc0338f2725450796942821e8247160c036411b806a0d1c346808b024503ee08d80fa83a314fc08d4123861e18f417780fb812e465c0f2406d811600d403680fb06921be40fc812282df16241d8406d80da00d4343816f03a107961538325046905be0e9806d01f6022c01a834718823c7c0b7406d81f6022c1b581e50bae00d41a386810d1a191c1d8853103de0c3c31f863305de0bc403641ef876203ec01a8347011607bc63f826d052208643578c41046907be0278ca483cb022c01a83490ae203ec1b8859481f7022c07d8581006a0d242b840fb806a0d1c346864710aa03ec0f481f7060607bc316863681f7191c01a868d068e14dc07d830f0c7e1a0431988cb05de15e404581d30b0221542cb855906d60d241d886f9040a079474881ff03e2182453941e586922c2437c81e50459081629b86af0ad216ba0f2c68d03ca29cc3c685c5040a2fcc1aa8a330d8a2eea102c3a7066629dc5c78b1109523f6a0f2c34907fe40dc0f241ff85e20bbc2ac8e91116200640f882470172293c20941f19cee3a9c0ff9103019e3aea07dc08b006a0d242bc86f906d60ec407d81f11d7907fe12b87631d4d07c61a4808b068e16042bc8b09023a045c18285370d1a21540f8821503ae08dc4b183a71ac60ccc1458a771eca2c420f8c0270b8e07964b183a70b0903ee2bc83b1006a0d1c04583490b022c2437c83050a6e0dac340868d0c8e4a1448881e503e2199407d86410d5e16cc2d785e3244507c65b98ee681f714dc42a808b0c8e199407d8235232e3caa0f2c22d12c6210c1d38333096a07946578b1083df14dc49e8d0b0b65079653e8d9314b9074e387803483a34a54187416f87ae0f5405c80b3004a088208dc1c104e6020c2ff406d8af248cc936806d012e01148cb823480cf02e405987a905be074411a40358236164403380350c8e046c935816f03f207c40d481d32326022c2c7836b0022295c0f241d380ce046c0e9846d0d42147c2808f1f0116191c93582d883a7022c0338f1f02de07e45848647023649ac0088a5706d60ec41168ebc82df00d4033811b0116191c935801106d60c2c31c86a11abe18cc2c78a5702de06a471c863f03a616440f2c3b116122dcc13e416f806a019c08d830b0b1e022c323926b002218fc0f290488237022c0b7801103de164c52b836b023616620f7c067006a06a403381ff0b1205bc045836b03de081465f87bb0ba2447a102c06703fe1a7494a41ff823605bc0fec5e7011600441b585c282df019c01a816f0d3a07f443b896c83fb00d40fe806702de164c4468f1f023607a465f853d03fd05be01a81fd061a046444681f91982022c08d8269029208144b68d570c7646a40b74205823233040a4866b111a07e404581f70c8e007c3f3816f8f7607641b58231044a1e1c15d820502dd09a6045803503fa0c3408c888d03ee07e40f481d919820dac08d826912da3d0413c83d30f760aac1f8878685571fd43fb87f10aba1fba134c3bf006a07f444681f7061a046400f867903f20e520fec067006a06a40fe811b0c7a0bbc15581f104d2164c0ff426982360aac17881f9060e07640fe814901160dac26d8e23062609a415d81531c7d0c4e08d830703f2076411882251b6a249c24442ab80ce14e415542579d4e39dc12b8e02840b081413442ab82360c4c01a863d1aae)) (q (ReplayFast.packedGroup 6 0x2940458647006a0bb4333821b0656411c03280c11b1a37b4075853b03d2122c19f40c180ca022c05280350cce0bb410d832b2046411c3238da701ea4402032c03500ca3c6408b4065814a00d433382ed043601948c2801b0f62236a052c0a50692022c323803505da3c6466b879f023e04640f480c103623c7c695867d210a1b8c1ce896c8183030403281e121623c2482441e18c8e022c03280c1006a46bc17680a50692476478c879f03d2464c0f08591165617c48778c0713c60acc5708b9d1806302c549914e83c3078482481e5216107861d8815d16e6078475641d7815e01d2060c0a50692022c32386790182075c01a820505da335c3cf811f023207a430590850381075e06080a50692019478f8035040a335c3cf8669023e04641489048818302941a48065011600d41768f1919ae1e7c08f811903d203044b681b12092122c16e41b18cc608948c240a5806a029488e900a82bb08b45b7413d812e02e42a9411b8426085c04b411780ca236a084c5af0b6214f420940a5a00a019603291af0069019603281f9006a04248ec868d014a155c31782ed111a022c0758217123e0e841b684030659029603281f9006a32348ec868105da223432380a5022e162c02787dd214618c46f8811a814b01940fc8035191a0bb4052410980ca00d40fc8c8d06e2013c2c582ed111a042408b90a30362256a084c2ed03f232341b880a58b1622348dd406580ca15fc323803505da075c05281d903d207dc084813d043207940ae4219a0862df41ce8b4a83cb2df47fc8362827b00d408481d7014a0764032820520163c242c885cf1f76258c1398964821302940fb81e903b2075c01a80650cda022c09e8f1903ca1a840848b7308da19b48a190ef13c612b48988e791a96147c1a985cd0472139c7d341098caa09ec82586550cde1f243e387a31e1609ec5f78bf710c204245f841e58caa19b436c8c2321ce2f9a09ec65503ae02940ec866d027a07945b98fbb21ce258a09ec08b03ae02940fb81e9006a01943238591044a08c480586a1043219ec09e83090c1e336428f413d84323fcc11186311b0204f40b2422385da0cac6f6853b0785029601a879f0d021a1c64682ed111a075c032866d0116191c2c880a50cd203ac10982170446091448885411aea091c34c893706da126465042479ac224fc5f6835317da3eec7c69050848b022c1b6926284472df47fc8d30814b01942c881d7006a3234176888d0432029448883d48433149c32a83791f75029601a82ed111a01942c880a5006a323408b8d8d05da22340eb808b0c8e08641fc8d810c6218ec6b482aa84333eec4b28f4d015907962c8806483af0194038c5910b6e01c2075c2ed111a03aa0d8c6af0dbe4654123832881ef17fc04181c10cc2009a060c53b1aae051c8bd4065806a0bb432380c10cce086c81180650cf214dc32080f70936369a07bc08b00ca19e410d86670c8e14dc8ba82ed06563c6429d80eb113a43c2075c2ed0656022c646906704f9030601a808b043203ac0f280c105da03dc44681d9036107462ae91e1198906c625b8f0902bb412c817905081ef0304045821901d6079407b81d9096e3c240d840f7811600d410c80eb03ca19a406082ed0c8e32343cf928512221a1c34085410c822df44b08497126d03ae01a8d8d0182179c176808b0c8e03ac334926324ba074429d881d0e9a084c0138007113903ae04580351e3203ac07b808b006a030478c80eb12c21e7c343895702ba114c28f84e7015a24fc150848082bb19540568d61127e3eec1a984b081d700d478c808b01d6057400d80850a763604112915e82bb030407581e9006a081432a8f191b1a0864245815d1fe636020aec1d9022e04f4438816506aa44b412e822306520d3c87187e881d700d40608d8d1e32022c33682ed191a045c07582450a7646a40ae925681d7084c075829720ce49240eb4245891636041fc9001015a3eec4b2850f201a41ac3d183530f6a09a20e8c2ed022e415418740c18cf2086401a82ed0116191c06081e5048a07a40fb860b0a7a0aa415382a903a20912154c24503ee00d404582190182079433482a919ae046414842a98c8e022c01a8219018207941768679048a07a40fb860b0a7a18ec0ec84b70a021f348d48d02848b022c01a80c105da1e7c4468687048a258449b84e7127e12044ab8bed05431ee44b24245806a3234176888d0116086406081e5242e402a0f2c66d1cf212b48a190ef21fe278c8a785cb03c9074604580f783b206c2060c0f703b2030401a8f19011606c66b0893f17da0d4c0d840f7818200d46c68f190cda022c646879f022e1a340e880f7012e084c15d896081ef085c8cb80eb81d608d2060c0351b1a09140f480f70612045c15080810106021405a80b71aae030457985fe8543363478c8709255903de0f48d8d1e323de434682a103a2355c0f4848b01ee43c2150c13d20aa05943178223012e0ca415482a10b5d091601a808b1e323634176866d0c8e32343cf81170d1a07446ab82ab0c62360420880270426075c122900b0577165403981b31ce90aae2468213182a075a153c84912d909f619782479dc608d210cc03505da022c10c8f190692223412386670436408c032832b1d9e19e429d8142848f00d41768219111a0764123808b006a086466b82ed111a) (q (ReplayFast.packedGroup 6 0x47dc358876f23ea172405641e580a6258c08e81f9244a00d40f289750ca219c471b87c90f9e20fc3a386bf0686209411b81ff243a02b20f2c11d036a00d4029903503ca2a846c584ef1fc50796844867112ca02b429186bc823b047489181b5006a14b45468e37144904762bf811c83c7007c20641418b7205020e7c6791195066601a81ce82d3067c37b415b8716118a0a1c8411495050605c8494827b060c45041378306235a08ec11d08163c0416d8b7b058e08d2091cdef206904762c88053025e00d44b1903512ca48941458d86822f1944548406586be019206cc5c902d1033e2e5880a81170e9c5b8402980522f8a029c579000b162c002866d0116014c2c386a7019e03641a584df2085036608b866d13021ad484880fd03c6319a045c58b011502961a9828e8117029404580d92316493a06cc08b2235029600285870116195433887cf0d7e036408b87e9225603f485c912e811700142c380d900a6029407e8f09011617041a581a9226e0464060907b055a09dc0f29050811706a404540a5814a161c06c8053000a00d408b85c106960474927863b0a6a14cc0a1887b221602547db8026823b3c241a58f5d035230c40cc80950fb1022e89b85d50232030483e913880a7001402986550b0e19c43e38f0b015a40042878965229e07fa029d00b000a161c0528053023a170491985310116048c68f8552824719a4960408b9faa14c49198a3f028219a42e0877901160eb40364053800a036409181370b16014a09bd00b0b7a001401a8645123e0d34075412381b2402c08ecf09123d014e336865500a644ac48a912f04ba1fa42e48c6681b3162c067c1fd2465014e32a82150cdd00162c580050cda2a6c8058005023a06d43368b731e12173a002c0050b0e047409182ad035e385c5f3910d1be900162bc8123059a402c09180d906fe1a9401a80a5026e259c09280cf0c8a0b2409e823304520014029915f2492056c48f8c2d1b11056e33489770c82212457d83c9017504f61148328826f402c09183830c8a154410841238af2047409e83450246170413b827f034e032c14f82348247048c08e8587026e19d43e487cf0f461c6c35f8e1717ce42845f28b370c3d04de08e8587024604dc707834f1c2e2f9c7af8df4826f048c052813d034e00d4322815b0aae18d4655837d068a492488581ab042e04da0adc123014a04f40d380350c8a3d74618854f068a42f40d58f871cfe2df411a832323da085c283850a827b402c091c1af023a00d409e85bd0b8206d40928e0f1f4649f42f38122827b04f448f4143828214ba09ec0a5027a191408e85570c7a18bc31a83a108060df4196413d835e050c2e0813c8287161c08e885d006a250485185e7049a06d4091cde7107e38cc09180ac823b029408e8143208628fc919858b1eba428c2dc85790b0e14c40ad898d012a329c07b82791495056e2dc85790b0e14c408d815a8287402c08ec5b90cf219148159233023a0b3409ec343257e09fa08ec5b90cf219148158531246628fc05285870b1615e4851811b028604f2052c0a5023a43d20f2c2370711047608e82690b7209ea052c0a52086162c0f2811d03d21054008834b09be3ecc111924f0b82428c8b79245012a122c0c784d683d307a40f280a503e219b408e834b0b0e1a9c26f41f18cda04740f29233147e19e42e080350c8a08842c5898d0af2428c7ae827283cb07a401a80a503ca04742bc80110cf622dc32886710f921f3c39b87a30d7e42cc8078e1717ce2f94495838903e2094c94841f192560e2459b81f683cb02942c381e5044e194433887c90e6e403c11c87d30e6607c4241423995be194433887d30e661f243a3824483d3029482141e58b0e15e40f4815b8b7215e42c5853124663d74851809701720b240f240a5823a09a43288247023a19e433887d30e661704322834b1ade02942c581a902b6175458580c0844f194433887c71e161f3c35f87c90e8e00d42c5857904fa089c11c8a031316285c4cf8a0c84fb290411c89f8814b191412385c1014a09f400884191ade02242768007859a001a13ec2470b8209ee91985310b1615e403640a5848e04742c3834b0b821914052801106d6137c2bc81e90a3606a48a68145124d09ce04a866b05ee009a123c11d048e09a60d78010848f161c2dc92330a62162c2bc81e91eba428c04b80b9232e079624a81e51be1091611c8b491276279211ccd4914724872113c9fb13ee35444f842238b8214d463c809522dd08867b6834b094e4aa4162824104ed087e5cf921d1591078648c84e51379047680581e1023a08662e0864506860846052891e83c3161c0f04205883e11820f0d00b0a1e078408e80ad1f7617248278f570f9e139c35f8fb483f300d481a41f784a626f20f4c5b90a623c0493682110f51078608e85790b16161c2dc92330a6228fc851926d03c2050e04b814305920796022823483c3161c2dc85310b1648cc8518579027906c6222845119350626693879482873d74851845b076504762bc85870239047e2b38f2718fd04660c48b6c822f19d43e38f0b0f9e1afc3e487a30442087c11340eb8d42487a060c8bb16e10296352921e8117090c52940658ca20bac3614035806a0bb4052821b00ca1994195808b0a760294176808b0cca086c1959047028603aa032c0a50b02) (ReplayFast.packedGroup 6 0x20fa09dc3151c3a388c709817d1c3d00863528751232a0084179879282731a943a882a081f3027c00180f9026f06bc09241339c5612b473c8fad1d3103e607c81af042e164c91882290b2638842378dfb0b2238a40d88c070bea38b207cc1af0153089400b409f80060fc400185830006164c04f82cd01521b641b9837f1d160c541948ec301ea39740be8ea10f7e4652054c229013f000c2c983db013e0d9c09982350db23adc6eb80a9145a04943c58e47004203e2054cdd71d6e0d9c1b980a91c560c9c016821f23a6427414f4133813e0d9c001859307b60dcc109876d0db23adc6eb8e470152049407cc0c51af60f6c14a859b035639746ff80bb06fa01e40cd802b0862431414482831dc23a842d292128153375c75b80c51c8e03e46da80a90346425c76f86cf0a1a110c22886b916ca0afa04fc0030b26027c8af8329046a03d40a381d909e6455c28486d90c923b7c1528177037a04ec7888ad8813f000c2c983db042e027c36c8ec31d6e375c72380c5050e068407c81250356063472e80bb0b3601e421892211bfd03e67238dd7062a36d47158ce501c204ca04fc59301ea051c07c84f30a121b6476f88e92089000e127821b048a04e47bb8373035e06dc1bf800301961c646208075002a05ec5b98188800709141b38139036e02ec1bf81af049e199c10f821b0ab23ddc1b98235013e094409b90230daa36d45b98dd71d6e000c74541378d4a03d438e814701f230b45b98e5d1c56083409e816b026d027e0d7809f04020054026817b16e6349c106424f827209147bb8367036e165405d846b19b2326a122c245027206dc1278075002a051c1158328849f04e47bb824f05b61652127c6a50ea206dc707824f05430ca411a814704f3008400a8200849f085c05d81b10b2a11ac76241399eee128c1278183068a09e409c85950ab2199c10d821f041b3a2c1b38373062a0dfc75b8285041a4074398829f01961c643ca429f9d163adc1428dd7046a031415c82511a163c54734413986ce060c1b982db03563adc05d81391bae032c38c8dff1ce62dec3bf829f05063a8209cc4311d6e1a8c2f98d7b06e6031409c8ea1053e09442df82c10762065c7fa872f1d9a37fc76a86ab09f50a7e35182a11f4504e6062805503060c5403d813905064804745872f0e5a1db4355874f1c8e2af40cd8dff031e397213cc24520521652127cf770946093c7a583d6849f199c10f824506ce09e475086df049e16ec2b38a7284f3086c7458373062a163480e8731078a06ec0668eb723fa37fa0a9cf9d02a509ce13c8d8a84d314b456585cb24fd01b62e085791d4a162c134827d22c6093c298806d06dd09a60fa85891e4a17042bc864508e202846a380cb0c0a084c10b829f1eda025413480d504e631e419186e2853f162434c9231024a38c20f1c48503c6141c8d884d3031e250c13a42978cd20a7a10ac653253905e60fa80530b8215e47528f251a8e0a5c04a8213042e122c279824f02f214c410a8026855314c41549232857719e42dc902a855741e428a8f9e83c30aac33787c71e161f3c35f871b03c225fc19d85cb214e3ea47cf85f908be11540d2885b10b22f1c15790152066158c80e852b04110aae327864d18310aa68518096842b16ec208821502b507b694081ed09190a9e29285c923d10a861a2838703560d9c0ea408d80fe004c041801d0102206c40882011c2a3844046833506fe386a038c57f00e10a7e17a91a483ab16dc05d85df1fea0752145c2f305150a5e28482a508e202842518efa852306bc802428f83ba0e6a086c53d021902860508c5308ae2e32145c1e70df909f6179927084f7192c5984279959614b42ae927e8487090c0ad42738cd203547e090cc84d34aa40f18b4a849b19e451b4247874e2c42122c21b0cce4ac48ab8146847307445f2421f80420bcc1099184842b09e42d64065806a01920add14d0285054e7128e211c3e38a47138e2d02a617d40ad4153819203146ea4065842a37d41238239048a08540fb81a7043e43f403284b32169019682787c90e6e3d9c46c8ad702a6019210fd04f0f8e1cfc3e4874704a20dcc1268e1721ea138410f8ac906be1aa48f58ac2849b413c3e3873f1e161f3c35f87c90e8e192c542915523ee385c42d8ad70d820d7c8f58ac32439091e10a90b2848b164410a81f7034e19b434c8543076208e47c7812f035601d47c181ab103d08e610a90b3244a089e94889c2844748944ce4215835e07de01a81f68423332468c878e83ff35347a78c750bba06dc45e41fd85ae005a0fbc01703e30764390903483cb160c539401783ca005c80080ad03d3413c3e9873322fe2b220f2c1e509ca02b4282893883cb005c80041df846e23d200bc0172015074e2918d0c81cb210c4624017836a005c0298962802f005c0f280e523ba1a940ef8751069e160c0e980ac802f079407291dd00a619b40ef86a5059a1d440db80170e1a08d200bc2cd058e01d44c68275002e461a0efc1df20690796029896303d2077c0f241e985b61a942df8d4d08160d0c3a881b714a233a48c385df08d63d3a0f2c0e523ba40d2072c1b501c9077e91284ae823b33a430340e580a604740f28963006a40d439081db03be25d47dd865105c614943388e37123e34143e487cf0f8e12f43d190870d7e1cfc4f080e5071a))))) (q (q (q (ReplayFast.packedGroup 6 0x399495d8e7c8007000c014866d006a42cc0a18139244a1f2461187370e8a014a014c1b101f200a4611406d8b920ce43a487270c2e1f946594029a162000c0ee80290e761c4c664858117c900a609c8d5d0005001e2c0858f153a179c00340038052089c6fa900b208619ec00192b71c2e17ac5f385c9013e43d432b83450d3e377c611852506e6160454e82cd034e2f941a78211042a01b408d81d9040608dc11a91fb04e9027e821867b20160d14001869f1bbe308c95b8e170bd610545f386430cc604e4849812b21660b943cb81d9153a0b340d381ab06ce027c0f1811c800700d40a187c90e8e1cdc09c900b068a42cc172905903b2093c85880d502861f2439b8139216641640ec82cd00a6308c82190931bea1f1c785867b20160d1470b814717ce16ec110801b0005051e3258cb302fa211206ac06501a900a60148483216204e42828df48117160c0454143a162413c6fa40d584d2308a014c22720860354014412b8cc637d4849900b06961e7c176812b03b208e209cc47f15ad04ae331834b0c861e7c7bc82ed009a07b2014ce1702562f9c2c08be50a5200a487a8df50d76195c3f18cb306be0d5c55a412b805216242c0900b025604e404a81f303ce056a04ac5bb069609fc27f8095048504e68498035055a04e423e8c231c2e43d48598df517ca195c17185cb0a46188209cc4d1081e34da095c4e71846385c87a8df517ca36dc7cf87df0fca1e443998df7084e219c5884029806a198c2c4802903b216046118e17216637d45f281d105c2374a014c581201600a46fa8e170b12308c1458be50a4634342e585bb06961c6c3af87e30f6e3e7c2fc84e7055a45340a1809504fd00a670b80290b12308a014cbe70cc6190c8058029082a079c0f981d90cf6424c6fa848b02560b8419f8238825700d43cb90b2805304ac6fa85c9027216046fa85430bce164c1d890a108e23b448b5845d005104e62c08df5254e2f92095c66320160d2c8338c11004209da08dc5251eb218643a440d5844e402c95b867b208502864628947020e281a04bcafb0f09023663d877280e31a141a5809307b101b665987e30d7e3d6487181ef0961009e32282ba804b21542f2401f8716109467890eb011d00761ed812322360f5490880230292102200dc1a7002d001600e801b0b0e15e40fa8a3f002600d4002806c803b006c2c5857903ea162400980051f2a046a00dc58b147e00d433c801d00063f5400d401d803a15e4463401d8b7214c42c3916304fa15e404b401b947e162c2c480130b0e15e400e901f006a19e451f80030af2006a00ec0050d32028200dc5b90a6219143348679090e3c6c00d8323027232ac0e7401b803219142c385b90a6228fc06a8669003a006c1948399072205ac2d6401d804e2bec737401b86ce16e42988679004a3c6c04b831f0271004e0388fc700e20d9c0d7801b002614c42dc858b0af208643d48d0b0551004e01a8679036a004c001807106ce06dc05d83cf0d4a01c41b381b5002600d433c8003003606dc05d8f1f1b1e165200dc01300e20d9c00d81ff036e3b2200dc01300e20d9c35281b703a9004e0da8071006a0074009801b035e28fc0908fc70256080400f858f002e20d437f808c82570d0c3d7401f80e206bc51f8013006a06d47e3801d06ce080400b81471b36007c2c9881b0256222a00fc0850106004c00d8121147e02dc057801f03ae0ed423a86ff02a5051e05b85ef0b06075c4a9407180e206d401a86790006020c00d8085028e0ca48bd85b30452383a038c1b7036a086c038829f0652085c22380ba853f06bc2019037036a086c7938070843700d400e86a50ea228fc009820100363c7c0d786ff0242386400b881a80e319a478f86a50ea206dc038821b0c7e18ac31e82f3039e16e470782c9232a16d423c85e50b29086e352875100e219a478f81b70656086c10b86af04da11e42ca42918eb21972108c5cd042109ce10983a484d307d4029424fa0524984205424585f6293210fc5fb083e1672109c1d900a5083632b8bb30631075e00981d683c3460c4fe41df819a401a0dec065002106061528065030106c601a90b28343072c01a8200831318740ef8d52828309b40a08d0a81130dac044417d869e383a0bcc1d9074905de2b38d0e82d715cc1129232827b10cc20e876a82771cf475f41379a3e0f5a099cb8501162d7a091c3d707aa02cc8d940218d0a19da001c0030b16000c2c481230042161c2bc8b73035e049409982691a1e3b82010c1230042000c2c48373094615e42c3813b019608cc1188f250f2a060c09b413b8006162409184a30b0e15e46eb800508e2155468990a0827307d46a341378caa19bc3e38f0b0f9e1afc18a8125026649fc565852d12960aac0f04123800616240918b73035e04949188e2a82471624251811b8b0e0282010c0030b16008207cc5892161008607c821b000616245b98125035e161c0bc8021043616242f885310b72046a050c0a111bd03e6001858b0436000c2c48b731c5600842c48b730436085c1099231035e161c2f885310b7205e404b4021844a0012001c09f026e00841f880028043000c04f80f900420dfc001809f01f200841a78583035e08d40ec859104e604cc00185930522027a010c6a50b260dcc0d783290ea203d409c8021027648c46c58acb0246) (ReplayFast.packedGroup 6 0x7340a2407580e636fc02080ef1ca6020474280091a5a34bc06a82d3086e1b1c7478fe502ea123c90540738082003c08e8073015e003c01180750161035e07980f1004602047428e8b1a5a34bc1ed83dd01ad01060408e851d16003c07383e1008236fa073c0811d0a003c00180af01ce3a3428c8e89019a01046df80290161039e14a8e531d16003c00481cd1e8a1b3409a80bd801e00240734041808202f209acdbf02c6047207cc00f006a2c4a073d17d01f237a2040c0e7001e0202014c0091d160f8c8be86d10e021b2435580bf00061444230843708663a3c7438085005204e474040e7801e02bc058839107d201d60768e3b01de394c0cd80f301e2037c74580091a5a34bc03a81351e8a1b346208dbf22fa0f8c06bce8908823d0a06ac00f0006144400480cd05a642fc3b5400f801e06546f440379cfa2af4740400f81aa36fc01580371d0a060c0018009031a06bc729800f1c761c74247903701ae3a24069814308423c9c74340d381a63a2206bc1a9017e015428880090a323c747468e8702d2132414087ed0882310a007c0090336003c28c8e8d1d16073437a8fcd241212f42648f1d1d0d003e073819b1b7e02fc02a807700123a2406b8fe5001e04d4219848f1d0e0fa431b40d79d1236fc00486c7012245f2007c19b00123f94053874f0dc2003c140835d062a0da474140d5806e3a1400180af035239fa01bc003006e030c05f8e891b7e01040d480d6806f3a2c0c180371c76063406a80030012092c743871d206e3c9a06ac0d51b7d00de0c68e5301ce066c01b8183085a023c36980a702e612f479384c71d0d051628c8e8c828745f405f816c824317cc30886031d023a3c1449020823736fc004806281f302bc20d40d581da01040af80d4819b02bc21480b1883637a204bc3071dc9020601a90d680eb123c24883d1089a3a32021c00905a61b4438086cd0de612e409e848f0085013e2e98de8808718dc743401f85a610741c586ef0d910026057814f009e36fc74589bf02ae387427e8075001206fc7bb8698801300d40048e89009e36fc4df8e8b02ae387438e8075015e053c0768081030609bc81b85191d1a394c0218de9005602fc7e48c311d0a007c93b8e86810306e4000812480eb013c6df89bf1d16055c70e80ed04de0204740804f1b7e26fc0048e8900ea119c057809719d239f414185191d1a144474581571c3a1c7424784fd008637a405f8055029e34b46978e53206e05a474385e924ed025e0048e8900ea1464746851101023a040278dbf137e3a2c0ab8e1d0e3a123c27e80431bd202fc02a8e8322be0a1c04b40759a5e34b4057814f00123a240218de9009e36fc0408e8100ea0f6c05f85f308da11a40df8db106e61a8c34783870c0233a43ed408180123a240a780af1a5a34bc040846d0c1a184c0dd8f17037d02060048e89029e02bc04084671b5202c41bf8f2f094206e401a834b221502c60048e890a323a34288804f1b7e26fc74581571c3a1c7424784fd008637a405f80551d06457c14680978162134c7938e5302d23a1a040c0091d1201d62208476809f0024744814f009e02bc03a844100323be411d404f80120fdc74440438086065470e80091d12053c74581571b7e0fdc0654043858e010a004c009029e013c1f880ca809f0024021c04f0b363872004c00900863a140a780af137e39fc6df400980863a14004871d010100260218e85029e02bc00481451f7e005470e8e8b02ae39ec6df400980863a1400480819c3a053c0578e7f009f03346df4009852e046c0218e851bd2053c057804f1cfe0e4404b8081010602147298e7d1d0e00240c181b902420dfc17692ae801336fc015800901f1025e0278fc7012d046e0218e85029e02bc73f80431d0a046c01a8de90186053c6968d2f1b7e08d4015913300a2155436486ab1d1626fc0ab8e1d0e3a13f47a9901b0cd2060c8e881988237053c0578e7f01a736fc048c3e31d15010e6f480c3029e02bc214804307b60f7c6df823100ea08cc73280191d0209640488eb30db63a3c35c82892345010e6f48429006e010c08d80d302860214743838b0751050e6df8429006e04e492084f50d921aac271889e81a7010c6df8de90df6034a08dc0431b7e3a046f4811b08521b5c3b787770ece02440c9825104aa39947478e7d03964aec15182491d0e165c20340439bd2050c00c80431cca10a41f882331d02024436e870103263acc7474143829e02bc8014139886e10d474791b51d1904ae3838e8c825310a48ff411d806a049206ac035024d034e36885ec819b055c74540b181623a2a05ec035025102c60ab82951c3902be06680d31b7e3a2c05e8139023a3a1409580af016602c48798e8101a636fc74580d501b63a248be87750d8e1b44128825904aa1cf43808e651cfa0a6459a8e8f0b2e16ac8d68e86823b04ac05780b3016243cc74080d31b7e03540a1877504a2096412a8e651cfa014408e4143817a034c6df8e8b0273053c4df81571c3a1274516412b81b610ac74440bd81b63a2474680bd0a2e3a2a08ec5550341046e36585ec817b02f4066c0cd1bd102f606d8e891d1a10d406a80bd016602c405780d321e636fc740802b00c213d436884290e023a1423280f9a1963a3a06ac0db1d123a2c1f180d31b7d027e0d08e7c80531dd4048825104aa)) (q (ReplayFast.packedGroup 6 0x347438439006201041e8802300763a141c580090d8e1cf42028cf1097a13c4729817f087a06a44664031802a3a2402083d1003200ec742800d1d0e02bc6968d2f084a00fc6f44015801a3a1c01d8e85006e36fc00483df05a600c436386c90a221cf400a8ebf02e23a32020c03b1d0a00dc6df800d1d0e0024220844d1d123a341ef82d300622d8436384e9027500ee0078e1d006e36fc016800d1d0e00241c8803b091e0f9c1e88e89086211340638e8d1d160f8c28b805f0da21c0402184608077010401d8e89001a3a1c1c880371b7e3a2c1f180451d1a145c0218b52808b00ec74480371b7e3a2c1f1804507220034743800f001212740b280431185011601d8e89006e36fc0488b608083144401b8dbf00763a240068e8721963a3c21d800f1c3a00b400480410be6229c7454041808a00ec8658e8f006e01041c88f1f079e0edc1d8857b00a621f2022c03b1d12432c7478391001a3a1c1e887ad06c63c7c02183b70762014c08f857500ce2efa01dc037015e11040228474806f1f141f88e85001a3a1c01b8e89083a3a2c1ee8b4c806f0fbc26683ef088200340078e1d0012012401b8e3b02c23cd457580cb06c637a444b8fa5030a394a01bc0491d163a141f782311cca00dc0078e1d01c2015c0068e87071600ec03e804f0d6e1ab435c86f50095013e0068e87071610940078e1d007601741d580e10012076c08886e9009e1bc202ec00f1c3a1d943b0804f8d723f94025c3311d1a0484359404987de02bc02481a9103d012674283ef001a3a1c00480cb1bd2109446740478a322afa01fc441007e348440f403fa4a6026a01bc2c71bd100a61f088c4802b430c75f84bd0a1100360068de9005200fc00a80991d09005602381830732111c00a8e53006e3a340cf800f1c3a038c0048ceb13061ba2023c00d1bd200a401f80af1fb100a601b8e8d001a37a41fc8029009500de224800f1c3a005472980e3001a37a47458009015e00dc7428047013a3f7c0748183003236fc6758a0108261ba405184bd13ad011e01b8e85001a37a400480af04a2011c00c803f009242ac6df8e650b2e3cf414082411cfa071411e87230d960b4c025c05d1d11011e01b8e85073e11240078e1d002a394c071800d1bd23a2c00480af1a5a34bc7ec818319d61ba40538047204a10541d084bd02e6028c0cd819d099638ec7418dbf06421002023c5bb0b2e0d2c0c1839f0892394c042800f015e34b41268f3d0a36090473e8c391d062b341c085af0bfe042427980ff06d500de006804b1bd100a66df80c700510056057800d1bd200dc7ec801502f500de006818f1bd100361fc804700e63a346df8e8b006e394c267804f001a060c7e1404f8a323a8a01bc399017e003c70e8185140200dc0278e84808f02bc696806b088e3a2c0078e1d1d1200340c181851ca601d471d812b018610d4248804680eb397c79d8c9b1e6901ae1f7806a80e736fc05f802880d70e6422386371e4e11d42398de501d614040c8877080bb02bc6968d2f07da3c9c1cc84470c6e0b2c23986a11bca03ac0cb806b24f900a67458e87010a003c70e8dbf005a015400480af00ba3a241f18517086a017c36386cd0e961bcc04084b9091e3fcc27c85970ab2159c74780bb0502176427b802910b61d3a02ec05d015e49d202ec5111d16003c70e8dbf005a002402e86cd0de601cc74283e10972123c91e4073808a02bc21f40459b7e01447328009015e17cc30886031d023a3c0628289212a1b3c35c9021008a0af2028c55507e60ec2006c0871d0201cc6df800d00ea0144004855501a61da41288255013d021e117807580ea01ce0078e1d00e6038471d800d015e058473f407580ea36fc0048cec80eb01d46df800f1c3a3a240618033010e002405789231b52017436486ab19e602062238e8680e70034744800f1c3a00cc0048097009e01cc0408dbe81330fac6524073801a01cc04bce890186003c70e803300123a1c210808f0dae1bb4087400d9d123a1400683dd1d1500367448e850012003c70e889f0dae1bb40618ceb001a04a201bc085001245f4793922f097a00dc729407387ea01ca040c42b028501d66df8e6500124484740404b994e012c1c9858b077101ce1c991a0809f0f6c1c98cab015e013c744812d0aea0ec2027c45307b64684069404780ee003c70e8009015e03840d18ce105021fe201bc00f1c3a061407186c70d92029c3558173001e38740c280af033e06747468e83089233a47978036808b37a41288098805300a41c88047008a246a023c0410051010e21083b3009637a2020c39107d20f442268e8d086218dc743911b1d1236fc063800f1c3a00b42888009015e34b46978e8b07c6017c5b086d109221c0471d856b0aca118451584210352013a018c2d3217e04f2014ce851d123a2c1ee8511001200a41f88e851d123a2c1ee86371d0e10745a640299b7e0b4c02186d10e0204f42528e86801f003c0408e85006238ec0208e89019a3b8c6df80291bd2011c7994041808200c471d80811d0a3a2c0078ee31b7e0f8405e4041888200c471d80811d0a3a2c00780030a22002436686f307da03e41e8848f1dc636fc1f084bb001e00c471d83d1093603b46968d2f1e86025c00b403181023a147458003001201040778e5301ae01cc6df803100ea3a2408d86c71fca) (ReplayFast.packedGroup 6 0x3c2c00880c709ce025482e40cd810a1604595827314bd032e8f48b108123162c04840c78f763df2048c59316562c8c59680910b062c92048c0c51652297c32886710f8e3c2c3e786bf107241e47cf8f51252610d406481a506c200d4048903113fd03162c88b070b1e2cac2c38b230afe2c941238d86817f413c05f86710c9e2f4a019c03300a502fe338864d209e2ffc82780bf0cea413c33683c7213d02fe8268675209e1c7c1e380c0815b19c4326904f17fd023e56c8079844627d2019c1d900f21cac3db8041147e17cc12880ad046e096c12f82af056a02fc019901f07320502019c00503b201e43f08fd504f619c43e4873705fa0c0430e82e7031600cc04740bf800a07ec0f585b903b201e43db85f70b8a15e405f80f720b902fe03c87b71faa09ec33887c90e6e416455d90791581023e0028fd504f619c43e7871b062a17d4215808f0dae1b4c80e82090ac215e45a2883d0d2a02fc7ab40ada3ae09b41cc858b1d6501e639c87cb00f101de0568e62809701dc02540c380ee1b0205fc07718f502f603b8fa0816301dc3be40ad80ee1ab2053c0770e9d028e03b8c50813f01dc358409180ee3e6a043c0871af5016e065820b032e4adc02d402b80563032043c10b199d01f62b3859480f7195c79c407990fe0bf203bc07900ee413c43940798f9200d43a3882d1dda205a03bc07900ee1394427407780f201dc402407980ee024403e807700f2021c3fe4079813e01e403d833d0e4e1f948a788650b0221ba04fc8690b1e21ba043c4e5105101f640084e5106d01de437800300f201f403d809f23120d2c0438fc500ee09ac051818f1cad01de8c480771fe61dea050c69d014101de8c480870d3a4adc03b851f241e020203bc07700fa028c1a59189010e3f141328df3256e06b428c82671c1638342fa8868814746247f940a1882e40f2043c07d00ee01ec33d8f23014232b40438cb881433f4c791409f806a205c03c807b101220b47b481dd0b12217a048c01910dd021e7e88f88810b00d44ff4083806a283a01bc125006d016e34c8d7a807f020c04280b5016e3e0201bc03f003f333c668868e803b22a400f892e8033163c01a80191eee0074051805b00323ddc00e89ef015a000c01b80a1254d007600c801d1156228a00ec0190b021a7c6958f770b2600745188087141900767bb869f1a56160402d8593003a02440438003003206bc7fb4091815a172c29180190d3e34ac5b091e9142100762c9814f00321a7c2c08d2b1eee1624517801d16cd021e0a7801d826212ac00e405b813e006645580190b1e1a7c2c98589015a34ac7bb805b151a451c5b688e10956029a02dc2f9010e38f400c858f0d3e0be404386770c62160469584eb0122016c71540918b26336202dc125031a134a00cc0190b2605ba00ccf770032016c0488a9f035e24ca02dc5891eee006454380ad0b96006434f86770c923ddc024828f069e1d444c940198b26160434f8d2b00b6006405792111a1e3e0c6ec83e11da102be00181af1785006602d80ad05f2172c5b880870d3e160469583d52422008c00c8f9d024e069c589405b810e02c402d80ae81631a7c695817680b70b8c04382ff015a172c39d871716e202b434f85cb0b8a08cc02d8d2b016222ac8a340b18b4e0f92057cc411c5902b60018581035e2592043c003036a021c34f86770c6604046448581014a49fa053cbcf179201241af8ad28143139c2298c9a810f000c34f85890b26163c33b8633020232240d781b50a5a02846c58087121e2b2a052c1af0005028e2c489ec813f00d45124031800600c40d48003006219b489891111cf2027c6a5858721fe17240d79143229212b204fce79209e1f3c35f87c90f46192c3368b7322621494682842301b2403407d857d185100c604f8031129a12a44b884e5174900c604f80310a4a097401d8f468063027c001825d06aa161c3f485c90cda2dcc78781b50061027e04f858b12c5027e00b8fbb015a0764809409d9a82288a04dc0351441026617d87571c9d025e1a5824c812314440014007800e3f72024c0491ea102361ab8fed2175012e82785c9218e1f3c2718f0f1eae0a1c27286bf009617da043cd8b07b60e9c072894f020e283a003c679000d02062208f2c80eb14dc086404781b6011a039c19b241101ae1ed827080cf121434e8c7280bf0d4c0c4405d96ce015e2c48b7116de014c0ec91531589013e10991528097032421a808c8093148c95240458cb6172c1ab9104808719c43e487cf0e521afc020ceff147242e201fd23103ee362a01dc1d9002d00de2e581d3216e17da018d12b014a0972014c5371629007e08389e8802b004c511400f818a337401787a6801b1a6c6954009802a00241f48e848013003c70e8009006e36fc0068e87002a00b41ed801f07da3a2200ac0371b7e00ec742803f002a00ec7428037001a3a1c0078009015e23140b2849f005210946f48031083a207c7444031a37a06a45b781df002d00a600a8009001e00ec70e8e85118a00dc0b2813f001a3a1c0148e8d08720e2c6df802d07521d8437d873d0da21014678917d097a394c7268de88053005401d8e85006e36fc0078009093a05940148e8a802b0054744804100623a3428c919c808300ec74280371b7e00fe1f08e8a8063003c70e80371b7e00b4004806316c2))) (q (q (ReplayFast.packedGroup 6 0xf846bd40078072001c32283b11ae2001c00280dd07be35da003c0070c4618ac11490671ada0cac3dd4007809606d4311837f029e0f6c003862b0c5235b41f88c8f045208bc19580091a2e070c01780630d8e3f3c55b8ce719b613cc28480371afd012e00382ad0c8608cc2c88583191e35ec02580fb13c6238c9498e7880971a2c341868902aa055c673871d003d00e61198c8e806f191432181808043191434586830c861a2432380368037042c663400781ba001c2c18005046635dc647800b87c635ea003c021003608a40058039000e000a01cc6270c4618ac32186890536465c14e832b14ae21f46c840078c861914010822f0036001c2ca80571e55002e3218645004208bc00d80070452165402586270c4618ac344829b0015006e321864500421654247868b0c8e0b2400d8087024a000c88585e0803700e4117801a8073008411782c9059a22ac32286430b2a1a2c34186890c8e345c40d8039091e04040434039803e00e40924057859e0b0c2a2404b802e00e62f08002804308cc3228c8f0c2216446bb800507be200a005d19706560042003c68b0d1204143734005800e1604002400796d22dc401c800b0042001401a89850b1e2db400389fd03c221d201cc0050b1e012c02e835f05c6002c329855916da172c089807b0fbe1f8439b87470f461d048078aab11a247dc18c831b0072061c07181c5040e066c0018057097a01cc13187050a520ebc04f838f251d015e4a280571365017600589b1126a019c5b685cb0ab2206402bc34b00420014321869d012e01747e2404b8096019c5b6404b801600140258991134e002c025808d1335012e2e585f30ab2008400286430096015c1a580970d1e01762f38d8480af008400286431296015c522892d011a19ec6b78a5a80af3354002404b800a1a7c34e8819011a320a005c04b00ce2db4005800500ba31bc0ee82e105ca291433181d0809700d40338b6d0b96002c329800513ce27cc0258f7713f9012e15991aa8017002c02b8b67006a001486a804a80cf163c002400b800a0114005404b803227f2010c04b015e1a3433f80050132152c2dd85c116da2d9c01a89fd13e628345118a0500ce00844f380b1204d0086010800481630adc2e483530cae0bac85d807b1eb208343ef8da1038a1e8c1fd80b107fa4462033c0990b82012c01a8a0d015e27f44f983530d1a001433f854b16ce2db42ae80668133012c002803513e62614506858f015e012c01a89fd06a600145b682b306ea1d54785914f00cf160450540578b120012025c005009616245b3404b800a002c0258057136e02bc04c8b0e80af02bc02b8b05000a002c02b804b00ce26ba046d1cd229d019e12280570b9600142c08b5680af0014005805709c2012c00280670b02023406480d38b960912064c005223a2dfa046c005223a26d2033c04b13620acc0ee883114e1015e0578b068097012c00140218cc60082025c04b223a0012025c68d000a19fc2a58b6d0b7602bc0258a6f16be2d640468b048097012c0d48bc280972dc4462868d000a19fc2a58a71015e001406482e3000a012c26e8b6100ce2d8a025c3570521002e2c78b6c800b2dbc002803500162d9c0de80bf0f921e4402581591445012e5b7800500162d9c02581fd0e4248944d8864b03b22d9c0de80bf0f9e1afc3e487a30f222dac6b58b4d23c6108c5b682e90b41012e5b381bd017e1f243c88b8b026635aa005cb6f000a000c02b858716da00d440a8a23001624740258a0c801706bc01a8269130a288c2c38b6d13fa0acc4958579141500160018b6f025e004c5b88b6f000a002c2828ac4806718dc7748537231500165b7803501a60354002858716d9001605f87cf0d7e1f24394803300a60764020800481ab150c02e8b6f006a09a44c24005800a27f2069c58701a62db406a8b6f098a29c206acb6f006a29c402981d903ea0e944c240d396de00d453880d30f921cdc06a805303b2403c50440d594e2014c0ec900f13fa28140138fea81a729d45b740c58352442a061c1d9012900ee01d905881230d5c1cb404f809e2c942bc800ba002000c5918b110122032459580bf0f9e1afc3e487a3018a013c5928b2901862c74327803500162c9c68291e30115002e59689ff010a0d2c0628b290122032459580bf0f9e1afc3e48747009e2c9441d9057163e2ad48a981d9104a08dc1208c3b02ce002c62140c3964600d40628b29162202440648b2b017e1f1c78587cf0d7e1f243a987470e6e1e440428251009e2c9441c89ff20ba1c7c81b8363078e2cb455a88bf0baa059c1fc8b07022a454c5558103018630ec4058459074608fc21740c9809e16045924085809e2c942c080c9164626a459592250109032602785791649013e02780d31655031e11b8fe88147032421a80a2809f2ad459680c7164600d402789fe81a7031c2c48b22818f2cb404880c51652032c59580c70b262c1a065c5230d7a02fa063c523018a2ca42e580ca8123031c59280d31646024458380c516522c4412384590eba2cb2069c0cd0b122caa066c091160e031c5928a5f0cb619c43e4879116221cd4591803500a605e44ff40c781222c1c2c08b2b019a2c8c12380c713522ed404240c7818a2ca40668b2301222c1c2c08b2b14be1944588845919f20ab41238d0703b207dc59686710f8e) (ReplayFast.packedGroup 6 0x69421a8d24800307dc028899d000202fc028804d009d014602a82fb00a1013694589ce800301542a18001037a000c23686790b6e15f43508b3f009a0bec4cc80ad0f8e3c2c4e78c870a3d01562a187c90fbe02fc000800308da15f435090890a3e405c2738bff134a1a5a028c035009b28a4027850513e9012e02580bf0fa61ccc01a8a251452013c03c905f130d012e2a18001006a289402587bb2566160c510404b940601044f74049939e4894514404789820082020c4bf0ca22b8c1a88a7a807317241ba8dad0eae1d6c30b87a30d7e087a003c007012d00de00389588063001c075402d800e38e200ec0070709006e01881d9006a001400d84b522760e94454401b807200c400d80350002001402081d9006e076488981d90cea1f3c35f80450dca3f847f3801d005a2a2a022c3a51521010600d8035144a19d43e786bf000200145148a0f019e15e45104039806200040fa80450062076400d80350072013c02286750f9e1afc3e48729002200c40ec80010082273c02286750f921ca43e786bf002200c40ec800100821f1c785803513260e946a8857913110116336801b002200c40ec8001000a046445d85d500d6192c0214039944a00de7f38a8c8063014c000402ba09e045c338401b8b0e000601a8005003600dc82787c71e161f243a38791000200ac0088039006229dc2dd8aef00be292201cc037097e00aa01bc01b006e000401581f70022030433a87c90fa61d1c3998a911452489439089cf03b216ec1a5922b15c500de00d8003035207da018c31113d100ae000804e803700ac025801b150d00ae000800513a200aa017c035143d00ae5fb8a871fae013a000c0a50002019400b81d9074a2a1a000c003035e00040328924804300ac00c905d006a40fc01780210b0e2f5a010c021005e00ac2bb8bd6804300bc0238021209a2f745ec8045150500be0178031004241345ee80d317b1008600180390042274c015904d0062275401789d9006e172c29191e9137500c62c0802a804300e401880210b2600aa010c007000a0134015869d0042025c2c78005209a01241ab8a9914f20a9c54b4049805641342c08bdd00924142026c00700561a740108097209a30cc54a8ba70cae0d5c02685bf186a172422c87b2809b001c015869d0042025c1a583731f8a0284044404780621c5401cc589005500de2c9800480634474015402f8b1e00ae015905d209241342828ad48053413c3e487471a9200a490e402d804e000a015c003035e0082014c5c5005100865c884e512bd007e92392670cce3ccc786401b806a07dc00b81d9074a2492003c00707e200ac6bb801b003e00146bd86450c861a245308d71005a0084908402d800e123c0b18086805700146bd83dd1095007e6bd80070c862dcc2478c41010d006e00f801b0c8a190c03e401f87e2001a00dc6031aee35ec00390cb07e235c4007c3dd0009002e2c88004800f001c2c8800a800f007c002800f0006002c00385190035001e00386830d1218548658d66804329cc018822c801f003c00f80050016001c34186890c2a32641ee90cb1929007e64e8645006e00141ef8da3008e006e028800f991e19146bd83ed076200141f08d70801700ac003801b191e189400580050072003c32286230c56191c11a8583005e35dc00485f5050a360c02b802d0d8e1b247f286ab00aa35fc574832b0042060c00f878b032a09e465882512419007e34586830d12007c02e804d0295015621a805480bb0024311862b19ce0cbc070815106ca1e746b6402d8036002c64780070c4a1a2c34186890bda0184658802d0b36007a02bc0070d161a0c3448373070e2ba46bf843500aa1b1c39685ed00c20ae4658802d04a23e4c00f405580aa09840538cff03460a5467380f5009b123c043402f800e189402a86450d161a0c3238629029e425c36386cf0d7201341b98387034e35dc00485f5050a360c15c8ae9005e09446bf84d104f210d40bf826119fd013602786c71f9e3f2c15982b11aee00242fa8d83000606cc3eb8ae904ce35b46a181c70b1a0d44832402b8c8e2894003801b191e189400580050072003c11a81d90b060024142802b029e425c3638fcf0f060e9410480ad1ef60722015c647144a191434586830d1200ac00f802d0f0630346048def17e500ae3228647009a049c0928279032a09440158cb080a31f5c001402f800e1a2c3418789070d002e32283db001648e400d800b19320f7464e400b8036002c0178d671b45012e0d480028073001c6aa402f8c8a00e2007c01b1aee0894003801b191e18942b686450c8616541ed802f1e02355468b8d430096003c6c185970bcd00be32286430b2a0f6c00382171aaa345c10786d10e0200bc1298d43000614442328d832542112c21882051ae500be10786d10e0200bc0038d5500a236ec05590dc80a3001c6aa86270d1217d46c19243089e4a82025c02f0c8e17d451282890c8a36ec0ee8bf2806f0ec46cb401b806e191422083ed000a012c6408d2307c2347484c839112fa123c00d404b809619141f680050ada11042ac805108ea0ec40688057000e322c1f08d5a80af015c1f08c850cbe31da02bcd330cbe32da028c007009615b42ac8d651a72197c65e80d10101012e322864307da165201cc3db076100de01b80511ae100de64783ed000a)) (q (ReplayFast.packedGroup 6 0x1c00e8002800f005400883d68003003400d8001006a001c1ea8023162631b2003c007026d000688e8000803f001c3dd401d9e3e000200dcd2b0001003634e8000800b00042c980010b023b640068dd5000a3b2c00cc16f00010036003822b001208c4738801d062a00341eb83d50f56008c0a688ee801b000465580191a560034342806f00d2006c00f8edd01fa16b401f81c1027e01d200ec0010032163c03780690036007c76e82931c9600841ea8023046603f475a801d243237f2010c0010036007c76e8293247602dc0e1805919563b4c2c48d2b0f7a1a14765838b007a03f403b8ee901be070200fc44f0bdd007603f801900de32ac00e918b006616d413580e8803b01fc03780bb089a008401b803a8037000465580b501720f5c1e98d2b073a1a1477485e701fa3b7200cc001000e004400c8dd502463c7c8fc40198002001c0088ed9000a3b2c790911b01663c7c0df40178002447400140158b260002009c589000100462c080008017163c000c001000f00640014001804e004401a80310026002c014801b002a001c353801d000202340158353002e00b42dd874711a206b411b80252459006e00f802f00021724022801a803f00740188001002e002c00d8013003e0b941a585c100720ab4063806c8063007400082b30086002c82f8cd30eb6077435f8041005d00060148000805b1d5c8bf40298052004c0168026805300d400b8587005e00a40ee854d001500a62c88587005100b600d800309ba00c401640458a4a01142fb8f6f0f6a108c89e4045884e1e92021c035002d01062bc8257005500ee01d8ed2804300840244019835e0064013403b9db6132472d400587c2001201bc4bd1f0d00862428020806319ec01040018002301a017c00117e900ae0008bfc805300040ae40278002401200fc00122ed00760008b2a803700045ce40178002289a00ac0011805004e00089cc80230004605400b95c200060008269001500060008bf7002e00045918a630439002e001801d006a002c00880bf0f921cdc10991648023007402981d90016011400a400b802a007400d8011009e004c02981d91f56002a00dc01d0af20044027801d003e162c0da801a803f00742c380fd1eae139c787834f0bce004402781af01520ca48af84031cc2134c0234011803a161c00f801d0af203f48a48adf1e1e0d6c1ac8f57209e1f3c35f871b0f921e8c1b98011062a192c85c8cfb0bee201c4e389c9014614a49018c710b3d007e00e8587003a014c0ec80150c96454c4ce804315bd0076000801716462fdc01a8505011d005e052800112c500560fc80351452000c01a801704d2261c00a8a25003a288c86382b3035e013a00ec035002a289400b8269130e009c04282b3252615e404d4017806a000450f40158002161c017400ba01e41645244001802a002c0fb8001037a000c33c802d00ca005c8918bc1163219c43e9873322fe2b3a00bc0150016019400b8a5d163600040de85bb156647ac0148b16802f005400581f7000206f42dd834b0b2e094400b8a7f0ca219c43e487c70fa61e443a3873f0e662b448e28bdf2455005e82787d30e660054005809122fe291a00ac015001601943dd800b00ca033401587c90f8e1f4c3a38f0b0e6613741ba8021055a005c0208a90802f07dc00081bd0b76192c02f8e071e26139c0614015801601940668a49097e2b8a005c00b017e1f1c78587cf0d7e1f243d1800104a200545cd8847173e192c56480171732431c85790a50b9232cc93d82832292007200bc0170b8a00c200bc01500162e6c5cf80cb172e000456480bf0f921d1c9168237002e23440414017802a002c5cd8ac9173e032c5cb80bf0f921cdc1a78353009e029400b801f03b200da018c001002a002c5cd8ac9173e211c05f87c71e161f3c35f825122923c3c70485f720f60a1c00ec1a50179005600081f70696002c05f87c71e161f3c35f87c90f46094401a803b09ba008400181af018a013c025872103b200740ed801510562b8c0268add104a090401880010b7602fc3e786bf055a0b3c2fc92a90b8a079200ac0bf0fa61ccc00581f7006a000400181af009e012c390801d03b20d2c06284dd004219ec01d87cf0d7e141402885bb002a00c2028c0bf0f921e44602808b1ad500c61a58007104a02540388030809707dc05f8003035e013c01a87d30e6628a48bf89f4807707dc052804f00762b6c2828bfe807707dc01a8001069602fc3e4800b0006031426e80210f9e1afc3c88d871992109c0ec801d019649442fe8c05055a16ec13f84ff012a024c018c2410a05007656f85051811002e01a80bf0f921e4400e81d91a82002c000873700061a840278031000e45942828adc806307c400ec00b003a008402784dd03d22e7a00ec001002e0d2c2df80310005002e00e800a806f283c82c8ac8803b00041a183db0076076401b8035017e1f243c8801d013900ee35182d5068616fc00b827f034e06bc02d401d8f22350449883ba802b0ab400e837b009d00060008065009600540018035017e1f2439b8013035e288c01d89a2802b00d4025800100ca02fc3e4800305f60052025c0030002019405f87c90f2235040ec81af002d01262688020800301249128001009501264d48051006a0122028c5051339013632590c7215e4294659927b056e) (q (ReplayFast.packedGroup 2 0x4c00591470e861acc22283b10d2100160038015000a001c428801f1d85000600388510352006c0008165001208ac007892712e9003e0038015000b003c2208004800306a400a801102c20002004c01b0352001c42881650456002400c8e411d7a0c5c4ba4019802a006200dc015188200440d48000800f) (ReplayFast.packedGroup 0 0x2e000c0038851002a004c00080052106001c00e800d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31975 : (runProg 6 (evenMask 217) (s31975,get4 s31975 0) p31975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h80 h84 h92 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31975 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,Z5346,Z915,Z915⟩,⟨Z1885,(R (R Z5783 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2907,(R (R Z7000 u28 28) u92 92),Z2907,Z2907⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4652,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R Z5464 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u57 Z2099 57),Z5974,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3199 126),(R (R Z7578 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z440,Z4892,Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5583 u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2428,(R (R Z6256 u28 28) u92 92),Z2428,Z2428⟩,Z3441⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5046 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u80 Z1642 80),Z5691,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6560 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R (R Z5377 u42 42) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R Z5810 u127 127),Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7118 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4785 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),Z5494,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2238 u108 108),Z6020,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3304 126),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z487,(R (R Z4942 u42 42) u106 106),Z487,Z487⟩,⟨Z1379,(R (R Z5610 u42 42) u106 106),Z1379,Z1379⟩,⟨Z2507,Z6384,Z2507,Z2507⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R Z5229 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5717 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6672,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4476 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,(R Z5416 u127 127),Z1053,Z1053⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5833,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2964 121),(R (R Z7249 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4837 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1208 u20 20),(R (R Z5520 u93 93) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u46 Z2299 46),Z6100,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3337,(R (R Z7736 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z529,Z4984,Z529,Z529⟩,⟨(R u126 Z1539 126),Z5643,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2556,Z6452,Z2556,Z2556⟩,Z3575⟩,⟨⟨Z811,(R (R Z5269 u42 42) u106 106),Z811,Z811⟩,⟨(R u99 Z1794 99),(R (R Z5751 u102 102) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u126 Z2816 126),Z6810,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4568 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1103,Z5435,Z1103,Z1103⟩,⟨Z2052,(R Z5859 u127 127),Z2052,Z2052⟩,⟨(R u121 Z3047 121),(R (R Z7361 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4865 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6184,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3384,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z5014 u42 42) u106 106),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1571,(R (R Z5663 u42 42) u106 106),Z1571,Z1571⟩,⟨(R Z2635 u52 52),Z6514,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3632⟩,⟨⟨(R Z885 u20 20),Z5307,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1833,Z1833⟩,⟨Z2858,(R (R Z6891 u28 28) u92 92),Z2858,Z2858⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4215 u42 42) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),Z5356,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1895,Z1895⟩,⟨(R u116 Z2916 116),Z7011,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z259,Z4684,Z259,Z259⟩,⟨(R u7 Z1139 7),(R (R Z5468 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),(R (R Z7592 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z454,Z4901,Z454,Z454⟩,⟨Z1331,Z5589,Z1331,Z1331⟩,⟨(R (R Z2450 u79 79) u127 127),Z6276,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3447⟩,⟨⟨(R u46 Z661 46),Z5203,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1659,(R Z5701 u127 127),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6580,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3754⟩⟩,⟨⟨⟨Z35,(R (R Z4379 u93 93) u102 102),Z35,Z35⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1937,Z5817,Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R (R Z7132 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4803 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5504,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,Z6048,Z2250,Z2250⟩,⟨Z3317,(R Z7656 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z491 u106 106),(R Z4952 u93 93),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1388 u92 92),(R (R Z5614 u42 42) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3528⟩,⟨⟨(R u80 Z797 80),(R (R Z5237 u42 42) u106 106),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1734 u42 42),(R Z5727 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2758,(R Z6692 u108 108),Z2758,Z2758⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4516 u42 42) u102 102) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R Z5842 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R (R Z7256 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4842,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2310,Z6120,Z2310,Z2310⟩,⟨Z3352,(R (R Z7742 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z543 u67 67),Z4994,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u126 Z1545 126),(R Z5651 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6464,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3594⟩,⟨⟨(R u1 Z825 1),(R (R Z5273 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1802 99),(R (R Z5755 u42 42) u106 106),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2827,Z6824,Z2827,Z2827⟩,Z3859⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4579 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1108,Z5440,Z1108,Z1108⟩,⟨Z2062,(R Z5865 u127 127),Z2062,Z2062⟩,⟨(R u121 Z3060 121),(R Z7508 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4869,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1245 57),(R Z5561 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2402,(R (R Z6196 u28 28) u92 92),Z2402,Z2402⟩,⟨Z3412,(R Z7783 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z602,(R (R Z5018 u42 42) u106 106),Z602,Z602⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5667 u42 42) u106 106),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u116 Z2646 116),Z6524,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3656⟩,⟨⟨(R u84 Z892 84),(R (R Z5317 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R Z5771 u42 42) u106 106),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R Z2873 u127 127),(R (R Z6961 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4011 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z944 84),(R Z5364 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1914,Z5792,Z1914,Z1914⟩,⟨(R u116 Z2923 116),Z7054,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z270,Z4716,Z270,Z270⟩,⟨(R u7 Z1146 7),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R (R Z5992 u28 28) u92 92),Z2196,Z2196⟩,⟨Z3231,Z7597,Z3231,Z3231⟩⟩,⟨⟨(R Z464 u42 42),Z4924,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1339,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1339,Z1339⟩,⟨Z2454,Z6352,Z2454,Z2454⟩,Z3495⟩,⟨⟨(R u80 Z681 80),Z5210,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6598,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4392 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5389 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z7163 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4809,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1191,(R Z5508 u127 127),Z1191,Z1191⟩,⟨Z2260,(R (R Z6062 u28 28) u92 92),Z2260,Z2260⟩,⟨Z3321,(R (R Z7689 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z503,Z4962,Z503,Z503⟩,⟨(R Z1392 u92 92),(R Z5624 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2538 121),Z6416,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3547⟩,⟨⟨(R u80 Z801 80),(R (R Z5248 u42 42) u106 106),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5731 u102 102) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2769,Z6725,Z2769,Z2769⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4553 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z5426 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5849 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7283 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4856 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2342 u110 110),(R (R Z6132 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3359,(R (R Z7747 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z548,(R Z5003 u102 102),Z548,Z548⟩,⟨Z1554,(R Z5655 u102 102),Z1554,Z1554⟩,⟨(R u116 Z2598 116),Z6484,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3610⟩,⟨⟨(R u65 Z849 65),Z5285,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5759 u42 42) u106 106),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2839,(R (R Z6839 u28 28) u92 92),Z2839,Z2839⟩,Z3863⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4584 u42 42) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1118,(R (R Z5444 u42 42) u106 106),Z1118,Z1118⟩,⟨(R Z2077 u102 102),(R Z5870 u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7526 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4874,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5566 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2413,(R Z6220 u108 108),Z2413,Z2413⟩,⟨Z3418,Z7790,Z3418,Z3418⟩⟩,⟨⟨Z620,Z5025,Z620,Z620⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5671 u42 42) u106 106) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u99 Z2656 99),(R (R Z6538 u28 28) u92 92),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3672⟩,⟨⟨(R u84 Z901 84),(R Z5327 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R (R Z5775 u42 42) u106 106),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R Z2877 u127 127),(R Z6978 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4276 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R (R Z5373 u42 42) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u102 102),Z5797,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2941 57),(R (R Z7085 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4774 u42 42) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1161 71),Z5485,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2228,Z6010,Z2228,Z2228⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7639 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z472,Z4930,Z472,Z472⟩,⟨(R Z1363 u28 28),(R Z5605 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u80 Z2489 80),(R (R Z6364 u28 28) u92 92),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3503⟩,⟨⟨(R Z703 u110 110),(R Z5222 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2735,Z6628,Z2735,Z2735⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4429 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R Z5402 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5828,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z7209,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4816 u42 42) u93 93) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z5515 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2264 u42 42),Z6080,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3326,(R (R Z7696 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z518,(R (R (R Z4969 u42 42) u93 93) u106 106),Z518,Z518⟩,⟨(R (R Z1469 u30 30) u61 61),Z5638,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z6434 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3566⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R (R Z5258 u42 42) u102 102) u106 106),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5737 u102 102) u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2803 126),(R (R Z6754 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4561 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5430 u93 93) u127 127),Z1088,Z1088⟩,⟨Z2042,Z5853,Z2042,Z2042⟩,⟨(R u57 Z3032 57),(R (R Z7356 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4861 u42 42) u106 106),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1225 84),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2347,Z6160,Z2347,Z2347⟩,⟨Z3376,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5010 u102 102),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1562,(R Z5659 u102 102),Z1562,Z1562⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,Z3616⟩,⟨⟨Z864,Z5289,Z864,Z864⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5763 u42 42) u106 106),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2851,(R (R Z6847 u28 28) u92 92),Z2851,Z2851⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4633,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R Z5456 u102 102),Z1125,Z1125⟩,⟨Z2081,Z5956,Z2081,Z2081⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7533,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4884,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5577 u93 93),Z1288,Z1288⟩,⟨Z2423,Z6244,Z2423,Z2423⟩,⟨Z3427,Z7841,Z3427,Z3427⟩⟩,⟨⟨Z632,(R Z5035 u127 127),Z632,Z632⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5679 u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6552 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3696⟩,⟨⟨(R u84 Z905 84),(R Z5337 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,(R (R Z5779 u42 42) u106 106),Z1871,Z1871⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6993 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4084 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z5351 u127 127),Z917,Z917⟩,⟨Z1888,(R (R Z5784 u42 42) u106 106),Z1888,Z1888⟩,⟨(R u116 Z2910 116),Z7001,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4656,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5465 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2105 u42 42),Z5976,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3200 126),(R (R Z7588 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z443,(R Z4893 u127 127),Z443,Z443⟩,⟨Z1319,(R (R Z5586 u93 93) u127 127),Z1319,Z1319⟩,⟨Z2429,Z6260,Z2429,Z2429⟩,Z3443⟩,⟨⟨Z652,(R Z5056 u127 127),Z652,Z652⟩,⟨(R u80 Z1646 80),(R Z5692 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6566 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R (R Z5378 u42 42) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z1929 46),Z5814,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2949 121),(R (R Z7128 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4789 u42 42) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5498 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,Z6028,Z2247,Z2247⟩,⟨(R u126 Z3305 126),(R (R Z7649 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4945,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1381,(R (R Z5611 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u57 Z2509 57),(R Z6386 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3521⟩,⟨⟨(R u7 Z723 7),(R Z5231 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1715,(R Z5718 u102 102),Z1715,Z1715⟩,⟨Z2746,(R Z6674 u108 108),Z2746,Z2746⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4492,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R Z5418 u93 93),Z1056,Z1056⟩,⟨(R u71 Z2012 71),(R Z5834 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7251 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4838 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),(R (R Z5521 u93 93) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2300 46),Z6104,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3339,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z535,(R Z4990 u127 127),Z535,Z535⟩,⟨(R u126 Z1541 126),Z5645,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R (R Z6454 u28 28) u92 92),Z2560,Z2560⟩,Z3579⟩,⟨⟨(R u1 Z814 1),(R (R Z5270 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1796 99),(R (R Z5752 u102 102) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2821 u102 102),Z6813,(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3839⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4569 u42 42) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1105,Z5437,Z1105,Z1105⟩,⟨Z2053,(R Z5861 u127 127),Z2053,Z2053⟩,⟨(R u121 Z3048 121),Z7367,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4866 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6188,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3385,(R (R Z7767 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z5015 u42 42) u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1574,(R (R Z5664 u42 42) u106 106),Z1574,Z1574⟩,⟨(R (R Z2638 u35 35) u52 52),Z6516,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,Z3633⟩,⟨⟨(R Z887 u20 20),(R Z5309 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1836,(R (R Z5768 u42 42) u106 106),Z1836,Z1836⟩,⟨Z2863,Z6911,Z2863,Z2863⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4216 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z5358,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R (R (R Z5788 u42 42) u106 106) u127 127),Z1897,Z1897⟩,⟨(R u116 Z2917 116),Z7022,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z267,Z4688,Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R Z5469 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z457,(R Z4903 u127 127),Z457,Z457⟩,⟨(R Z1336 u92 92),Z5590,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6280 u108 108),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3488⟩,⟨⟨(R u46 Z670 46),(R Z5207 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1666 1),(R Z5704 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6584,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4381 u42 42) u93 93) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5382,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u46 Z1939 46),Z5818,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2953 121),(R (R (R Z7133 u28 28) u92 92) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4804,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,(R Z5505 u127 127),Z1177,Z1177⟩,⟨Z2251,Z6052,Z2251,Z2251⟩,⟨Z3318,Z7659,Z3318,Z3318⟩⟩,⟨⟨(R Z492 u106 106),Z4953,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1389 u92 92),(R (R Z5615 u42 42) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2522 57),Z6408,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3530⟩,⟨⟨(R u80 Z798 80),Z5241,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1737 u42 42),(R Z5728 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2761,(R Z6700 u108 108),Z2761,Z2761⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4524 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1073 u93 93),(R Z5423 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2019 71),Z5844,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z7259,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4847,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),(R (R Z5535 u93 93) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2313,Z6124,Z2313,Z2313⟩,⟨Z3353,(R (R Z7743 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4995,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u126 Z1546 126),(R Z5652 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6472,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3596⟩,⟨⟨(R u65 Z843 65),(R (R Z5274 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1803 99),(R (R Z5756 u42 42) u106 106),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2830,(R (R Z6829 u28 28) u92 92),Z2830,Z2830⟩,Z3860⟩⟩,⟨⟨⟨Z182,(R (R Z4580 u42 42) u106 106),Z182,Z182⟩,⟨Z1112,Z5441,Z1112,Z1112⟩,⟨Z2064,Z5866,Z2064,Z2064⟩,⟨(R Z3069 u127 127),(R Z7518 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4870,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),(R Z5562 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2404,Z6200,Z2404,Z2404⟩,⟨Z3413,Z7784,Z3413,Z3413⟩⟩,⟨⟨Z609,(R (R Z5019 u42 42) u106 106),Z609,Z609⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5668 u42 42) u106 106),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6532,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3661⟩,⟨⟨(R u84 Z894 84),Z5319,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1848 99),(R (R Z5772 u42 42) u106 106),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2874,(R (R Z6972 u28 28) u92 92),Z2874,Z2874⟩,(R (R Z4012 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4252 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z945 84),(R Z5366 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u102 102),Z5793,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2924,(R (R Z7058 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨Z287,Z4724,Z287,Z287⟩,⟨(R u7 Z1148 7),(R Z5480 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u35 35),Z5996,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7607,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4926 u102 102),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1340 u92 92),(R Z5600 u102 102),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u46 Z2455 46),Z6356,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3498⟩,⟨⟨Z683,(R (R Z5212 u42 42) u106 106),Z683,Z683⟩,⟨(R u65 Z1692 65),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6600,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4408 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5390,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1981 7),Z5824,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z7169 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4810,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,(R (R Z5510 u93 93) u102 102),Z1197,Z1197⟩,⟨Z2261,(R (R Z6064 u28 28) u92 92),Z2261,Z2261⟩,⟨Z3322,(R (R Z7691 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z514,(R Z4965 u127 127),Z514,Z514⟩,⟨Z1393,Z5628,Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z6418,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩,⟨⟨(R u80 Z802 80),Z5250,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5732 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2770,Z6726,Z2770,Z2770⟩,Z3826⟩⟩,⟨⟨⟨Z87,(R (R Z4555 u42 42) u106 106),Z87,Z87⟩,⟨Z1077,(R Z5427 u93 93),Z1077,Z1077⟩,⟨Z2030,Z5850,Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R (R Z7322 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4857 u102 102),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1222,(R (R (R Z5542 u42 42) u93 93) u106 106),Z1222,Z1222⟩,⟨(R Z2344 u110 110),Z6136,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3372,(R (R Z7754 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z550,(R Z5006 u102 102),Z550,Z550⟩,⟨Z1557,(R Z5656 u102 102),Z1557,Z1557⟩,⟨(R u116 Z2599 116),Z6492,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3613⟩,⟨⟨(R u65 Z854 65),Z5286,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2842,(R (R Z6842 u28 28) u92 92),Z2842,Z2842⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1119,Z5446,Z1119,Z1119⟩,⟨(R Z2078 u102 102),(R Z5871 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z7527 u28 28) u92 92) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4875 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5568 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2415,Z6224,Z2415,Z2415⟩,⟨Z3422,(R Z7791 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z621,Z5031,Z621,Z621⟩,⟨Z1606,Z5672,Z1606,Z1606⟩,⟨(R u99 Z2658 99),(R (R Z6546 u28 28) u92 92),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3689⟩,⟨⟨(R u84 Z902 84),(R Z5328 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 Z1856 116),(R (R Z5776 u42 42) u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2878,Z6986,Z2878,Z2878⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4308,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R (R Z5374 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,Z5799,Z1923,Z1923⟩,⟨(R u57 Z2945 57),Z7086,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4775,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5487 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 Z2230 99),Z6012,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3301 126),(R (R Z7643 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z478,Z4937,Z478,Z478⟩,⟨(R Z1364 u28 28),(R (R Z5607 u102 102) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u80 Z2490 80),Z6368,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3505⟩,⟨⟨(R u7 Z716 7),(R Z5223 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2738,Z6656,Z2738,Z2738⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4432 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z5405,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5829,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R (R Z7217 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4817 u93 93),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R Z1204 u20 20),(R Z5516 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2267,Z6084,Z2267,Z2267⟩,⟨Z3327,Z7697,Z3327,Z3327⟩⟩,⟨⟨Z519,(R Z4972 u93 93),Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),Z5639,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6436 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3568⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z5260 u102 102),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5742 u102 102) u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2807 126),Z6758,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4563 u42 42) u106 106),Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),Z5431,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2044,Z5854,Z2044,Z2044⟩,⟨(R u57 Z3033 57),(R (R Z7357 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4862 u42 42) u106 106),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1226 84),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6168,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3378,(R (R Z7760 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5011 u102 102) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1563,(R Z5660 u102 102),Z1563,Z1563⟩,⟨Z2626,Z6502,Z2626,Z2626⟩,Z3617⟩,⟨⟨Z873,(R Z5302 u127 127),Z873,Z873⟩,⟨Z1818,(R (R Z5764 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2852,Z6848,Z2852,Z2852⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4636,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R Z5460 u102 102),Z1126,Z1126⟩,⟨(R Z2082 u102 102),Z5960,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7540,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R Z5579 u93 93),Z1296,Z1296⟩,⟨Z2425,Z6248,Z2425,Z2425⟩,⟨Z3428,(R Z7843 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5036,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5680,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2697 116),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3699⟩,⟨⟨(R u84 Z906 84),(R (R Z5339 u93 93) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1873,(R (R Z5780 u42 42) u106 106),Z1873,Z1873⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6995 u28 28) u92 92),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4065 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4119 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,(R Z5352 u102 102),Z932,Z932⟩,⟨Z1893,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1893,Z1893⟩,⟨(R u116 Z2911 116),Z7003,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4664,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5466 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3201 126),(R (R Z7589 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z446,Z4894,Z446,Z446⟩,⟨Z1320,(R Z5587 u102 102),Z1320,Z1320⟩,⟨Z2432,Z6264,Z2432,Z2432⟩,Z3445⟩,⟨⟨Z657,Z5196,Z657,Z657⟩,⟨(R u80 Z1652 80),(R Z5697 u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2704 116),(R (R Z6568 u28 28) u92 92),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4332 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5379 u42 42) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1931,(R Z5815 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R (R Z7129 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4799 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5500,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z6036,Z2248,Z2248⟩,⟨(R u126 Z3306 126),(R (R Z7651 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z489 u106 106),Z4946,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1384,(R (R Z5612 u42 42) u106 106),Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z6392,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3522⟩,⟨⟨(R u7 Z725 7),(R (R Z5234 u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,(R Z5721 u102 102),Z1718,Z1718⟩,⟨Z2749,Z6680,Z2749,Z2749⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1062,(R Z5419 u93 93),Z1062,Z1062⟩,⟨(R u71 Z2013 71),(R Z5836 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7252 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4839 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1210,Z1210⟩,⟨(R u46 Z2302 46),Z6108,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3341,(R (R Z7738 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4991 u102 102),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u126 Z1542 126),(R Z5646 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2570,(R (R Z6456 u28 28) u92 92),Z2570,Z2570⟩,Z3589⟩,⟨⟨(R u1 Z817 1),(R (R Z5271 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1797 99),(R (R Z5753 u42 42) u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2825,(R Z6814 u108 108),Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4571 u42 42) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1106,Z5438,Z1106,Z1106⟩,⟨Z2055,Z5863,Z2055,Z2055⟩,⟨(R u121 Z3058 121),(R (R Z7491 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R Z5554 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6192,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3386,Z7770,Z3386,Z3386⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z5016 u42 42) u106 106),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1579,(R (R Z5665 u42 42) u106 106),Z1579,Z1579⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z6518 u108 108),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3639⟩,⟨⟨(R Z888 u20 20),(R Z5311 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1843 u35 35) u52 52),(R (R Z5769 u42 42) u106 106),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨Z2864,Z6953,Z2864,Z2864⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4236,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),(R Z5362 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1908,Z5790,Z1908,Z1908⟩,⟨Z2920,Z7026,Z2920,Z2920⟩⟩,⟨⟨Z268,Z4693,Z268,Z268⟩,⟨(R u7 Z1143 7),(R (R Z5470 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),(R (R Z7594 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z461,Z4922,Z461,Z461⟩,⟨(R Z1337 u92 92),Z5591,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6284,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3489⟩,⟨⟨(R u80 Z679 80),(R Z5208 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1668 1),Z5705,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2709 116),(R Z6588 u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z5383,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1942 46),Z5819,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2954 121),(R (R Z7136 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4807,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z5506,Z1182,Z1182⟩,⟨Z2252,Z6056,Z2252,Z2252⟩,⟨Z3319,(R Z7663 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z493,Z4954,Z493,Z493⟩,⟨(R Z1390 u92 92),(R (R (R Z5616 u42 42) u106 106) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2524 57),(R (R Z6410 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3545⟩,⟨⟨(R u80 Z799 80),(R Z5246 u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1741,(R Z5729 u102 102),Z1741,Z1741⟩,⟨Z2766,Z6708,Z2766,Z2766⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4548 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u93 93),(R Z5424 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5846 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3020 57),Z7262,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4848 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1219 84),(R (R Z5538 u93 93) u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2332,Z6128,Z2332,Z2332⟩,⟨Z3355,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4998,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1547 u93 93),(R (R (R Z5653 u42 42) u102 102) u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6476,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3608⟩,⟨⟨(R u65 Z845 65),(R (R Z5275 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1805 99),(R (R Z5757 u42 42) u106 106),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2836,Z6831,Z2836,Z2836⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4581 u42 42) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1114,(R Z5442 u127 127),Z1114,Z1114⟩,⟨Z2073,(R Z5868 u127 127),Z2073,Z2073⟩,⟨Z3071,(R (R Z7522 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z4872,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z5563 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2407,Z6212,Z2407,Z2407⟩,⟨Z3415,Z7786,Z3415,Z3415⟩⟩,⟨⟨Z611,(R (R (R Z5020 u42 42) u106 106) u127 127),Z611,Z611⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5669 u42 42) u106 106),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R (R Z6534 u28 28) u92 92),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3663⟩,⟨⟨Z895,Z5321,Z895,Z895⟩,⟨(R u116 (R u99 Z1850 99) 116),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R Z2875 u127 127),Z6976,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4265,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R Z5367 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u102 102),Z5794,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2928,Z7083,Z2928,Z2928⟩⟩,⟨⟨Z290,(R Z4732 u127 127),Z290,Z290⟩,⟨(R u7 Z1149 7),Z5482,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,Z5998,Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7608 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4927 u42 42) u106 106),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1341,(R Z5601 u102 102),Z1341,Z1341⟩,⟨(R u46 Z2456 46),Z6360,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3500⟩,⟨⟨(R u80 Z689 80),Z5218,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2713 116),Z6610,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5395,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1986 7),Z5825,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z7179,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4812 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1198,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1198,Z1198⟩,⟨Z2262,Z6068,Z2262,Z2262⟩,⟨Z3323,(R (R Z7692 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z515,(R Z4967 u93 93),Z515,Z515⟩,⟨Z1461,(R Z5631 u127 127),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3563⟩,⟨⟨(R u80 Z803 80),Z5251,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1761 u102 102),(R Z5734 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2771,(R (R Z6738 u28 28) u92 92),Z2771,Z2771⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4556 u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z5428 u93 93),Z1079,Z1079⟩,⟨Z2036,(R Z5851 u127 127),Z2036,Z2036⟩,⟨(R u57 Z3030 57),(R (R Z7333 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4859 u42 42) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1223,Z1223⟩,⟨(R Z2345 u110 110),Z6148,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3373,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z555,(R Z5007 u102 102),Z555,Z555⟩,⟨Z1558,(R Z5657 u102 102),Z1558,Z1558⟩,⟨(R u116 Z2602 116),(R (R Z6494 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3614⟩,⟨⟨(R u65 Z856 65),Z5287,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5761 u42 42) u106 106),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2848,(R (R Z6843 u28 28) u92 92),Z2848,Z2848⟩,Z3866⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z4588 u42 42) u106 106) u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1123,(R Z5453 u127 127),Z1123,Z1123⟩,⟨(R Z2079 u102 102),(R Z5872 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7530 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5572 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2417,Z6232,Z2417,Z2417⟩,⟨Z3424,(R Z7793 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z623,Z5033,Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5673,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2693 116),(R (R Z6548 u28 28) u92 92),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3690⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1860 116),(R (R Z5777 u42 42) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2888,(R Z6988 u108 108),Z2888,Z2888⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4313 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R Z5375 u42 42) u106 106),Z961,Z961⟩,⟨Z1925,Z5800,Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R (R Z7097 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4778,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1165 71),Z5490,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 Z2233 99),(R Z6014 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3302 126),(R (R Z7646 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z480,Z4940,Z480,Z480⟩,⟨(R Z1365 u28 28),(R (R Z5608 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u80 Z2500 80),Z6370,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3506⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6660 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4449,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z5407 u127 127),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5831 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7235,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R (R Z4825 u93 93) u127 127),Z334,Z334⟩,⟨(R Z1205 u20 20),(R Z5517 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,(R Z6086 u108 108),Z2295,Z2295⟩,⟨Z3333,(R (R Z7733 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z522,(R Z4980 u102 102),Z522,Z522⟩,⟨(R (R Z1471 u30 30) u61 61),Z5640,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z6440,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3570⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z5261 u102 102),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u99 Z1792 99),(R Z5748 u102 102),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u126 Z2809 126),(R Z6760 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3832⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4564 u42 42) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5432 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,(R Z5856 u127 127),Z2047,Z2047⟩,⟨(R u57 Z3034 57),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4863 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6172,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3380,(R (R Z7762 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z5012 u42 42) u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1564,(R Z5661 u102 102),Z1564,Z1564⟩,⟨Z2631,Z6504,Z2631,Z2631⟩,Z3619⟩,⟨⟨Z882,Z5303,Z882,Z882⟩,⟨Z1829,(R (R Z5765 u42 42) u106 106),Z1829,Z1829⟩,⟨Z2854,(R Z6852 u108 108),Z2854,Z2854⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4644,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5462 u102 102),Z1127,Z1127⟩,⟨Z2083,Z5964,Z2083,Z2083⟩,⟨(R u126 Z3195 126),(R (R Z7568 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4887,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5580 u93 93) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2426,Z6252,Z2426,Z2426⟩,Z3430⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5040,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u80 Z1635 80),(R Z5686 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2698 116),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3703⟩,⟨⟨Z908,Z5340,Z908,Z908⟩,⟨Z1874,(R (R Z5781 u42 42) u106 106),Z1874,Z1874⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6996 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4213 u42 42) u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,(R (R Z5353 u42 42) u106 106),Z935,Z935⟩,⟨Z1894,(R (R Z5786 u42 42) u106 106),Z1894,Z1894⟩,⟨Z2914,Z7010,Z2914,Z2914⟩⟩,⟨⟨Z247,(R Z4672 u127 127),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R Z5467 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z5980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3203 126),(R (R Z7591 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z452,Z4896,Z452,Z452⟩,⟨Z1322,(R (R Z5588 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2438,Z6272,Z2438,Z2438⟩,Z3446⟩,⟨⟨(R u46 Z659 46),(R (R Z5198 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1654 u92 92),Z5698,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6572,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3752⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4364,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1002 84),(R (R Z5380 u42 42) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1935 46),(R Z5816 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2951 121),(R (R Z7131 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4800,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5502 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z6040,Z2249,Z2249⟩,⟨(R Z3315 u127 127),Z7652,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z490 u106 106),Z4950,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1386,(R (R Z5613 u42 42) u106 106),Z1386,Z1386⟩,⟨(R u57 Z2515 57),Z6400,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3524⟩,⟨⟨(R u80 Z796 80),Z5235,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1724,(R Z5726 u102 102),Z1724,Z1724⟩,⟨Z2751,Z6688,Z2751,Z2751⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4513 u42 42) u102 102) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),(R (R Z5420 u93 93) u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5837 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4840,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,(R Z5525 u93 93),Z1212,Z1212⟩,⟨(R u46 Z2304 46),Z6114,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3351,(R (R Z7740 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4992 u42 42) u106 106),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u126 Z1544 126),(R Z5649 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6460,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3591⟩,⟨⟨(R u1 Z823 1),(R (R Z5272 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1799 99),(R (R Z5754 u42 42) u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2826,Z6821,Z2826,Z2826⟩,Z3858⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4576 u42 42) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1107,Z5439,Z1107,Z1107⟩,⟨Z2061,Z5864,Z2061,Z2061⟩,⟨(R u121 Z3059 121),(R (R Z7502 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5560 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2401,(R (R Z6194 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3388,(R Z7772 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z599,(R (R Z5017 u42 42) u106 106),Z599,Z599⟩,⟨Z1584,(R (R Z5666 u42 42) u106 106),Z1584,Z1584⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6520 u108 108),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3641⟩,⟨⟨(R u84 Z891 84),Z5315,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1845 99),(R (R Z5770 u42 42) u106 106),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2872 u127 127),(R Z6955 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4009 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4240,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R (R (R Z5363 u42 42) u102 102) u106 106),Z943,Z943⟩,⟨Z1911,Z5791,Z1911,Z1911⟩,⟨(R u116 Z2921 116),(R (R Z7043 u28 28) u92 92),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z269,Z4709,Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R Z5471 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R (R Z5990 u28 28) u92 92),Z2189,Z2189⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7596 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4923 u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1338 u92 92),(R Z5597 u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6292,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3493⟩,⟨⟨(R u80 Z680 80),Z5209,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1677 1),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6592,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5384,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1947 u54 54),Z5820,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2955 121),Z7139,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4808,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1186,(R Z5507 u127 127),Z1186,Z1186⟩,⟨Z2259,Z6060,Z2259,Z2259⟩,⟨Z3320,(R (R Z7688 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z496,(R (R Z4956 u42 42) u106 106),Z496,Z496⟩,⟨(R Z1391 u92 92),Z5621,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2535 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3546⟩,⟨⟨(R u80 Z800 80),(R Z5247 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1754,(R Z5730 u102 102),Z1754,Z1754⟩,⟨Z2767,Z6723,Z2767,Z2767⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4551 u102 102) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u93 93),(R Z5425 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5847,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3021 57),(R Z7268 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4849 u42 42) u102 102) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R (R Z5539 u93 93) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,(R (R Z6130 u28 28) u92 92),Z2336,Z2336⟩,⟨Z3357,(R (R Z7745 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z546,(R (R (R Z5002 u42 42) u102 102) u106 106),Z546,Z546⟩,⟨Z1553,(R Z5654 u102 102),Z1553,Z1553⟩,⟨(R u116 Z2589 116),(R Z6480 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3609⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1808 99),(R (R Z5758 u42 42) u106 106),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2838,Z6834,Z2838,Z2838⟩,Z3862⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4583 u42 42) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1116,(R Z5443 u102 102),Z1116,Z1116⟩,⟨Z2074,Z5869,Z2074,Z2074⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7525 u28 28) u92 92),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4873,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5565 u93 93) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2411,Z6216,Z2411,Z2411⟩,⟨Z3417,(R Z7787 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z615,Z5021,Z615,Z615⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5670 u42 42) u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u99 Z2651 99),(R (R Z6536 u28 28) u92 92),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3665⟩,⟨⟨Z899,(R Z5326 u127 127),Z899,Z899⟩,⟨(R u99 Z1851 99),(R (R Z5774 u42 42) u106 106),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2876 u127 127),Z6977,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4275 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R (R Z5372 u102 102) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1921 u102 102),Z5796,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2939 57),Z7084,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R (R Z4741 u42 42) u106 106),Z294,Z294⟩,⟨(R u71 Z1158 71),Z5484,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 Z2226 99),Z6008,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7623 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z469,Z4929,Z469,Z469⟩,⟨Z1358,(R Z5603 u102 102),Z1358,Z1358⟩,⟨Z2459,(R (R Z6362 u28 28) u92 92),Z2459,Z2459⟩,Z3501⟩,⟨⟨(R u80 Z692 80),(R Z5221 u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1695 65),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,(R Z6614 u108 108),Z2719,Z2719⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4427 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5396 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5827 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z7185,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4813 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,(R Z5513 u93 93),Z1202,Z1202⟩,⟨(R Z2263 u42 42),Z6070,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3325,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z517,(R (R Z4968 u93 93) u102 102),Z517,Z517⟩,⟨Z1464,Z5634,Z1464,Z1464⟩,⟨(R u121 Z2544 121),Z6432,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3564⟩,⟨⟨(R u80 Z804 80),(R Z5257 u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1762 u106 106),(R Z5736 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2800 126),Z6742,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4560 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5429 u93 93),Z1082,Z1082⟩,⟨Z2041,(R Z5852 u127 127),Z2041,Z2041⟩,⟨(R u57 Z3031 57),Z7337,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4860 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R (R (R Z5544 u42 42) u93 93) u106 106),Z1224,Z1224⟩,⟨(R Z2346 u110 110),Z6152,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3375,(R (R Z7756 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z561,(R Z5009 u102 102),Z561,Z561⟩,⟨Z1560,(R Z5658 u102 102),Z1560,Z1560⟩,⟨Z2611,(R (R Z6496 u28 28) u92 92),Z2611,Z2611⟩,Z3615⟩,⟨⟨Z859,Z5288,Z859,Z859⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5762 u42 42) u106 106),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2850,(R (R (R Z6844 u28 28) u92 92) u108 108),Z2850,Z2850⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4624,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1124,Z1124⟩,⟨(R Z2080 u102 102),Z5954,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3120 u92 92) u108 108),Z7531,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4882 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u93 93),(R (R Z5576 u93 93) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2420,Z6240,Z2420,Z2420⟩,⟨Z3425,Z7836,Z3425,Z3425⟩⟩,⟨⟨Z625,Z5034,Z625,Z625⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5678,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),(R (R Z6550 u28 28) u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3691⟩,⟨⟨(R u84 Z904 84),(R Z5335 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u116 Z1863 116),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6992 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4316 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u67 67),(R (R Z5376 u42 42) u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u46 Z1926 46),(R Z5806 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2947 57),(R (R Z7108 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4782,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5493 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 Z2235 99),(R Z6016 u108 108),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3303 126),(R (R Z7647 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z483,(R Z4941 u102 102),Z483,Z483⟩,⟨Z1378,(R (R Z5609 u42 42) u106 106),Z1378,Z1378⟩,⟨(R (R Z2501 u108 108) u110 110),Z6380,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3517⟩,⟨⟨(R u7 Z720 7),(R Z5228 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6664,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R Z5411 u127 127),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z5832,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R (R Z7248 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4828 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),(R Z5519 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2297 46),Z6092,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3335,(R (R Z7735 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z523,(R (R Z4981 u42 42) u106 106),Z523,Z523⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5642 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z6448,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3572⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R (R Z5268 u42 42) u106 106),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u99 Z1793 99),(R Z5750 u102 102),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u126 Z2813 126),(R (R Z6808 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3833⟩⟩,⟨⟨⟨Z163,(R (R Z4567 u42 42) u106 106),Z163,Z163⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5433 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2049,Z5857,Z2049,Z2049⟩,⟨(R u121 Z3046 121),(R (R Z7359 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R (R Z4864 u42 42) u106 106),Z387,Z387⟩,⟨Z1232,(R (R (R Z5548 u42 42) u93 93) u106 106),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6180,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3382,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z574,(R (R Z5013 u42 42) u106 106),Z574,Z574⟩,⟨Z1566,(R (R Z5662 u102 102) u127 127),Z1566,Z1566⟩,⟨(R (R Z2634 u35 35) u52 52),Z6512,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3620⟩,⟨⟨Z884,Z5304,Z884,Z884⟩,⟨Z1831,(R (R Z5766 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2855,Z6857,Z2855,Z2855⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4648 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R Z5463 u102 102) u127 127),Z1128,Z1128⟩,⟨(R u57 Z2097 57),Z5968,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3197 126),Z7577,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z436,(R Z4888 u127 127),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5581 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2427,(R (R Z6254 u28 28) u92 92),Z2427,Z2427⟩,Z3437⟩,⟨⟨(R Z650 u93 93),(R Z5041 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u80 Z1640 80),Z5688,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6558 u28 28) u92 92),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3706⟩,⟨⟨Z910,(R (R Z5342 u42 42) u106 106),Z910,Z910⟩,⟨Z1879,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1879,Z1879⟩,⟨(R u116 Z2905 116),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31975 ok31975)
