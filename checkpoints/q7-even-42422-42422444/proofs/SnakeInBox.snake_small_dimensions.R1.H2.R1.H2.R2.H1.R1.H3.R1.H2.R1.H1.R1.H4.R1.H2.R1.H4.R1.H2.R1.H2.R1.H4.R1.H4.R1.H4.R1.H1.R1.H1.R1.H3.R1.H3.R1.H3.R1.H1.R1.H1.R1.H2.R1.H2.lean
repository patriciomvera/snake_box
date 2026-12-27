import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562444922938) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 1008906378532257846) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 111059801817096) (lf 44535120453641) (lf 44535120453641)) (lf 62129856913489)) (node (node (lf 1646729) (lf 8412526031313100505116) (lf 1646729) (lf 1646729)) (node (lf 7449485359) (lf 1116998268757835840) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595529) (lf 7453205264187376533526) (lf 132505178595529) (lf 132505178595529)) (lf 1720444884563640414)) (node (node (lf 5570224147) (lf 7084369473998944649260) (lf 5570224147) (lf 5570224147)) (node (lf 99517816152213) (lf 1080981565829988428) (lf 99517816152213) (lf 99517816152213)) (node (lf 745557) (lf 114360350015526) (lf 745557) (lf 745557)) (lf 3211559)) (node (node (lf 1946329101) (lf 8043645206227906461748) (lf 1946329101) (lf 1946329101)) (node (lf 141300197630113) (lf 1103472077786349576) (lf 141300197630113) (lf 141300197630113)) (lf 1099008066820014244) (lf 3457381))) (node (node (node (lf 1597573) (lf 1035933476740448320) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 105558217064506) (lf 15503646887) (lf 15503646887)) (node (lf 936859236700815496) (lf 7453151215494289850380) (lf 936859236700815496) (lf 936859236700815496)) (lf 1153054011597390000)) (node (node (lf 95118293082253) (lf 85770363158556) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 1035933475868033088) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 7010483408616565243930) (lf 5839151123) (lf 5839151123)) (lf 3252619)) (node (node (lf 10537312403) (lf 864785691555921964) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 125352782102604) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418639) (lf 107764890763326) (lf 69825364418639) (lf 69825364418639)) (lf 3391797)) (node (node (lf 4228128799) (lf 1116991671688069172) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1103489671583268896) (lf 15235326147) (lf 15235326147)) (lf 1108016365720846534) (lf 3506547))) (node (node (node (lf 2483134469) (lf 136347495530503) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 125351037075514) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 720652913172807692) (lf 5436465227) (lf 5436465227)) (lf 2007269)) (node (node (lf 1433739) (lf 1008892084881031196) (lf 1433739) (lf 1433739)) (node (lf 16174686383) (lf 1080973869248577608) (lf 16174686383) (lf 16174686383)) (node (lf 14967038163) (lf 10738270240) (lf 14967038163) (lf 14967038163)) (lf 3195149)) (node (node (lf 10805764245) (lf 1080958476085723180) (lf 10805764245) (lf 10805764245)) (node (lf 12685058221) (lf 1035951066443415636) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 130855843250256) (lf 17248821471) (lf 17248821471)) (lf 3440961)) (node (node (lf 12953329821) (lf 8855473082258443518004) (lf 12953329821) (lf 12953329821)) (node (lf 125907571875973) (lf 16443326538) (lf 125907571875973) (lf 125907571875973)) (lf 16040878283) (lf 3473791))) (node (node (node (lf 188423) (lf 1117018061242564708) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 1080983764853276730) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 855760901994168332) (lf 16040714443) (lf 16040714443)) (lf 16577650871)) (node (node (lf 9731940489) (lf 8412724189696705167388) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 9150611991234194735176) (lf 3959873587) (lf 3959873587)) (node (lf 2040033) (lf 792723701350400036) (lf 2040033) (lf 2040033)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 1080958477025542188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 8412724223781565628506) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007363) (lf 8781650087062056714310) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 15235063971) (lf 9150449851752004452406) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 7453115184498247565320) (lf 127007486189767) (lf 127007486189767)) (lf 62129856897103) (lf 1116987274916986924)))) (node (node (node (node (lf 548869) (lf 9328820282) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 100064014532662) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 7231979435594699227144) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792662138960)) (node (node (lf 352267) (lf 819740899189112860) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1008911876090396736) (lf 4228243495) (lf 4228243495)) (node (lf 132505178546321) (lf 91269531746326) (lf 132505178546321) (lf 132505178546321)) (lf 17249018097)) (node (node (lf 14161191059) (lf 8855256905078282829868) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 1035947767908483148) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794701) (lf 7010555475006696325162) (lf 794701) (lf 794701)) (lf 3326247)) (node (node (lf 103914386186389) (lf 8043681235024925491252) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595480224) (lf 1103490769484300296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 57731273252903) (lf 3457383))) (node (node (node (lf 1335435) (lf 109960223162440) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 1116998268757737530) (lf 11879637129) (lf 11879637129)) (node (lf 13893198019) (lf 7453160222693544607756) (lf 13893198019) (lf 13893198019)) (lf 1666396739890462770)) (node (node (lf 774698310208405636) (lf 8043645193033766928412) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446959) (lf 981894675969966152) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 7010555466210603302938) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 12147990677) (lf 8855301941074556616748) (lf 12147990677) (lf 12147990677)) (node (lf 1107989974220161174) (lf 131949851967564) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025195727) (lf 108864805060676) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 6375596059) (lf 1026919677798547508) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 16443031590) (lf 14161633475) (lf 14161633475)) (lf 1108016365720617126) (lf 3408249))) (node (node (node (lf 4630814725) (lf 119856096297044) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 8456339514) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 91268860657676) (lf 5302214727) (lf 5302214727)) (lf 8121147479)) (node (node (lf 927837190414745734) (lf 1116978477548535836) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16174686381) (lf 8265105225299742343240) (lf 16174686381) (lf 16174686381)) (node (lf 14967038103) (lf 7674701306558673305632) (lf 14967038103) (lf 14967038103)) (lf 3326221)) (node (node (lf 1319063) (lf 1008900880974118956) (lf 1319063) (lf 1319063)) (node (lf 35738356244535) (lf 1035953265466703956) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821457) (lf 7674728344649111994430) (lf 17248821457) (lf 17248821457)) (lf 3178821)) (node (node (lf 123708011454621) (lf 100061195747382) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026930679425286276) (lf 16443621486) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 130857723248810) (lf 85771235721244))) (node (node (node (lf 1237127) (lf 1117024658312331376) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 136347898544186) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 8191264172823892541452) (lf 1712209) (lf 1712209)) (lf 206716307161192)) (node (node (lf 10805715081) (lf 8855464061865049227292) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 9150666034429723279432) (lf 12148170915) (lf 12148170915)) (node (lf 6376087635) (lf 11006705700) (lf 6376087635) (lf 6376087635)) (lf 3195163)) (node (node (lf 119857237680266) (lf 819754093865517108) (lf 119857237680266) (lf 119857237680266)) (node (lf 12819284142) (lf 9150621008329054142554) (lf 12819284142) (lf 12819284142)) (lf 1876069) (lf 3391829)) (node (node (lf 8338730055520019054755) (lf 8486403093894271664182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 6125012661583527231496) (lf 127008023044291) (lf 127008023044291)) (lf 69826438291535) (lf 98965375254580)))) (node (node (node (node (lf 286739) (lf 131950724382778) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 981884782781349942) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 8781505937789120135176) (lf 110514274869385) (lf 110514274869385)) (lf 132507191877809)) (node (node (lf 1400971) (lf 8855256896282189807644) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1116998268757901376) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360086160) (lf 111060741341206) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17248952513)) (node (node (lf 12013756563) (lf 94563100737580) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1026943867054456908) (lf 34638307581975) (lf 34638307581975)) (node (lf 630813) (lf 111062083518506) (lf 630813) (lf 630813)) (lf 3260715)) (node (node (lf 103914386137229) (lf 9150485879449511854132) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 1103489670241091596) (lf 4765294659) (lf 4765294659)) (lf 108203214782563847118798918) (lf 3375473))) (node (node (node (lf 1597603) (lf 9060384844) (lf 1597603) (lf 1597603)) (node (lf 96768164659336) (lf 1026930672914726970) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921925) (lf 84671790792716) (lf 44535388921925) (lf 44535388921925)) (lf 2023651)) (node (node (lf 253969) (lf 900805693018800156) (lf 253969) (lf 253969)) (node (lf 62126769446929) (lf 1080973869248512072) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933397) (lf 10335617050) (lf 5704933397) (lf 5704933397)) (lf 3383707)) (node (node (lf 1237015) (lf 8486403088396713525292) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1117010363385823316) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 111063962566726) (lf 123160269373646) (lf 123160269373646)) (lf 3359035)) (node (node (lf 1318945) (lf 98964502904884) (lf 1318945) (lf 1318945)) (node (lf 46734412128323) (lf 16443064362) (lf 46734412128323) (lf 46734412128323)) (lf 66528037642343) (lf 3539321))) (node (node (node (lf 13221568645) (lf 136347495596043) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 126450682986554) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 792710507210866700) (lf 7449731143) (lf 7449731143)) (lf 8523800631)) (node (node (lf 3288473613) (lf 1008892084881096732) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 8265123239698251857992) (lf 16174817457) (lf 16174817457)) (node (lf 15101255881) (lf 8191264183819008819232) (lf 15101255881) (lf 15101255881)) (lf 3260687)) (node (node (lf 1220745) (lf 963864886713696300) (lf 1220745) (lf 1220745)) (node (lf 35738356211743) (lf 1080990361923141716) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040483) (lf 7674755366246876266558) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 1335331) (lf 1116992771199549494) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 1103496271203270726) (lf 56629748359235) (lf 56629748359235)) (lf 1974509) (lf 1116978478823964700))) (node (node (node (lf 1188959098322862084) (lf 7379472334386467536924) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707655931444491223180) (lf 900825487046672448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 7453205263087864905748) (lf 62128917192781) (lf 62128917192781)) (lf 2105589)) (node (node (lf 14027071633) (lf 9150620974244193681436) (lf 14027071633) (lf 14027071633)) (node (lf 819754100241744018) (lf 119852807913548) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610245066907) (lf 7453376408669798318116) (lf 122610245066907) (lf 122610245066907)) (lf 3326235)) (node (node (lf 18143888236565) (lf 900818886352912436) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 8855473108646722584676) (lf 175926223028272) (lf 175926223028272)) (lf 1603338648727339044) (lf 3244383)) (node (node (lf 55528894275589) (lf 100061195894838) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466154191170060422) (lf 7453205256490795139080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194319) (lf 1026919677798285319)))) (node (node (node (node (lf 1106053) (lf 105562445086784) (lf 1106053) (lf 1106053)) (node (lf 12282290339) (lf 1035927978309894198) (lf 12282290339) (lf 12282290339)) (node (lf 14027399365) (lf 8191264170624869285896) (lf 14027399365) (lf 14027399365)) (lf 1153054011731837104)) (node (node (lf 80999653353768227677749252) (lf 85767007715356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 8412697187890150195264) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 7453340372176197894166) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 46732801122323) (lf 1035922479140782124) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 123153758814284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 11812012080) (lf 69825498701915) (lf 69825498701915)) (lf 3178801)) (node (node (lf 846763051944411276) (lf 1008905279020564532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97322144410151951708749891) (lf 16442884116) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 127008828350631) (lf 3482023))) (node (node (node (lf 1409359877) (lf 119856096297036) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 109959619084346) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 7010483400919983849484) (lf 5436448837) (lf 5436448837)) (lf 1859763)) (node (node (lf 81605370723245044590002182) (lf 9150485866255372320796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 981894675970031688) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 7674611234566125731872) (lf 52232641372183) (lf 52232641372183)) (lf 3260681)) (node (node (lf 84023517546408279781031942) (lf 981879282807177260) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 1080983764853276756) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 114362765934666) (lf 6510338081) (lf 6510338081)) (lf 3277119)) (node (node (lf 87046201075363972919820304) (lf 8855419039062914973748) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 1103490772168654896) (lf 55531042054213) (lf 55531042054213)) (lf 62129454227529) (lf 3359103))) (node (node (node (lf 11074183301) (lf 1080983764853276679) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1080981565829988410) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 9396092940) (lf 14966989007) (lf 14966989007)) (lf 16712130791)) (node (node (lf 5435957257) (lf 1116978477548601372) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8855446071655795523656) (lf 1466419) (lf 1466419)) (node (lf 1761481) (lf 91270471270436) (lf 1761481) (lf 1761481)) (lf 3227925)) (node (node (lf 32437673631771) (lf 8486529189186280128556) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705591) (lf 131949851967572) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 999903577860980798) (lf 1876195) (lf 1876195)) (lf 3195211)) (node (node (lf 3422904355) (lf 864791189650931766) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 134703731245130) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177901) (lf 94567060308012))) (node (node (node (lf 1188989885118226438) (lf 8486276978811053899804) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1433647) (lf 1008911876090331200) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 5903651740395191353366) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007229)) (node (node (lf 1812111379) (lf 810742496027377708) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 131948912214092) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489244826) (lf 104464745218086) (lf 122060489244826) (lf 122060489244826)) (lf 3277089)) (node (node (lf 1946378261) (lf 1026919677798334516) (lf 1946378261) (lf 1946378261)) (node (lf 106115691421857) (lf 9150666050922397696102) (lf 106115691421857) (lf 106115691421857)) (lf 1099008066820260036) (lf 3514795)) (node (node (lf 15369281699) (lf 1080963973643862070) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 7010528434717234380808) (lf 44535120453701) (lf 44535120453701)) (lf 16040911055) (lf 100061195714571))))) (node (node (node (node (node (lf 90117) (lf 5100748811) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 1026920777310175286) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 114358336749576) (lf 57729259986953) (lf 57729259986953)) (lf 62129856913457)) (node (node (lf 1138699) (lf 8486313007608072929308) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 105561572606016) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 7674566193072293806102) (lf 132506252353743) (lf 132506252353743)) (lf 1720444884563640382)) (node (node (lf 10134659219) (lf 819749695282135084) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 1117010363385823308) (lf 103915996881045) (lf 103915996881045)) (node (lf 745549) (lf 122056931524646) (lf 745549) (lf 745549)) (lf 3227943)) (node (node (lf 88521223397525) (lf 864790092957876276) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305052832) (lf 1103475376321282056) (lf 869299194305052832) (lf 869299194305052832)) (lf 1892455) (lf 3539301))) (node (node (node (lf 1335431) (lf 1080969473014235200) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 105558753935418) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 5903633720499123699724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947)) (node (node (lf 95118293049477) (lf 7379562406379015110684) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1116998269160849472) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 7453205266386399789082) (lf 6107586627) (lf 6107586627)) (lf 3260675)) (node (node (lf 12147925139) (lf 864785692092792876) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322647) (lf 1080990361923141708) (lf 135802505322647) (lf 135802505322647)) (node (lf 105784551419033653416149022) (lf 108864402407486) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424565)) (node (node (lf 6375612447) (lf 98964502839348) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 16443015204) (lf 13624729795) (lf 13624729795)) (lf 1108016365720846502) (lf 3539315))) (node (node (node (lf 4630618117) (lf 136347495530507) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 126450682921018) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 8781370831999322030092) (lf 5436465223) (lf 5436465223)) (lf 2007221)) (node (node (lf 1695883) (lf 1026906483658948636) (lf 1695883) (lf 1695883)) (node (lf 132504104607919) (lf 1117002666804412488) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134471) (lf 130852622024736) (lf 14430134471) (lf 14430134471)) (lf 3244301)) (node (node (lf 10134659209) (lf 1116987273641558060) (lf 10134659209) (lf 10134659209)) (node (lf 12685058205) (lf 1080987063388209236) (lf 12685058205) (lf 12685058205)) (node (lf 15101321377) (lf 14899019870) (lf 15101321377) (lf 15101321377)) (lf 3522881)) (node (node (lf 15100813469) (lf 9150666023434607001652) (lf 15100813469) (lf 15100813469)) (node (lf 125357748953282) (lf 16443375696) (lf 125357748953282) (lf 125357748953282)) (lf 16040878251) (lf 3539327))) (node (node (node (lf 319495) (lf 125353654730852) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1035953265466703930) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 7453367388276404027404) (lf 14966972615) (lf 14966972615)) (lf 1117028512710705334)) (node (node (lf 10805715085) (lf 8486511165991677591580) (lf 10805715085) (lf 10805715085)) (node (lf 3959840803) (lf 1026930674659786824) (lf 3959840803) (lf 3959840803)) (node (lf 2040009) (lf 108862657576996) (lf 2040009) (lf 2040009)) (lf 3293463)) (node (node (lf 85232590957989897477251082) (lf 819754092120686644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12886466742) (lf 1008926171754922074) (lf 12886466742) (lf 12886466742)) (lf 15504007331) (lf 3244369)) (node (node (lf 11476983971) (lf 900819986133090358) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 7453151213295266594824) (lf 127008023060679) (lf 127008023060679)) (lf 62129856897071) (lf 94566456066055)))) (node (node (node (node (lf 548871) (lf 123154631229498) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 963870384271835190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 7305766411889671651336) (lf 57729796874249) (lf 57729796874249)) (lf 1657386792662138928)) (node (node (lf 614411) (lf 819740899725983772) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1026926274868314176) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 747680008495218710) (lf 132506252353681) (lf 132506252353681)) (lf 17249018081)) (node (node (lf 10403111059) (lf 819749698637578284) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 1080983764853276748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794653) (lf 7453277332776530870314) (lf 794653) (lf 794653)) (lf 3162411)) (node (node (lf 103914386186381) (lf 8265042163909842763828) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231053472) (lf 1103496267042521096) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 61029808365639) (lf 3285391))) (node (node (node (lf 1597579) (lf 963880277192015879) (lf 1597579) (lf 1597579)) (node (lf 11879620745) (lf 105561572507706) (lf 11879620745) (lf 11879620745)) (node (lf 14698537163) (lf 675616916899020812) (lf 14698537163) (lf 14698537163)) (lf 2023669)) (node (node (lf 774704907479523466) (lf 8412580074508629049372) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416605713) (lf 1008916274136842312) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 7453277323980437848090) (lf 14698569923) (lf 14698569923)) (lf 3449251)) (node (node (lf 12147925125) (lf 864785694911365164) (lf 12147925125) (lf 12147925125)) (node (lf 1107986125593821334) (lf 136347898544204) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245099727) (lf 111063828348996) (lf 122610245099727) (lf 122610245099727)) (lf 3408183)) (node (node (lf 4228112407) (lf 1035926877187506228) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1103489671985922086) (lf 15235375299) (lf 15235375299)) (lf 62129454243941) (lf 3424633))) (node (node (node (lf 9463472261) (lf 123154362794068) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 119852807913530) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 7010528436916257636364) (lf 6375989323) (lf 6375989323)) (lf 8121147447)) (node (node (lf 1187857) (lf 85770363306012) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 8412679177889687191624) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430036119) (lf 855771897110446112) (lf 14430036119) (lf 14430036119)) (lf 3162383)) (node (node (lf 1237129) (lf 1026915279752036396) (lf 1237129) (lf 1237129)) (node (lf 35738356244527) (lf 1080989262411497556) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101206689) (lf 882809987549134910) (lf 15101206689) (lf 15101206689)) (lf 3162439)) (node (node (lf 15101075617) (lf 963870381587251254) (lf 15101075617) (lf 15101075617)) (node (lf 125357547602052) (lf 1103490773510832196) (lf 125357547602052) (lf 125357547602052)) (lf 130857723052202) (lf 85767544340487))) (node (node (node (lf 1368199) (lf 131950724497520) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 900825483691229248) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 8781559983183671934988) (lf 53331750412365) (lf 53331750412365)) (lf 25233924214)) (node (node (lf 11879456905) (lf 9150611967044938924060) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 1080973870188331080) (lf 12148170899) (lf 12148170899)) (node (lf 6376087579) (lf 7453340379872779288612) (lf 6376087579) (lf 6376087579)) (lf 3244315)) (node (node (lf 981870491076804746) (lf 8043600170231632674868) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 8855473106447699329120) (lf 1581121) (lf 1581121)) (lf 57731139264549) (lf 3359063)) (node (node (lf 1351717) (lf 8855337975369133785142) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 7010456377123196321800) (lf 127008023109831) (lf 127008023109831)) (lf 69826438291503) (lf 98961684070407)))) (node (node (node (node (lf 548883) (lf 136348770959418) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 8855446061760190873654) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399367) (lf 7453367386077380771848) (lf 14027399367) (lf 14027399367)) (lf 132507057660081)) (node (node (lf 1663115) (lf 819740902544556060) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 105561572671552) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670224) (lf 114359276273686) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17248821441)) (node (node (lf 14161240211) (lf 94563637608492) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 1035951066443415628) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 11409358890) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 720662262378037388) (lf 900818889976905780) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 1103490769752735756) (lf 5033730115) (lf 5033730115)) (lf 108203214782563847118798886) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 5637767179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11141415048) (lf 1035937872303685690) (lf 11141415048) (lf 11141415048)) (node (lf 44535388921869) (lf 7453178237092054122508) (lf 44535388921869) (lf 44535388921869)) (lf 2023635)) (node (node (lf 385041) (lf 8265042150715703230492) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 1117002666804346952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704818709) (lf 855768598575562778) (lf 5704818709) (lf 5704818709)) (lf 3178761)) (node (node (lf 47832447049751) (lf 900814491930394668) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414164371814629418) (lf 1008926169741606996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269340878) (lf 114362497499206) (lf 123160269340878) (lf 123160269340878)) (lf 3391803)) (node (node (lf 10625612834976808796176) (lf 8412679166894570913844) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505150531) (lf 1103489672254357546) (lf 55530505150531) (lf 55530505150531)) (lf 62129454243913) (lf 3187075))) (node (node (node (lf 10000375941) (lf 136348770959444) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 131948912214074) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 107761535320076) (lf 7449862223) (lf 7449862223)) (lf 7986798679)) (node (node (lf 5435957261) (lf 1026906483659014172) (lf 5435957261) (lf 5435957261)) (node (lf 16174686353) (lf 8412697192288196706376) (lf 16174686353) (lf 16174686353)) (node (lf 16711950551) (lf 909815092638990368) (lf 16711950551) (lf 16711950551)) (lf 3293455)) (node (node (lf 1319049) (lf 8412697176895033917484) (lf 1319049) (lf 1319049)) (node (lf 69823350956087) (lf 1117019159478976596) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778806339) (lf 909831585313407038) (lf 6778806339) (lf 6778806339)) (lf 3293511)) (node (node (lf 2617548835) (lf 100064014319670) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 1103503967784779846) (lf 56630151028807) (lf 56630151028807)) (lf 1941733) (lf 819749693805658119))) (node (node (node (lf 9740205138888510980100) (lf 774704902915325980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 105558754033728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 91269397528596) (lf 62128917192777) (lf 62128917192777)) (lf 2105581)) (node (node (lf 14027202705) (lf 1080949680932519964) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 123151745450060) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 93469628776486) (lf 122610245001371) (lf 122610245001371)) (lf 3178785)) (node (node (lf 18143888236557) (lf 98961147248692) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 9150621013826612281444) (lf 175926223028256) (lf 175926223028256)) (lf 1603336999258325028) (lf 3277151)) (node (node (lf 10773348923200854310916) (lf 981884780365316150) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489772093574) (lf 6272640657369000624136) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175194287) (lf 1116991672963498036)))) (node (node (node (node (lf 1138821) (lf 1008911876090232843) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 1080963974583681078) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 8781559980984648679432) (lf 114912455598217) (lf 114912455598217)) (lf 1085498367919390896)) (node (node (lf 81000833945388945089052676) (lf 85767544586268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 8486484164185122619456) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 7674701301061115166742) (lf 5839167571) (lf 5839167571)) (lf 3195139)) (node (node (lf 46732801187861) (lf 1080958476085575724) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503480342) (lf 1035953265466703948) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701911) (lf 7305766433879904206896) (lf 69825498701911) (lf 69825498701911)) (lf 3211569)) (node (node (lf 846764701413179532) (lf 1026919677798481972) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13356277955) (lf 1103489670777962516) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 3359091))) (node (node (node (lf 2483101701) (lf 123154362794060) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 5637767226) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 7305631306099873546252) (lf 44535388872717) (lf 44535388872717)) (lf 1728691)) (node (node (lf 1187979) (lf 900805695837372444) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 1008916274136907848) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 108862389141536) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293449)) (node (node (lf 12282159251) (lf 1008900880974053420) (lf 12282159251) (lf 12282159251)) (node (lf 12953559221) (lf 1117012562409111636) (lf 12953559221) (lf 12953559221)) (node (lf 53332689952801) (lf 13556842570) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 10625756967207516225552) (lf 8855446060660679245876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 134701986414640) (lf 55531042086981) (lf 55531042086981)) (lf 66527500738633) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1117012563684425818) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 117656200593466) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 7231979437793722482700) (lf 16040730831) (lf 16040730831)) (lf 16712130743)) (node (node (lf 3288604689) (lf 85770363371548) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1008916276150272072) (lf 3691421747) (lf 3691421747)) (node (lf 2040023) (lf 7010528450110397169700) (lf 2040023) (lf 2040023)) (lf 3162391)) (node (node (lf 50031738724379) (lf 9150611975841031946284) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 136347898544212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 7674755370644922777670) (lf 15369789635) (lf 15369789635)) (lf 3244363)) (node (node (lf 11208532131) (lf 7896071254737473241142) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 134704133898320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676909) (lf 94567328743468))) (node (node (node (lf 1187977) (lf 7379508363183486566428) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 1026926274868248640) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 84672461881366) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1941693)) (node (node (lf 3422724115) (lf 810742496564248620) (lf 3422724115) (lf 3422724115)) (node (lf 169328347742228) (lf 136347495596108) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489179290) (lf 107763280150566) (lf 122060489179290) (lf 122060489179290)) (lf 3326241)) (node (node (lf 18143888187405) (lf 7379562419573154644020) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 1080990362862747750) (lf 106115691323553) (lf 106115691323553)) (lf 1099008066820260004) (lf 3375461)) (node (node (lf 99517413499043) (lf 1116992771199696950) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259987013) (lf 104462731952136) (lf 57729259987013) (lf 57729259987013)) (lf 16040911023) (lf 981884783653765174))))) (node (node (node (node (node (lf 155653) (lf 9328754746) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 1035927976699134006) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874309) (lf 9127657480) (lf 57729796874309) (lf 57729796874309)) (lf 62129856716849)) (node (node (lf 106507) (lf 819740897981153308) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 963875879145603136) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353737) (lf 720658410730946582) (lf 132506252353737) (lf 132506252353737)) (lf 1720444884563509310)) (node (node (lf 10403094675) (lf 819749695819005996) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319574692) (lf 1008926169741606988) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 745501) (lf 11140923430) (lf 745501) (lf 745501)) (lf 3260711)) (node (node (lf 88521223397517) (lf 900818886621462580) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231151792) (lf 16442785800) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 61029942616135) (lf 3359079))) (node (node (node (lf 1597575) (lf 1116998270033264704) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 963875879145439290) (lf 11879637157) (lf 11879637157)) (node (lf 12175202411205714526218) (lf 7010438364923710062604) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 974899)) (node (node (lf 6346382602072256233604) (lf 864776895462899740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 109956800544840) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 7674566195271317061658) (lf 14698602707) (lf 14698602707)) (lf 3293443)) (node (node (lf 99516339626131) (lf 8043645201829859950636) (lf 99516339626131) (lf 99516339626131)) (node (lf 855784546461073558) (lf 1117019159478976588) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 105785658228184424664121374) (lf 111063425695806) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473717)) (node (node (lf 2080595991) (lf 981883680853753908) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1103489671851704356) (lf 14161600707) (lf 14161600707)) (lf 1071983720075411622) (lf 3252619))) (node (node (node (lf 2483200005) (lf 136348770959436) (lf 2483200005) (lf 2483200005)) (node (lf 11611234467) (lf 131948912148538) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 7010501415318493364236) (lf 6376005711) (lf 6376005711)) (lf 8523817079)) (node (node (lf 1695879) (lf 1035913683047907356) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 109959619182664) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 7305766425083811184672) (lf 14967038151) (lf 14967038151)) (lf 3260685)) (node (node (lf 1237141) (lf 94566456328236) (lf 1237141) (lf 1237141)) (node (lf 12684992669) (lf 1117015860944044116) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 15972810856) (lf 141302345490641) (lf 141302345490641)) (lf 3547567)) (node (node (lf 106113677893777) (lf 900819985864540214) (lf 106113677893777) (lf 106113677893777)) (node (lf 109964384813188) (lf 16443490398) (lf 109964384813188) (lf 109964384813188)) (lf 16040681643) (lf 85771235573788))) (node (node (node (lf 581639) (lf 1117019160754192486) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 1080989262411497530) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 7453376395475658784780) (lf 16040714439) (lf 16040714439)) (lf 2039929)) (node (node (lf 11879456909) (lf 8855446047466539712540) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 8855473093253559795784) (lf 3959840787) (lf 3959840787)) (node (lf 136354475983048) (lf 111061680865316) (lf 136354475983048) (lf 136354475983048)) (lf 3326231)) (node (node (lf 120407060603027) (lf 7379517383576880857140) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886466734) (lf 8486529214475047567450) (lf 12886466734) (lf 12886466734)) (lf 1859779) (lf 3260753)) (node (node (lf 12013887651) (lf 900819986669961270) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 82472499068936) (lf 118211393151171) (lf 118211393151171)) (lf 69826572574799) (lf 98961147199495)))) (node (node (node (node (lf 155659) (lf 125353654517818) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 8412697182392592056374) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 7453340364479616499720) (lf 114912455614661) (lf 114912455614661)) (lf 1657386792259289136)) (node (node (lf 1155211) (lf 8264961085922410414108) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1035933474257272896) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670280) (lf 7010555464011580047382) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17249018049)) (node (node (lf 12013723795) (lf 864785690750566444) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319459988) (lf 1117012562409111628) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 696397) (lf 792726999885283370) (lf 696397) (lf 696397)) (lf 3195179)) (node (node (lf 88521223348365) (lf 8486403092794760036404) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620096835744) (lf 134699302060040) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 61029808365607) (lf 3309935))) (node (node (node (lf 1335443) (lf 1117002668079775816) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 109956263641146) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698504387) (lf 8781325796003048243212) (lf 14698504387) (lf 14698504387)) (lf 2007267)) (node (node (lf 774704907278172292) (lf 864776898818342940) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446957) (lf 1026930672914759752) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 108861986488346) (lf 14698569875) (lf 14698569875)) (lf 3482023)) (node (node (lf 99516339626117) (lf 900814488574951468) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220062870) (lf 1035945568885194836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1008928926708973774) (lf 114362363281476) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3424567)) (node (node (lf 6375596055) (lf 1080962874132299828) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1103490771497566246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500755045) (lf 3449251))) (node (node (node (lf 10000343173) (lf 123154631229524) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 123151745450042) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 765688909446594572) (lf 7449731147) (lf 7449731147)) (lf 8523800679)) (node (node (lf 1140957193) (lf 963856087936303132) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 8855401035659521736776) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 7453376406470775062560) (lf 122609976533143) (lf 122609976533143)) (lf 3211535)) (node (node (lf 10805747849) (lf 1116987273641623596) (lf 10805747849) (lf 10805747849)) (node (lf 35738356244511) (lf 1117018059967332436) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564843680) (lf 7674737351848366751806) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211591)) (node (node (lf 123708011454609) (lf 981884780365168694) (lf 123708011454609) (lf 123708011454609)) (node (lf 125357748953220) (lf 1103496271069052996) (lf 125357748953220) (lf 125357748953220)) (lf 129757540335786) (lf 85767544340491))) (node (node (node (lf 1630343) (lf 136348771008632) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 900825484228100160) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 84672327663636) (lf 62127843434569) (lf 62127843434569)) (lf 25233924200)) (node (node (lf 14026940553) (lf 1026906485403975708) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 1117002667207360584) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 855774096133701668) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 119857170497674) (lf 8412535051706494795828) (lf 119857170497674) (lf 119857170497674)) (node (lf 35738356162593) (lf 9150621011627589025888) (lf 35738356162593) (lf 35738356162593)) (lf 57731139018789) (lf 3490135)) (node (node (lf 55528894275619) (lf 9150485880549023481910) (lf 55528894275619) (lf 55528894275619)) (node (lf 7896134315035445444742) (lf 7453178234893030866952) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13503521126143398363182) (lf 98961684070411)))) (node (node (node (node (lf 548899) (lf 9329164346) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 8486529194683838267446) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614601) (lf 7453376393276635529224) (lf 114912455614601) (lf 114912455614601)) (lf 141303419117745)) (node (node (lf 1155085) (lf 864776894657544220) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 8855401031261475225664) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906933904) (lf 10067181590) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1157561459784024256)) (node (node (lf 7748434236364146507923) (lf 963864884029112364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 1080987063388209228) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 855777394668585002) (lf 53332690034775) (lf 53332690034775)) (lf 3391789)) (node (node (lf 846764701413228692) (lf 98961684267060) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5570601027) (lf 1103496267310956556) (lf 5570601027) (lf 5570601027)) (lf 108203214755541699262988326) (lf 3441009))) (node (node (node (lf 1089541) (lf 9328820300) (lf 1089541) (lf 1089541)) (node (lf 11812520072) (lf 1080973869248479290) (lf 11812520072) (lf 11812520072)) (node (lf 42336231399437) (lf 6272613637970259607564) (lf 42336231399437) (lf 42336231399437)) (lf 2023603)) (node (node (lf 385031) (lf 8412616103305648078876) (lf 385031) (lf 385031)) (node (lf 11216124835161333678124) (lf 109959619117128) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531270608053633044) (lf 91270202834976) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211529)) (node (node (lf 10256632915856606773254) (lf 94563637755948) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814629402) (lf 1026940568519524436) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610177982670) (lf 13288407110) (lf 122610177982670) (lf 122610177982670)) (lf 3440955)) (node (node (lf 10625756950164884652048) (lf 8412697181293080428596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412161093) (lf 1103490771766001706) (lf 46734412161093) (lf 46734412161093)) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1026940568519524359) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458404) (lf 136347495596090) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 111060070252556) (lf 14027448523) (lf 14027448523)) (lf 7986798647)) (node (node (lf 2214731785) (lf 1035913683047972892) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 8486484168583169130568) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843415) (lf 8781559994178788212768) (lf 1843415) (lf 1843415)) (lf 3326223)) (node (node (lf 87970997764232) (lf 8486484153190006341676) (lf 87970997764232) (lf 87970997764232)) (node (lf 69823350956063) (lf 126452293746772) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913024067) (lf 8781560010671462629438) (lf 6913024067) (lf 6913024067)) (lf 3342663)) (node (node (lf 2885984291) (lf 7379562420672666271798) (lf 2885984291) (lf 2885984291)) (node (lf 56630151012419) (lf 134703462809670) (lf 56630151012419) (lf 56630151012419)) (lf 1941677) (lf 94567328596012))) (node (node (node (lf 9740205138888510980100) (lf 774704903452196892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 963875879145537600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 111060607123476) (lf 53331750363153) (lf 53331750363153)) (lf 2105533)) (node (node (lf 7674638256168252833928) (lf 810742494819418156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 29140480991253) (lf 125351037141068) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 96768163708966) (lf 120410684874907) (lf 120410684874907)) (lf 3211553)) (node (node (lf 2214830107) (lf 98961684119604) (lf 2214830107) (lf 2214830107)) (node (lf 175926222913568) (lf 1035953267077333092) (lf 175926222913568) (lf 175926222913568)) (lf 1603338648727093284) (lf 3318163)) (node (node (lf 11611185315) (lf 1008906378532192310) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 91268592222216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192058063) (lf 100064886734902)))) (node (node (node (node (lf 1204357) (lf 1026926277485690944) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 1116992771602710582) (lf 12282355879) (lf 12282355879)) (node (lf 13490495625) (lf 81373255860236) (lf 13490495625) (lf 13490495625)) (lf 9445818464107209818288)) (node (node (lf 81000834017446539126980612) (lf 981870486714007580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 8855419045659984740416) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 7674755344256643710998) (lf 5704933443) (lf 5704933443)) (lf 3219847)) (node (node (lf 10182836931262867980292) (lf 94566456180780) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841255) (lf 1080989262411497548) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909938767) (lf 7453340386469849055280) (lf 52232909938767) (lf 52232909938767)) (lf 3309873)) (node (node (lf 2214846491) (lf 1035926877187440692) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 16442900502) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 3391859))) (node (node (node (lf 4630585349) (lf 123154631229516) (lf 4630585349) (lf 4630585349)) (node (lf 32438613270563) (lf 119852807847994) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436448781) (lf 7453205258689818394636) (lf 5436448781) (lf 5436448781)) (lf 1108019663920054450)) (node (node (lf 1433745) (lf 85767544733724) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 1026930672914825288) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 111061412429856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326217)) (node (node (lf 14429905047) (lf 1026915279751970860) (lf 14429905047) (lf 14429905047)) (node (lf 12953559213) (lf 119855223881812) (lf 12953559213) (lf 12953559213)) (node (lf 6510223393) (lf 130855440597066) (lf 6510223393) (lf 6510223393)) (lf 3375425)) (node (node (lf 10625756967207516209168) (lf 8855464075059188760628) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97926090784102505085681668) (lf 16443277380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66528037642313) (lf 3408255))) (node (node (node (lf 13221798021) (lf 119856096591962) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 1008926169741606970) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 7453340366678639755276) (lf 13893198023) (lf 13893198023)) (lf 16577781975)) (node (node (lf 5436088337) (lf 8855401011470265925660) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 8486529204579442917448) (lf 3959857203) (lf 3959857203)) (node (lf 16711950537) (lf 765702103586127908) (lf 16711950537) (lf 16711950537)) (lf 3211543)) (node (node (lf 32437673615379) (lf 1026915281496997932) (lf 32437673615379) (lf 32437673615379)) (node (lf 96114251522628260181950494) (lf 1035945570495938646) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 8191291226307494019142) (lf 15369789603) (lf 15369789603)) (lf 3342667)) (node (node (lf 11476967587) (lf 8043645207327418089526) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 134706147213416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1957999) (lf 981879282806915079))) (node (node (node (lf 13490069641) (lf 810733699934355484) (lf 13490069641) (lf 13490069641)) (node (lf 3288719399) (lf 1035933474257207360) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 7010456384819777716246) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140753864851644)) (node (node (lf 5570207763) (lf 8043591158634331406380) (lf 5570207763) (lf 5570207763)) (node (lf 103915996995749) (lf 8456405068) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410617757850) (lf 108862791794726) (lf 120410617757850) (lf 120410617757850)) (lf 3227941)) (node (node (lf 2214830101) (lf 864790089602433076) (lf 2214830101) (lf 2214830101)) (node (lf 141300197744801) (lf 1117019159881777254) (lf 141300197744801) (lf 141300197744801)) (lf 1099004218327990436) (lf 3391845)) (node (node (lf 12148121765) (lf 100064014467126) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 107761266884616) (lf 40136939708425) (lf 40136939708425)) (lf 1080995317645164718) (lf 1035927979182309430))))) (node (node (node (node (node (lf 286725) (lf 5637619723) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1116992771199762486) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 130851011411976) (lf 44535120437257) (lf 44535120437257)) (lf 62129454063665)) (node (node (lf 221195) (lf 7084369465202851627036) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 981890277923520576) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 7453223278585886048278) (lf 123709085524113) (lf 123709085524113)) (lf 1720444884026638398)) (node (node (lf 12013707411) (lf 8043600165833586163756) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574676) (lf 1026940568519524428) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794709) (lf 130853024677926) (lf 794709) (lf 794709)) (lf 3309863)) (node (node (lf 86322065875085) (lf 900818887158333492) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151776) (lf 1103489669972656136) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 61029942616103) (lf 3424615))) (node (node (node (lf 1204363) (lf 109960223096904) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 1035933474257109050) (lf 11208532105) (lf 11208532105)) (node (lf 12175256455500754599946) (lf 7305586270103599759372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 811059)) (node (node (lf 702640716170477700) (lf 864776895999770652) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688749) (lf 963880277192048712) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 91269800181786) (lf 14430134467) (lf 14430134467)) (lf 3318163)) (node (node (lf 10537312389) (lf 8486367059599694495788) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220161190) (lf 1117024657037197388) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025195735) (lf 12751536190) (lf 123710025195735) (lf 123710025195735)) (lf 3522869)) (node (node (lf 4228112411) (lf 1008905279020630068) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1103490771363348516) (lf 15235342531) (lf 15235342531)) (lf 1108012517094375590) (lf 3375481))) (node (node (node (lf 4630683653) (lf 117657073008724) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 136347495530554) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 738667311682322444) (lf 7449747535) (lf 7449747535)) (lf 8121147495)) (node (node (lf 1695919) (lf 1080949679992700956) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 8043744296414825070664) (lf 11879686289) (lf 11879686289)) (node (lf 16577716439) (lf 7453340377673756033056) (lf 16577716439) (lf 16577716439)) (lf 3293453)) (node (node (lf 10805764233) (lf 981879282807242796) (lf 10805764233) (lf 10805764233)) (node (lf 1564735) (lf 123153758814292) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 7305793463174249873470) (lf 123710025113761) (lf 123710025113761)) (lf 3457347)) (node (node (lf 123705863938193) (lf 100060658876470) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026930679425286276) (lf 2007144) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 130857723248842) (lf 85767007469579))) (node (node (node (lf 1122439) (lf 126453166358630) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 1080990361923141690) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 7674755338759085572108) (lf 16040845519) (lf 16040845519)) (lf 206716307161192)) (node (node (lf 14026940557) (lf 8486529180390187106332) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 9150620998433449492552) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 114360215797796) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 85772310036618) (lf 819754093328646196) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550638) (lf 8855464095949909688410) (lf 105565935550638) (lf 105565935550638)) (lf 1859747) (lf 3342673)) (node (node (lf 15235113123) (lf 8412616117599299239990) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 7453160220494521352200) (lf 127007486173379) (lf 127007486173379)) (lf 69826572574767) (lf 98961147199499)))) (node (node (node (node (lf 548875) (lf 126453166161978) (lf 548875) (lf 548875)) (node (lf 56628540137507) (lf 8855419040162426601526) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512069) (lf 855758702970912776) (lf 13490512069) (lf 13490512069)) (lf 132507192107185)) (node (node (lf 1269899) (lf 8412535038512355262492) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1080969471202066496) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 7453277321781414592534) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17248952545)) (node (node (lf 14161207443) (lf 900814488306401324) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 119855223881804) (lf 1499191) (lf 1499191)) (node (lf 696349) (lf 108863060230186) (lf 696349) (lf 696349)) (lf 3244331)) (node (node (lf 103914654638221) (lf 8855337974269622157364) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 16442818572) (lf 1597507) (lf 1597507)) (lf 61029808136231) (lf 3342703))) (node (node (node (lf 1597587) (lf 5637767175) (lf 1597587) (lf 1597587)) (node (lf 11812520100) (lf 109956800512058) (lf 11812520100) (lf 11812520100)) (node (lf 981897982089117834) (lf 5903651734897633214476) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007251)) (node (node (lf 139275) (lf 900805692481929244) (lf 139275) (lf 139275)) (node (lf 62125695672337) (lf 1035937872303718472) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933445) (lf 111061009776666) (lf 5704933445) (lf 5704933445)) (lf 3547567)) (node (node (lf 810733704834072708) (lf 900814489111822380) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576050203) (lf 1080981565829988436) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373654) (lf 13154189380) (lf 123160269373654) (lf 123160269373654)) (lf 3522871)) (node (node (lf 6375858207) (lf 1116991671688134708) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1103512761730449446) (lf 1613893) (lf 1613893)) (lf 57731273498697) (lf 3473785))) (node (node (node (lf 11074084997) (lf 125351037140999) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 125351037141050) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 7010555458514021908492) (lf 6375989319) (lf 6375989319)) (lf 8523800663)) (node (node (lf 2214731789) (lf 981870486714220572) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 963880279876485192) (lf 12953460881) (lf 12953460881)) (node (lf 9076798001593970114710) (lf 7674755349754201849888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 1319061) (lf 94566456393772) (lf 1319061) (lf 1319061)) (node (lf 69823350956091) (lf 125352782102612) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 891817186803892286) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 1008911880453062800) (lf 1080963973643714614) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630279) (lf 134703328591940) (lf 1630279) (lf 1630279)) (lf 130857051963562) (lf 85771235786780))) (node (node (node (lf 1122313) (lf 6715389547731715719196) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 8412616123096857378880) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 7010483405318030360596) (lf 62127843418185) (lf 62127843418185)) (lf 140754200477940)) (node (node (lf 11879587985) (lf 8855473069064303984668) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 117653516222540) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 7453367401470543560740) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 1286173) (lf 819754096684089396) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 1080987064327864416) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1603338648727339076) (lf 3162463)) (node (node (lf 55528894341157) (lf 900819989488533558) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 87970057289736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194343) (lf 98965375320116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900825483422728203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1026920779055136822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 7674755336560062316552) (lf 13490512009) (lf 13490512009)) (lf 1153054011731837136)) (node (node (lf 42334217805837) (lf 900805692213379100) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 963875881829974080) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898621072) (lf 130851950936086) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3162371)) (node (node (lf 1220629) (lf 981879282807029804) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 1117015860944044108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034767) (lf 111062486171696) (lf 53332690034767) (lf 53332690034767)) (lf 3440941)) (node (node (lf 846764701413228684) (lf 981883680853688372) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5033746499) (lf 134699570495500) (lf 5033746499) (lf 5033746499)) (lf 131407143526599) (lf 3457393))) (node (node (node (lf 872488965) (lf 117657073008716) (lf 872488965) (lf 872488965)) (node (lf 11812503688) (lf 1117002666804314170) (lf 11812503688) (lf 11812503688)) (node (lf 5167996941) (lf 87970325725196) (lf 5167996941) (lf 5167996941)) (lf 1859795)) (node (node (lf 385055) (lf 8486403079600620503068) (lf 385055) (lf 385055)) (node (lf 11216124826914795126800) (lf 963880277192114248) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 7674593220167616217120) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 10256777031044682629126) (lf 963864884029259820) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814563866) (lf 1035947767908483156) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 130855172161606) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 10625756967207516225564) (lf 8486484157588052852788) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55530505183301) (lf 16443113520) (lf 55530505183301) (lf 55530505183301)) (lf 66528037642341) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1035947770391609434) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 8456405050) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 114358605185036) (lf 14027448519) (lf 14027448519)) (lf 7986667575)) (node (node (lf 3288473609) (lf 1080949679992766492) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 981894678385999944) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711868617) (lf 8781587015776552484896) (lf 16711868617) (lf 16711868617)) (lf 3195157)) (node (node (lf 1269787) (lf 8855446056262632734764) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 1117024657037197396) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 936853183077679166) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 2886000675) (lf 864791189114060854) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 1103512763877933126) (lf 56630687948871) (lf 56630687948871)) (lf 16175177957) (lf 900814488306286599))) (node (node (node (lf 1188989884648439812) (lf 8043555121041219354652) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488437388) (lf 981890277923455040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 7453340371076686266388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007277)) (node (node (lf 1543675923) (lf 7379508371979579588652) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 126450682986572) (lf 169328347856932) (lf 169328347856932)) (node (lf 122060489244874) (lf 7453277330577507614758) (lf 122060489244874) (lf 122060489244874)) (lf 3244321)) (node (node (lf 15944730714125) (lf 981883680853540916) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 9150666049822886068324) (lf 106115691421873) (lf 106115691421873)) (lf 125909316706469) (lf 3342687)) (node (node (lf 12148056227) (lf 1026920777310109750) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 7010510420318724866056) (lf 1646665) (lf 1646665)) (lf 132507192058031) (lf 100060658843659)))) (node (node (node (node (lf 1335429) (lf 1035933474257108999) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 900825483422728250) (lf 15503581351) (lf 15503581351)) (node (lf 14027399305) (lf 7010429357724455305228) (lf 14027399305) (lf 14027399305)) (lf 1153054011731607728)) (node (node (lf 81000834017453136398098442) (lf 1008892084880883740) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 8486529200181396406336) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 87971265249306) (lf 5839151171) (lf 5839151171)) (lf 3227907)) (node (node (lf 10182981046450943836164) (lf 7379562415175108132908) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841239) (lf 1117018059967332428) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 855780693203468336) (lf 69825364451415) (lf 69825364451415)) (lf 3375413)) (node (node (lf 2214846487) (lf 1080962874132234292) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1103490770423824406) (lf 14161584323) (lf 14161584323)) (lf 135805189808295) (lf 3473779))) (node (node (node (lf 1409392645) (lf 126453166161996) (lf 1409392645) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 123151745384506) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 7674566187574735667212) (lf 1695823) (lf 1695823)) (lf 2040053)) (node (node (lf 1695889) (lf 981870486714155036) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 1035937872303784008) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419007622332438) (lf 114359947362336) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178765)) (node (node (lf 963870385950048390) (lf 1035922479140929580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 1026943867054456916) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 13959495760) (lf 15101321425) (lf 15101321425)) (lf 3408193)) (node (node (lf 10805813393) (lf 1026919679543509044) (lf 10805813393) (lf 10805813393)) (node (lf 125907571876035) (lf 16443293766) (lf 125907571876035) (lf 125907571876035)) (lf 16040960227) (lf 3441023))) (node (node (node (lf 73735) (lf 1117015862219309152) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 1026940568519524410) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 7674701295563557027852) (lf 14966972619) (lf 14966972619)) (lf 16577781943)) (node (node (lf 5436219409) (lf 8412697168098940895260) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 8855464086054305038408) (lf 3557187619) (lf 3557187619)) (node (lf 1843401) (lf 7010555471708161441828) (lf 1843401) (lf 1843401)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 9150620983040286703660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 1080981566769725526) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892579) (lf 8781587036667273412678) (lf 1892579) (lf 1892579)) (lf 3178833)) (node (node (lf 12013838499) (lf 8855301946572114755638) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 7010393326728413020168) (lf 127007083520195) (lf 127007083520195)) (lf 69826572574823) (lf 1080958476085460999))) (node (node (node (lf 13490069641) (lf 810733700471226396) (lf 13490069641) (lf 13490069641)) (node (lf 4228259887) (lf 1080969471202000960) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 7010483406417541988374) (lf 123709085573321) (lf 123709085573321)) (lf 69826438225983)) (node (node (lf 1812127763) (lf 819749694074175532) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995733) (lf 1035945568885194828) (lf 103915996995733) (lf 103915996995733)) (node (lf 794715) (lf 111061815083046) (lf 794715) (lf 794715)) (lf 3162407)) (node (node (lf 2214830093) (lf 864790090139303988) (lf 2214830093) (lf 2214830093)) (node (lf 106115557105825) (lf 1103458883646619656) (lf 106115557105825) (lf 106115557105825)) (lf 9003074083391570215076) (lf 3424613)) (node (node (lf 11611185285) (lf 981884780365381686) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874311) (lf 108860778528776) (lf 57729796874311) (lf 57729796874311)) (lf 1974385) (lf 1116992772475125814))))))
set_option maxRecDepth 524288 in
private def p25043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ed438886e91cd1323e6928dc5195633dc6858c8f1d33021c197828903ae090438786df8f4a1b7c7234dc599fe344465781d7011209fc19782410e1e1e94381806304fe3a4c6e24e9780963792723c1a700c60c447234e53809603846f240a7811a038c0534dfd89fe06d228ec08d1bf901c602f807086bb147c28e8e5306b90fd603683f49d2b1bb41204e3f8a6214cc508c4a509f91bb671f86ec93bb03c4248438b9d2613ec50889dc87070e2c33a83829d2733fc748c31119211d7639d875c8dcf1ecc3734e8f805e0f2a746c13b0229387e70f82408427018c10946d18da202e2745c24b1d13012c0708dec9bbb018c6ee4e8781e6115c0644e8581e63a0e22c80c8912b22141a988949d030afc0644e7f8582032273ec60508f139ee1b681b29cf312143104e778e961aca6f8cdf1017139d61418dc48eb31ed43ac4e7381220a3c0644e7181de03226f9c0b91be604da737c32106d139b620384768273069c04381389cd70db4451413981fe0c4409c4e69848200440af4e67861e0da2732c0370139398e70b870e9cc31d7c23c46d58daa02e2365c0b90d961ecc35980749cbf017c09b4e4b8a76392a72ece170ec5396e36580b89b8f371c1094e539ca602e23cec7b70f3a18a272cc39b0789395602f8e549caf035403cc05f00f1395601d80709bf7017c6e04dd580be00f420480728e0f14ec23e46e380be1b8c3ba8707042200440038dd48dc7017c35d86e31bf537c66f88214942328441a789cc9ca71b4439cc78b0e71394614983689bbb03fc0d28089065e0c440af8e471bea1baa34dc0170172377434d4e4f8eea1c4a3aac73b0ea9393636680b89b0702e46c184769c9702e423e8d839b061b2a724ce170d85391e07f81349c8b0a4c1b24e43869e0dc2720c7bd0e671edc3994e3f8f161c4271ec7670e761b2271dc7130eea1b1a704c08d01ca098c7044e398f561d02353c6a70ecd38de32286688f571eb43d546d38da602e23b4c7b70ed1365616e82f88e171c2c6ca82b29c6b0884193473d86e21cc639e87309c6736cc17b46858c9e146c3424e3185ba0bda716c6451c5938be17b8e2d8e4e1d143d8866a9c5716b46bb4e2985c20d6419a4dbf81c636fa3dcc7bb0f7236da713c2dd066a1cc43dd87a70cd1389622d80c89c47119c2984e1581c221e2382c2dd1c29085e03186d10e0a02e42f482169c4308fc70fc0b91bba1c3270ec7b30e150ae61b582b89c371e943814e198dee385e3d286b69c1b018c706413980c202e46f981389c2b0bdc6d183349c271eec3984e1185320d92707cdb30cd137e63868df9056d383601c80708d831ed436047198e320ada054c08d0151382e6b5877a9c1301540524e078112018c0eb8dff047e1c04702c7b50e1937c66f887029c0707241c64def811a0154054c0e70151220e0318dfe90f3023402580a48dff21e444181ef11cd1aa63aa86a781721aa436a46998dfe1c1c34c86a70d661d4c6f746cf8d9e02e26f7cdef00e91d3e3d2874e9c031c1c3ba87529bff075c1094dfd849602a26fdc071000a04d26fcc7b50e3537de0498455019137d63d286de9be71b7c6f8c7a50d9d1c76353871c9bdf00241ed4ded811a02a26dfc08d031a36fa36dc7b30db51a76030869c9b8301c405c8dc10d6537ae3c586ec9bd310341e34de7861e0d8a6f2c08d014d378e0d281349bc31ecc37f4ddf8f6a1ba23a5c7b30e9537763da86cc9bb70a4c1bd83649bb31bcc0da4dd7836602e46e086f282d3023c0b446a186d20a4c1c6469d81fe02e436586cd0d9e1a6434e86a10de61ba436f81b502c2145409b46e18dc21e2c3824dd5826a01c436d87b30d65374e37a8dd18f6a1b5a4a8c4b912a1373e046804b0151373635387069b9707242a64dc981ba06ca6e3c70701721a9c369416d811e05b26e2c1d7042105b6085816c9b870acc38cc0b90e3237063d986ca9b7f014c0524797817a0da2356c6ad0f2d35b66b686669b7b023c0b64d718c8a35c2397c2a106c91abe357872e9b47368c3984dbb9b521ac635887b89b7304f41954db78c8a1a126cfcd9f0e6136d616e866b05f236ce3d487218f6e1c826d7c6431b5d1aae3d586ab1b631d041b8476b8ed61ac635887a70cd536be17383069b5b18fc344866e9b571914335473d8d621cf26d4c6510d09369e39e87298f761ca2391c72306e61aac3a04da58f72368e3dd871e9b430b6c17c4d9f8f761e9a6cec7bb0ed50b563d6872285870b5416180c88e930a6412443bd877a005c3a487b30d2d125e34086090f721eec3c8448d891a02fc24b4d9b8ca20d4c18a425d83ba09741244d7f874635fa6ccc64306760c126cbcd9716472c8c2d585b716492c8e59385ad1645365e58f8b1d0b622c6a6cac7b30e31133623184cd0a59364e19e867c9b2301b41f7865d07d9363e3a88d8d8f161b82062c0c3018a00ca0f0c1df03c218f26c5c06d08ba0fb26c4c4670191361e220847a8edf1ecc3b74d8588ee1d2c6c1c7b30ebd360614a85fc9aff024c22e842e8a8b151433e4d7d8c8608142c04d7b81260e7422a842e9af30cfc33e41e383c609226bbc6690ae235d63d4877d8f6e1df26b9c63b0c66088419544878b3a359223fc47f090e03226b8c6691adf1a0c6b6c7a71ad71eec3dc4d698c9619aa6b3c2e106920cca6b2c1e3052e088a6b1c2ad04a9) (q (ReplayFast.packedGroup 6 0xae40a28c90857311b40738d39057234ea236c6b700a6067428e813108d93a5623183ec8d6f1adc63a46d782a2038436b4d8b84a2362a6b2c037019a3592743c09b0a1206d273ac2dd066539b621d809a9cd3036c0b9824f1ac9399602d8e589cc7115c1f64e6185ee1c8439f83709c0f04dc6c686a29ab7115c2474c9d89fa14d228ec51d01b6039c0eb806304f6022411f8df90e1e38142ff8e171c9a01e421f83f709211aee3cd86b28573032c05e827b0816181c03c86b305721aea236c51d033a036c0eb806304f6022411f878708da1c3c7028583193a385c6fa8e4d01fe01e43c6843f07a60fdc25b83f31ab511b613d8089047e37e43878e051c2e393423680789bb31d5c6ec4de78eae398238ec2a10bf91b5e02580a701b606c467f81d700ea1b5c28e81d704f608fc3878e1b1bce084215cc71d05721e6a6e2c5cd0ab2159c1054c138f361acc43cc071006e31523cdc1d71bc209c6108830f06c1029e053827101ae33fc0eb827b18aa093c01b8dc4814f029c65e471b82be1bb412040a784e2029c67f436783c2082a15ace1700e504761cd83ee814f0d9c02a82b503ae018c13d80890e1a029c63a816f02390d9e67282b581ae09ec1268dc6823b03e443c80390d661ad46f08e1d0d2e374410888830482155408e811f0caa0cc4718849d0d4a1c7a138c271056a0d9a1ebc39107b50d9e0688c54856b09c4600804b019614740338075011a032c67f81d704f61e1c11f870f1c0a386c38d8211061e381c15a836b1a76161c1b38d3c856f1754137427199fe0adc65e81d700c609ec044879b17c2093c3c3823f0b061c3c7278df50d8e09c40a08be7034a03fc09b86d3096e0f5c21f8c1507ea0e3c1cd80170086304a138cbe10e0609c45f1479b829a315412781d704f61e6a706c46501911e6e11f8e4f0d8e31d462a879b04e300fc04c426d84e219ec13642b7856e32f26fcc27b1bf208fa36bc08906d61b5c1258e15067e065215bcc011c1a0ada72fc0e31bd9396e016810d060e082a71dcc8f0dc231c2713c2a10191383602580e30a390ade03a8cff03ae09ec11f8e050e360adc03380e3011a381e69d86070c0634e43858d3c8f3705e463a476d8eda1e6a700ce1700f137fe70b80709bfb0e6c1e44df180a602b26f1c0710d661ae437386f91bfa05826e3c1d50076371611f8e6300e1362e02081d51acb026471d823e99570e841cf863c994701541358dec86cf0a841b347bb8e521c7a37ec6fd0e1d0cb60bb832c8f6f03c4247470d80a61c32196c0f90f3d0c96192863506591ece10a87ad9c020f6a1aec1af06b91a760d4869c8daf09ec36b47a580c6371a3d1c0631be11e863258e26842f0a2c10b469980ca1a623cfc28519551e6606c8e6c8e0f11143834139851204e23c7c06d1d0d1e360cf8e5e8f17021473247878506381a03bc05f00ed01ce02f807282bf021c0af421180c6084204ec085013908fe044823e82c3021c0b043db80ca0f6a04cc08501311096045842487b301941ec43dd80ca0f720b1c08702c508560318214826f018409b413580c204d2211c08b0845026e042809a813f021404f424181120902213c08b084d1dfe3d687868e5b1eb439647798f5a1dfa38ac7b70e291a7e3d2869e8dfb1e9437e46d98f4a1b623abc7b31cb51a5e3d986968e8b1ecc3ab47438e8a1d0a39bc7450e6d1c9e3a287268edb1de43b643998f320e623c4c7990f111e063cc87808d4b1eec35247858f761e1239dc73b0f1d1dde39d87768ecf1cec3b347758eea1e323b9c78b0ee51be63c586f88c531e8c314479b8f4218a23a3c79f0c511a963cd862887331d1c1cc40178d4a005a351c6a3002d1a7e34f80168d2f1a5c00b4c8f80c639d2638c0ff00c2378a366c19d0d991d26048874884bb024412e442f812610ba056c08d015915ee320857a8613190c184430b8c860c2a243c06b090d088e03582228493024412441e38122078a1f7c06d07dd04fe034813e814b023405240ab811a02aa2bcc6410af1160632085808afb19042be457f8c8215fa183c643060d0c36321830c860b190c182466f8c7e19ba0b3c08f02cd05ae047816a87e301b41f843f380da0fca1f6c06d07d930ce1d18d8a8f6b01ac6b2470d831a029a385c2a11c4901d603a8d248daf1c2c11f46b781b6067407c81710072383435a86b70f6a1e9436b86f7023e141c0da470397c605dc5f0407580ea345a366c08701f205c40af407580ea3442159c565006501d61598c8f186633fc657806900ea051463a40b980a6379203ac27f0112075c19782410e1a1ed4366870f0f4a1c0c35b869f034e018c07c8cab02e22fc406b8039017237fc00b8075087e160c1c783d107ee0fbc6664c33811209fc1598c8f19fe075c0a08c330f4a1c3c120832f195d30ce35b8c0118ea21e606b8e0c8e270cf413742b39a2e323c67f8d1104fe02240eb814710f21c4c6198ca3049e08fc38687b50e360aca389c1d704fe315465e80d1049e05cc3894c2198e205cc0b88c2098e330f40bb8c708e27022419782410e261dd43638cab000a0262159c27f056521e665781d7011209fc197824110f232ac07c8cf7828631d243cc0e102de21e41258cf69a1732f40b88c7499ef1c343da871b04fe32f4159c0db06da0aca655c089034e0cbc74a815e8dd3022437c86f50f16) (ReplayFast.packedGroup 6 0xf442c18d3108ae0fba138c271195d0af622c841f092909c608e8cff00ea0af4138435d84d237b215ec2bd1bb631540678cbc857b300406580b30526075c6e7824b047e1c3c70d8c8f061e0b141b0427184e233fc08e8c011a4a075c059832f04821c3c70d8c8f02863a42138ccff023a02cc6348d0b180205bc1c5814703ae09c462a8e15049608fc3878d250dbe3242138cc0d1d322f9a0acc6310cdd04e61738304823b344467f8075027204746578271033a0a4c0ac82bd187a00dc03886b31bc2399c64742bd857a05661388159033a0a4c1418e550d661e6c1bd8cbc84e309c41ae8398876311143ab439990f21ae437c86b50d82315465e803702e63a1a1aec271057b0a4c141837b182509c615e828304e21acc0eb8e1d047e092c65e835d094631d21aec0e50663014c6f642bd85260a0c1bd86bb04e339540accea319c90476657813919fe01d40ac80e501de04746924163806e101c21d807302bb392404d411d857a0a0c0eb832f023a09020acc13919fe0a0c0eb808900c601d4138813106ba069c15e816318ba00dc03886b30d6a378470e86c11ba2323c44182410caa0cc40ac815d0282026c34b8c770aaa047c24e83b10e8e0e642c48d5282c7069c15e828303ae022403181631b7e31dc07c803900e21acc35a8de11c3a1a5c6e88c8f110609042aa86550662056408f849d0c521abc18b435d80ea33fc09c82710506075c044806307aa0474120832f0662317401b80710d661ad435c8de10eae1b046e886f9191e220c21f865506ba31dc0a08cc702e6026c0da853708d6354424986111aaa161c6a9435d8dce0d7208ec2830112018c3878e051c2e386c726807100f2220c21f803d006e0fdc1e9858318c6047463243d580ea33fc09c83d51a49128e07c803902e2378a1eac28303ae0224031832f1d4a09040b7870f1c0a382470b8e1b1c9a39540388079110610fc01e83f707a6160c677811d19e10d7607c81770d2e058404d811f0aaa0f5425183b10d6d09c614181d706ba32641978ea5048205bc3878e171caa01c4643803704e10d76141835d0dc60c4469242719c1230a20b1c24b04c6371c675413999fe01d409c8caf02c603ac60041639802058c1388283099a145a30ac5590af113360b98cbc84e3051c14182711b160cb4266427182ee053463a41639bb631540338293011a032421f828302c606740d48cd10a3a1bf42318cd5199e33342c788830e121cec2f6860119a5058e0338293011a0a0c0eb806302c605bc65e82830112018c064843f04e20dac6eb42718506075c04480630d9e386c138432d86f60a4c1b0830f1c75058e0338089011a3854064824b087e388209cccff0506075c044806300ea04e407580e501de03cc5f68c0d17e22f8415e8c17065e05cc374871b04823a140da80051c0a1afc726846b013504e66578cff0506075c03a813902c60af41968615181a2fc4197879f1d0a1ba400286bf1d0d185614185179b1608ac67244cd8456321a196c0950506075c0b98c2117e2331c19782410e1e37d472381431901058e0eb838b02c630341968ddd0c290e2e04a828303ae058c6068703065e09043878df51c8e05045f341639a4a0a0c0eb832f04821c3c70d81471d26323a09cccff0506075c044806300ea04e41c582bd17c630345f08bf1065e377404686e904822f9c0da87111c0a01a429b8deb1c9a058c21f84e70a2e306426680c9182a0a542288c1a97c733fc69281d70f3e377407c8cf719210e2e09c8cff03ae0e2c606879f1bba03e430acbe702822f8a1c5c13919fe0e2c62e8ddd0c290e2e09c8cff07160634634cd2503ae1e7c07c8c74827333fc14181d70112018c09c8c6b057a387c6068be1065e31a270fcc5502de3a5a635c13902de33fc14181d70112018c1c58c0d17c20cbc0d38c69811a09043878e051bea3934723843f17ce319e03480c8871733fc14181d70716317419782410e1e37d47238615828e30a21c5c28303ae3854125823f0e1e37d40a38d251c8e32421aec1a7034a326209cc16f19fe01d409c8c010506075c1ae8c5d18420cbc120870f1bea391c0a18c2886bb05bc63342bd834e0674663413980ea0a5414181d70112018c15e81cf0c2a151c09c8c0d1836306419781a708a6387a09cc075052a073c2a382830112018c0a3832518ce31746358c6918520cbc749838b08a60d7409c461580ea0a5404486151d5e319c6068ead1835319e15d8e148c2b01d4633861504d2172a15ec2bd18aa38546004eaf811231746358ead865e069c2238e1e8c2b305c70a8c668c271854309867c9d57033401b80709d530a1c3674ea78a8e073a752ce850d6601c400280070f3d3a1619782850dce3874742801104813a8e072805504c637b2742c32f034e057a37ec2931d0907ce0ea823f0dfa07ca750c5fd1d3f157c2e64e9d87220f6268bc5f1019101d603a8d169d37040c09f4e698d5a1d1a385c0690e1536260da809b1acb1b0437a407580ea344236bc213002a0f6a363c4670e391ade1cc87468a3b0a846c4446d8ab2173220dc6d90d850ae62af85a6814f17442e64075995e33fc0eb827d00ea093c11f8e4f0d8e1c4437c80d10112018c053819d02e639a40da86d31aca027c0218537087e11ac6958c011a7203b420d848e80eb32bc62a80a719fe01d436b8c010d6e))) (q (ReplayFast.packedGroup 6 0x33c20d40199a52006403680671e3e2ffa04ec25301393cce2eb8ed69e631ebc3364f2f8a461ddc3724d29803201b469446a78d4e11ea796c1d304213cae0c28de48b23177c2c84f298bbe0d4c72441d783ae1e9275aceb50ae9220e14188829e4f37fc71b4f258bb219f2791c64b1e43383c6d04f1f980a0fec5fe40258f521c846d0401987ee009400c83c49e3b13cc773400d8ea21d3c6c686cf001a04da78dc5570af516a639082fa8b4b16a431885a49b8300dc6e04d299a5210241fe8d349a5334a42018d2e9e330ff469646138c2608d220dc17b08353c5e32286808d33074c34c4f15869e36da789c39708453c4609781549e1f1c8417b4f0d8aa215ba35dc1ef0ae9106e04d841b023d00567848bfe800f005400386ba9e17175c2bc4f098802101c6944f078d661d2c1ec4f058cb63b02730c2db1cc11b7e1c886de9e071e0c67544978c9a177c24b4f0186a636a477fc3711dfb1d0c3e14efb8aae169a004c6b90ea210041ec800900e51a6613e87a484271a641094ef98c6e18ec0f44ef78222041c0ca4ef583a63bce14582129de311dc15ac2b50ec53bbe06283ee9ddb11941f74eeb8abe173a774c5f90abe1682737c29d1cdd3b9e1ce842e9dcb0a0406886ce89e313c46de4ee380c206b4369461f89e635fa30dc61b0ce6187a770c18718ed2ce658585030a022be2585cb390a1a2c2a76fc7a90efa15ba76ec6470ccd3b6e330863c9b271a4c6c94ed9876e16ec2b743318cf6065c198819498eb15641ea8c750b8d3b5e2ab85789dab15ec2bc805d18c53b4e1df83c100653a3e00e8e8e9da30d4c1b94e9f8126024474f4ecf870a3b36151860a9d972fd467d83fd19f91de63bc879498bb1964760478398ba1e0a764c1fd06193b1e06180c10126024431886591d75217e42f850710a53b16049808f09f53b0e32c866e9d831a343374ebd83960e32426c50f1d8120f675e883d0f922134760c5111069213675e883d0a1e1f223e7cd6b0d051f263e7850d0f9120f6636884d0a1a20f275ec50b1d793afe0f78e309d7b3a8c28387ce9d4702340478ea29d7717342e785d10bf93ae62ee86829d6f17bc30c4eb58f021c92759c33d011a02441668ea69d630234047819898db0cfc046808f18d93a961ac8d709d3309441268c4e99bf1ea43908e30988b31141278cde98db07240cb483d907a141c41a485d8fa2143c42947fb86821fea3e2c027027e1f14636885d1d3214147524eaf8d5a1822753c5d904e53a9626d87d098db009c752813e90bb136c42d470388921c0a3fdc1fd04e91f163e287fb0292051474c8c6d1d4d1fee013813f1d4a1f1409887fb05c22174756c64b1d5d327e756831698db056c618c08d011e327c618817b18d93abe18b866b1d5b1abc3d84ea78a021f3a752c093011e284242ec35910b93a8e19f81c1032d202e046808f0386065a3e2c80b0f8a3a66046808f028a05240c9480b804e04fc26a880a983f05c40b98c1e9017142c4054e9783ca079c31e4e9381520d146f24e918a8614ca743c08b08961d5a742c289035e1b3a734c12b0619399e072825b1bd9392632686829c8f11941f94e3b88ae124212cc28f04b2387e0ee82489c3b0dec1b04e098b7616dc5724adf8b6216d42d68ade9bff1ee43d34df98a022b4a6bac5b70aea35d43344b0d8a1a2c326f9c60b1bc71ab43d746b797ce35a218dc6b707b10c4e18986250635377601b8ddb8866026a6ebc4ed084537462ce822282bf069407f815e9b9f397423c4dc79bfe1b0a04cce4901310a660488299019136fe0308df29b77158432f863c9b1709ec0ea824d047d3596228858507b53556085813e9aa713146a8c46307e531a622e8c689a230b9c1a1830684d309a4685c0e51bd933de16a874099e30d646dd4cef88ce3602675c5510ae11dee2c987850ef53396734860a99a704a41834cd183fa0c12667c68d0cf9333632d8dac990f129427c4c77820a059a63ac29b04b931ae2e8867c98d30e8c1f74c658d1219f21e6c5d70c410f0e1e180210799318e1ce83c498bb1c9c17b4c298d220b4430c4c218d1e19f260dc2db06a60c5a60cc2e70611305e330813d065130562ac85c6982707241c34c0d8d220b441c64bf18f5219aa5f6c55d0ab600ca5f3ce3906e5071e0e380c897c708141824be18ab215ea19cc2dd067121e616283848f3f1eac335479b85320da2226c08b089a1d5a3a3c08d01c6032238ec39b081e0fb238dc0e70e1b015c6f2470981e23a9a381c39708061aea374c03d01ae102403946e38abe171a36fc03d07fa1aee1ed86b79cee01ca295c52b094a13da2aac10b02cd145e05f855f0e39133604c8d650369128e0888166893b06ac188813488db129429384f688d7034c021843b01390f562e9846c87a7059c0b4811309ed0f4612681d51bf10e6602b8dec871f0ae42fe42b38ace0aca196c5970b3618f2138c059046504761d383a50c7902be1a1830480eb3444657811d04e2033462a811d04e2035403a870d197901d608e827119fe01d405780d5197a036463a8d39052602343c780b306f61e6c359803900ee0fdc1968c91178234c41b083fd06460c7c695838b80ae32ac1e240af823a09c406c80af016633fc69c8c7501f200e41c58d2486ff0e041bf867c8717075c031832f04821c3c70b8e1b0d3e01dc441838f07ee) (q (ReplayFast.packedGroup 6 0x1e0e0f787829eef07bc798cf770c4e3cc24a3c9470a0624d280bd00d060940561a983708d570d4c3558d689f930eec80a4fc3817a37b2314cfc31f9113a60f786511f46400c16d872709d218a27e5c50d164d2cf67e28b3c9dfb3bf43414b3b817e14d2586cb0d0a023f2a586cb0d16753e762898f9ca02b0ee455949f5940214344fa50138d220b0c1c650118a0e14244f8500f8cba18f47a6c5611e9937fe3228dfe9e633cc42b84fb18d223ec2806c1f7040600ca805c65f044215841ef85a69b73141c2848afc967f19846dc47cf8f9e2cfa57ac50715e938f671e84769fdb16dc7f650098e8a1afa798c7811e612fc63258bf0a00f0b4c244861a96230eec1dc8ab08f9f143458847918f9e1e423b9c6d10ee6148a0ccc199029e065a802c1570329400e7498da51f41400667b82f89c1b01b47064af58a122bd27ffc5af19d53ff605f85329adf35bc3354ffb894e18f27e0ced30af12d1e156860a968b3f045a34b158a1a2c524d3c5070a1226524ccc9a70a1a266258bcb170a0e142457d4b17968a143458b4ff9894a3f727fbc2db062d3fd62eb8f1a9fe717742898f169fe3175c2c04e5f832a397c0cc401f803e00c41e24b3380a208c2582cb0516652aee552850915753fbe10385809fdb0ab47e84a058c96191c5024feb841a286616d864b062915fe322864b0c8e28622aec55d03f215fa7f4c509133d3f9e233852c9fcb02fc2964fe3855a0dc26e9c11f1ba606d27f0c65f0442155c2d14e358cbe38d277fceff0d053abe3d7846f0b7a3aba6f9cdf31c6d3f7e2ef85b10c113f762d385a31fb711941f64fd99f060d4c77f4f0f83de16dc3c1c6450f0535de15681ef1cc11e0e71b8d770f52189c78746bb83de16dc6ba86bb0c4a1e0a5b1c5dd0c312c661a98684961f2c6427f8509161d2c6658c850316c53f5e2ae81f90af53f5606d86988a730d4c6b48f850f4e14e46b58da891c32384284850b11852386588851111c122064cd851111013f4e28188bc93ff27c428189fe9e9317647a44fd18d5619a27e7c50314e52cde59b850315ed2cd659a850315e93f361a98e609f97140c57d4b339666140c27f8af296672bc42848b329f93269428189949157143c4554fc78a0214345834fc38a023f0a1e4c05d07913f16280850d161d2fc616d879d17e13f0e2868996960b1404286850716093f062868b189f7f18ac31685a09f7b144449a4fbb932a144443f48c98a1a23227dcc50f10e521f6286850f10f93ede286899a9f6b14344d1488d8a0e22323c2c7850f4d3ece0f78e2b8aa2191c7154fb185a20e127d7c65f06553e5632f8f949f5b07bc719ce331ad13eae16d8e2e9cff0b4c73f4fa98cb619ba7d3c51115e93e9628688c2815b01540564fa383de3e8616d82f69f3f121430b4f9d83623da2468c461019123064608f9d117a14244684f9d8a16144457948c18a1a141c28788c091b323642888afa9f3729cc28888a69f33114c38c4f97854609ba76ec5ad1db93e5611085a69f2700846f24f918c922a5a7c7c2371ca609da719c2db1c653d9e19e8f668b5316a4335498f8b6e16ec4c74f8d8e6a3e2e322879e9f130cf46674f8786921ada7c2c3530d6d3e0e32883530d053e0611085a49b47368c73a4d9f869e38dc6cf8e749b6736546d98e3687570eac1ce85789ecb16c47b88f650f7d3dfe6d286829efb16f43334f7b8bbe16c46b84f79821605aa7bbce330cd93dd62db860a9ee71ea43364f718c9a177c340496592f60d4c4b245a98b521ea27b7c4a90c793db61a38f269ed716ec7934c658c7e31927b4c68f0a990b2e1658276999f18fc6674dff9bfe19aa52cc34f14b13d9e1628276804b00946b44f658f5638da7b1c5df1c913d261668f489ec308042bd4f03883a0552414c019105139061ac8e291c821a0a778c5ab1e05396e06c8ef099e3194467844cd819e1332081c1031cb51dee2d5877a9dbf16b476f4d29819e34a22c8c64d0b21002606c8008988b3a646224ee5810a3b92742c0631d093d7e22c8532897f192425f4f4f811a3d3a04ec041013931d633d8c749c1316b47044e6d81a639b27aec2931ce139e63478e7882c7034c0b1470781ba1c1a7a3c4411e8d3c7e01f8f1e99a70d0c6694f5b8b5633aa6e8c29f1ba13a4e1a98da89a23039c749435d81ce0d723c5c0cd0f1530562e98c14852f04a468841e3852e078a7acc0550415001e2c780069eaf021c04483389eab119c14d80c89ea7118c262871c9ea318e42d34f458ab2174c2bd42138c760caa003c007042522fe28088be94c716dc2d88a62897f126c25f48bf8a1e143445f4b7d8ca619243278b7c96e716e42d985bd16e52b9e2d585b90b6e2b9a56ecae115be2b72278c0371e89044e08984f09e9f019c070851c9e9b158c0194d6d8c8a35b43404f4b8736398a7a4c6910c393d1e1c9843108453d16066809900e113d608984f51b793c961a2868f1e493d0e0ed82228ef7154467585df0ef53bce04380ff034a1a6a76fc6470aa23b7c334462f8b1e3bca267c62f0c56133a358c6b10d0134a601f8d289e8305f40da4f3f89e605aa79ec19f01b636fa79dc4911d26308279cc1ad097204da79bc4eb02c104d60d681348ed710245e544bb8c921dac25d4f358316059a2a4c5490cf93c7e0bd80cf0135362636c86ea9a5305ec6c4441b807e) (ReplayFast.packedGroup 6 0xb8419a493d86420e0a49bc08904f609346e147db88ba0e8c1fa47698bae30a2389c5d321610c6603080630631127e2ec8712877f37d434f849f20b5040e1df8943020625042de87db125912d6193832b046a0d7c1678c6682070efc4a184b5126e192408188f90fb624b42dd85b5127a1da449f47db926a141c26f893a8ad7126c5f8856b1c651f660e0833f181912d625a810311f20efc4a1892d0b7a25042dd893d0b6a24fc4a286450ed33fd40f58f331f56396448145f5888211e225ac4d1096915f62fa85a2877f24d428384e11275040e0818943077e1a2c25ac93b0783141c49a43bf8206250c0ac893d0cde196449f85af09c624b20acc205077e0c1433d867502b215ea1dfc6350c7219bc339857a8207433c0818903077e24f42db85bb128224b41e08921128a12d42be465da08200cc09183068afb14e449d84850d1e174430b44b58bba251420ac35316d90f063ec87db06760b447d883c10bee0da21e0d0070c361204064829d0b4a105411a43bf8206240c32187d90fb608142ab857d1fea15ec1d789410cf616f449683c1077e410449a830b022e35a43d48769096a126424d863d0cba24da081d0d11286196c3378675027236bc02c8dad12820b9c3ec87db17c624f42dc85ab125a24fc8058221201a040c19550d1a1a2433e867893ea1a30b9c32187d90fb6197c11083270656434c49e85b70b762504496900b21a24034087855f0c7943466cc90d0a1a708142ab83050cf615ea2b0c56107d2169a868c22f05820d92867c5ad127a35f61028f4480b7175c1028fd71afa15ec18483a100b6048c01950cd88be10ba6ddc6431b75432e2ef85b11d493b3e2ef8ceb1c161df41a387931d9d1de623783b70c121de42b750c98442431e32f90c58abe168a861c347041a0c9a860c33b02713d6e21684f69c173d8c7058f5aa17f07041c150bd81be11146e150bb80ba417a3ddc6510f7539f606f8e7c8d97017c3655085807203e40b880d502c242140394e8381da019c74150b988920e5c1ec437d81f206740b041e78492079c2e3437986fa0de433e50b7883e03b485ac53f1add42ce07384551bca008421750b18ab21722856d0ad0e7d36d63248db486970d2c1b850af8692386225ec0f7094212f2317c45103a618ba856c7331c330b7419a483b81aa06cc70c8072906320ec2838509106142ae6f18668a15333f4853c4b91a0501a603580690c7218c4195507585c20d2418a484b8bb21a441668618907720ec286884a8ef719343bd40098886002281dc5d120e9372e1a1903a8f5b1a4c6e5409d81a2027234ec0870d390036030800c8c5f163c3d6862e8f1b067c82d431b880e00f40394005801210046c6878d0026001418d50a5a082334a668c34119a115e62bc8fd71da5428e07680810921428602d83c481e303c47124be797ce19a284fc2951ce14006800905485970284165509d869e3bfa84dc08f012613f284cc6750c41411672490449c7f023c0498e3f1d89425e09d832aa12b0b042f9861a8717175c3208be1068a080416485810af609dc31c86310715424e2ab865f04423f72848c33f0392303283ed07d211f29dc2868a86907314042868838a11b16042bd855b0789422e1a78970a11308640f45087843a0d92842cddf0d69420e19f81c9033539662eb8f1b0aae088455182071cb13fee063829f1ff514ae29580c895772aec283850d15552a8e32f85a6943b28745514ffb891e186a746c6611ff52df60908e8c96bb2df45ae4dbb85ce36ea7bfc34f1efe38c2840c50d1361149e2938c86a0ff33a462c82511a2541f62808fcea0f71434488507992ea14344b95077849a0dc283ac5ef0b9141ce1268e749edf19747b74db983c6409a66dc6750335312e2eb857a988b31146848c4b04a6336a5a2cdb91689417e049905ea0e319d430c506f86a60d3c47f506d869e0cd2835ce491db541a6283850914e53fe63198ff8a04f16948138c32a05705948154edb894a3b6a830c28f052a17225f0d06117c1419e1478248a0cb0d1c6b8506380ba15e2736c0431cd941862eb85591daa414a82fc39d00652f862eb8be0a0bb031c124505b81ee04da82cc2cd04ed415e150836898370ea421747238e460bda534c651183528765348349143941561a78372a0a715642eb8c150b9a07748215051885a30523ddcfa10f76306a64fc645193e36aa81ac65f1c9218f24f0d03513c127161a789c4a09f00e4039504d8bae410c60a504b8656043c31e5049817a0d92823c3ff08162ffa822c6611edd410e2e685f3049104960928032a0830ba417580329c930bb417780329adf11642474b6d8c8a35ba358c6450d6128a614f822293c328a41ac89e096d3384419344a98cc212a4177863c8d0f1a1c7248b690a322db281fca571c6226c281ec13d064940ee094830c93970d3c1a989caa0730d3c199503794460d644ec503586a60d3c4e841098e5a1efa083c107021218f2819c1bf0191368e718834f1b4540c62ac8f618baa3d82817ccdf1c6d40b61a78f62a05712b427c4b5d8c8e2d72814c5b706a635c2813c65d0b453ad675a82f6931326242818984a04b19143248b5ea04719143258a1aa04335540ca501f8bbe351280ec0e70731406e30286a693870e6c1f84991938616e44c84b798b5e2de24f9c5010a1a27ca80cc4850c35)))) (q (q (ReplayFast.packedGroup 6 0x43d2013c02704da0d0c0c9c1291d61009e049808f0326045c1328a1109a606640138db504ea143442344d39012143440241998fde14343f441938332064a053c0930122029a0c9c08d011e064a1b7c2ad0e790ae604680910ff5064e0c9826c84eb20146da883684db21343e441998332099641c88490a0620d20cccec50a8601d2013c199004e217a03ac0c31c7d009e03a80c30056009c00d8029222a3bbc26b83f4833301d4061802b0332134c26e83ec83332114286885282b70b2430c407582b60664132885f0332056c132910d0332219403a806f10c216ac2d78869222220b2132c0c30182024c04887f482b7056c41e819900ea01bc1368265104909b60cc815b00ea01bc1b5826d04ca03040ad836b033200a4111807500de02ec1198235040a07f443082d70b5e1ff44164265818200a411180bb04c909b6060815b06d60664014822300ea01bc05d886504cb08cc11a81fd103a0b5a0ccd115033108f604980911dd5073e31a86390b41066603a815b057202340488199068207f42ea827483331f143ff881300be030405d8093011a0244047883d0fc220444128349104621a416b82ad1952342468d8c4f1a3a323411e823b08920e5c06680371de505d6110823482b7056c048903b00ea0664432910d00ea06640ad806f10c216bc416911100ea066442f415b80ea0664434815b221a2034430415b80ea06640e7882502b621a43f987ff0182204c1b0834906de05d4151837104ca42bc39f417586921fcc16d808f02ea09946544175811a024415687e104da07ac38281750e450dbe03a8199039e20943ff8813069203041b0815b10d21fcc06180bb011a1f441b784e9055a181c3f084f118be0d14405849289d302340488d091cc2313c74c84f086df030405d82d7068a202c58b415b80ea06643f981cf104a056c2e887ff05921f84049809106de216c88685cd10c2153c274886c86df024c048808f09fa18dc2e6426586921fcc0468027003605bc429812f0236307c1b78da082b701d40cc8265039e19ec33a86210cf61fcc3ff88250182024c046802700360244047881306c20d24400826d068a07ac3e8870502b6216c27d8853025e1c2408d8c1f18dd20061a48093003602443f08dc51001099603a8199039e20943ff80c1003600a440a87e110260d841a482651001205604680911d4d073e03a81991d4621720ccc815107a1f1403781cf0cb206620e7c0c1102a01bc00d8029044608d411981cf05920996886820a839f205441e806f018200a411182350466030c05d8093012217f416b82650b95066605d808d004e006c047866f09c219d40cc81cf1e21215e16e900080eb443403a483f8d123b0a400c08d0122311203ac80100e92046060883e90032044430880110ca020441685b9104621a241fc83d06c1208e048903a904318d47a84811902220763448ec70cdd204676380c30182024c04888110cdd205666680c30182024c0488fa9102319cc407cea10b9520362d588650573197c11082b8900316bc040882c810703041b2407580ea444c06180c10126024404188650feb33342fe8fa90ce6172a041c07522262ffc2c280830b5e16ac3fa882d10d21ff6888885e8feb3c1466680c106ca030c2fe886b104620441a78c108107030c060886110c620347828365103a0d3c6088ccd0bf901d68898bff0fea162403a8589012602442e78637213620fc281885680eb219c3fe8651018200a41118093011a020c048808f0bba01d42248369107a208440783531dfa2f7c5f58bf9033a033c14181d68feb030401482230122023c5f98be906d22fdc41e832f10021fd41a988149d77030c060809301223aea889c0c12226446432f8368a2330ae488980c104420da288bc1730369444e88991158cb219bc3398e9ea22721b4889865f0f49444e3ff9113107a2092889c35317f521e619e88788f4b08842d38639064d074e0e982890f494446015801b090a0f2c210510f859208ba632c1fd1b9529762ec8c64913f059c27e489d913e2974285889c913f141427f889ea21b024404983d4a21709d40728de48ef316e43bc4efd869e3bf482a51098a521532881cb8d22062f6a883c1cb09c9441633886770c41440e2008bd4826f03dc0d68136a20313cc296436f99ee0dba707c64b1c1e3e8287fc62705ed39de73b90b8a1fb115424850fb87862f3a87cc3c3179543de73b8076a1eb088c11650f381de09da18dc0d9063543c62198e5a981b072c60650ef8c820f0a876c64b17cd37f60288dfca1d72af42db8ac0a1d3142457b50af8e6642ba873c2c1043a08d2872c5d521c7157c2e44f978692359c1b882391f2d43862628c32a1bf31dc27e4e5581ae395286ec15b0e0941168228032a13f119c84f44a5894a306a0dcc53b0371436e02f80d704f61b4286cc67b032d374e07b819f1ba5435e1ac82e1066540ee2af903a892f16ac24b50d58bde1b8a869c1931a220652003c451000d43460668072a19f115c1f9473d9ace0d2439e50b1844208ba5afc3b70add2a5627c842e94b32a5452c8b5ea15742ac306500790c21f840f787f290ef140c43b4fab81fe04da7a5c0ff02c13cce19f81969d2f3a5c1244f1d88be3c7272cc4e702d5370e74b874898fb068463e4dad81e612425f1c40d1e9525061cb844907b5043e087813e927f) (q (ReplayFast.packedGroup 6 0x2322810c52909f515de2bb83c6a02700e406a8070a00b022413d86cea00303cc24a4ff98c6a18e42d14fef83d638c27e9c5af0aa22d7a7e0c2450ace4222588cb1106e53eae3e48a389f530d3c53b4f89a15a0dca71cc509118929de1b98e391c6d258e11c90e4825f00bc010812e914f229c282851114ed236e2fd86e2910b258c442811b139122564498894915b07d40ff80329127224c4568359110d22a67e988ce914f22a428088a69197236c28688ca8f731ee438f4991869224fa4c7c98f1321224e1a7834911253d4631c82ef1f810a16144828519e53d0e0b890549e6f08047f848ed969e143c4764f2f869e3862370c93f0666214c37088829e57043409f4a0b8c9619145054ec7833a3b1a789c19d210920160cf88049e23022486d4e7d888e39f2785c1a91e6d0b2e19f82ca8e0718dc3814ae988923c4a568c41315a1240621889008077102c01d49c58886271224fc0f315d10b36166849e9e0f00dc868437d82e20df25aec66516b92b5e2ec8ad68c2b174c30a4efd8ba24352779c2ef20953bbe2e890428e0712ac7fc40d781ae1c0a5aec64516b92b5e19e905895a3115c3db4ac7958e2b5c28d8ad09dd73cbc82d4811902208d276dc0e30e193b360718f2a9d8f033c88b4853834a3eaa24ecdf51c36214c24e4eb583ba1d22228c28b08a11ffe1fd87fe842718cc1094015802a34ca6f4c39b1bd13a9e82a8e391b553a662ee8fe09d0f1cb418a4e4b867e0b3c0e2838c9c4b24bc1994a5d868a2972711c11720091e462ef864d0f2138860e1854c9c1b41d43c38d669b830a7c11a47b3810a017c0668dc088a311442c787b29b4f068c0d08f268a5714ac21580c899bf17342e3829b0bf91e463c88608925f022471047b78a961eda496c92f0a1a24b2637c22d17ef0a741114b6f9d120552588cda7062916062e9858095db0d1c63746c785c21e72354c44308f1188e0f7877d0e4243fc2b8454f8a9e188c75c85c88d0b337c6d5460f80ca1aa22b0cbf70b45145e1a7868485870b0c3488388809b10741e14023809a19c40118e250e5e0cfc035404d854201341b4431d8b7216dc5764271963a14345a5406d96222b041db8af8809b008c712872f067e119c02685330d2601ae167838c809b0a84706872f067e066c0828dbd0046389404784670cc2404c36385171db60c742b0906b009a09c2034cb6f0a0e2d62011c2a11c1a1cbc036806b0542119c0348e230a660da4330838f0d22008a034c4670d26008c26a8534804701b40358023067e0a842798369071a01a455186c7059a183c82140058886001271fc19f03693896150851d011e383679983649c1318e417782ed1da63c2a6ebc68902b5371616e8eb49b6b04741f64da5930a0eec4c34d658cb21a2e345866e828f051c1924a7186920d645384d1d88aa10ba68dc44b1bad213642684431e0d345e0cb8053032934362ea8f8896f304140b54b738d1e31aa4edc9cb13b52dc62308ee695bb2b745b98b790b7616d45b84b7996e62ddc2b48b7316f12fb62db8d708d531ffc22886a88af315e47eb8bed1da63fba684cfa11b4a3e0a670c6910bb20b343104cdd8be6345a658c3bb0add32a619d830c993b0cec86080591b5d3236173812b0611305e1738c1698df08e41994c5f868a0652628c2e7167d0cbe6938d13065e32c209cc34103fa04e255cc50d157131362868b0891a3024c035829f11a1311e049845f01912fae5f58c51188e09346264c4f8c6618ec1944c138d260cfc6094c45810a09ec1278718908f176424842838506211a60fc5dd0e251bb686b8e29047e1bb40b04c118baa439413785dd1d992fe6810815497ef18e431883268bb7176c1008f1a97e711140d7875695ab036c56a4389867e0e225f5cbeb1a1a09446704beb84a6093c66e4ae9852a184416b43b181ba0ec2573c33b1b5d2b7656e8e0915ce2ba25f4c05720bd2f7e2fe84610b99059e0b3882d0e912ebe2a18a96975b0e6c1f64801807a101c400484d88022132583c2951c192b5614086ce8daf09f422183ff0b1221243b1874f1c361b5a1ebc44307f20f5a55bc5d504ed2ad62018d64954f068c7434a1181e6284254bc45f2201296e22f84f3085d28766c686b900ed21ae0d1886a942f111c14686ce94230a54712400d801a0f624f0c76708ed27161fc8e9c9257036436543f588ca0fd2486c0ef18cd24062208393084921ae2228e4a90cf171464e4863834209fc3ab485f81120a14367485d88b614fc299403b80762132429c0110421213606c80729093037c303847c908f02240eb4839849a1e1a41bc263203920b61a280a1033520a61698621104f03b411b48258a0a2c1a343c6830c8a1a1a411ca8b069e293a40ec81d120224341ac892a903b41bc4858349123920566438d7e90233d0c11b480d93c22872404cd69142d201606a81b29003036415a85f487a3036c1e847ff872235923fec7610eb210922fac4310be91fee3fd85870b122f5a3fdcbaf0b0a2eb23fad10307fe102c5c447ef8bde43123f4cdbf001a1f8600983d88a6314c403a80c88f930d4c4e247c59412295c1a48a928e13296c5058349152d1c160b984cc89fb2adc2868aa689e314344f144e9958a135e2868ab489a72afc2808ad484eb3d141e1426d9daa0f0a00cc0191052143441342658a1e144457b41999fea) (ReplayFast.packedGroup 6 0x22d413888e90a1e2d2a0e6c1cd059e0e0a461c8df0a06230a45ac5bd04e229c426f89e511691c0e2878fa48a3f0bbc84b43e19c6233dc721427187c2199456e8a7104e2009c2d88b750a3e0cfc34981c9070e0e341af82cf08fe03245a487ad0a5214045b2451f8b622a7c5558a6287c309c411085bd14e219940138a31067e1a4c0e48387071a0d1c1af82cf01920f8418e8acb0e062b4c28f8dfe87c30cfc0e48693070e0d7c1f0838c946328c45458a3115c62aac5274ae394622d3a1f0c2cf08fe0f840644adf8a1a29ea555c34f15552b262868b2094632b2451843e187c21eb428e8f80959329c460981bd0526009c16780c9052e08842de83671bf21c0e3818ac58a5210ac27b4a318b7a29c451884df14dd28c62de8a710cca137c18e8aab069e28c2538caf50f9d158e0b28f548ac3197c28d86b11bfe17741a3856086cf088432f833f038202040ba8233058a29c431b862d0ac60d9c7ac8127033529c60408a70958719942848d96956302047228174955736ac3d8874316da2aa6301837094e3197c11081750b460afc2fc8027046a0b3c0644a6b84063232473cb490a1e239a4f5c5071581279e2db8ab10a1a43aa253c4a7201d01ae0e6806a93cb143c87549e383d634224c7c4d71161258e2f78c288f93072c1c144d79106135c55d469d8a1a261226bc69d2122135a3d0c42d0b8d1c0656385190a3e2b2234eca2d0f9213c4274869d0ddb29ac536469d82de0b846b48cf1082a3a9c75687a90f62114c399874321ae41b4721827b0d3913c627889e48dc3258c73a469d81b61a721c4c69303920e2226bc4d711611b1e11c854e89af135c441456b8d263af226bca2d0e0205bc26b8ac5157a279456090eb130e0d6471b87a11e623c3c6d98ea51e4e1ea40d484eb03da03e42f387330dd9135e516870109ae2ab42788aa90d8e263c56f835905c219143358c9f0f521e9c39987290ad61b8450c46c789ae0d643228e370a1a3c9c3d487a70a261ccc3948e2921ae055c27c84990d8e15444c28fad0f0e2862380c701116343fc56147018e02220e87a88b08e0328b4441831d13ce1c0456e428386b20b8432284151ad23e1c3d487a70f6233c40d187330e521d0c22990d7062a390c06d8282910728b455484e91c6e1ea43d387331ad6278c44189e493c738dc3d38d6b0f521ccc28689e311070d647148da902ae144c27c863b19a51c060b7865106b20b842c1866b1d5a33c43d487a70e661ca449f8333062a03fc44187011bbe3c2a4f3c9eb13cd0c76571831d15d527be1e183ac93ab17e42fd80c88f931f244ea87c914e2287a4c5c5f91dd2117437147c99f560d243e489ee9167142c4c548af915e14442858aaa915f22cc28488ae95670aec16380c891732acc28888b898ab0acc2e74c5398ae3154219843118a53156695843b18a9315e62b8d39086a34b2888c1130f59440e6de8f32a177262c28489849b830a546e04e81859e3a02450c0e50155006600c88a08b3300642cc5075803241d26ddc0191b753a3600c8e8c915b00644564f5180323d42295c0190a5539fe00c8e7e9c130064704405b8032016a623c019188d3d3600c8f4ca01f006480742c380320b0a66ec01919b937de00c8df697d300645f450a5803242ea508c0191421389e00c8e26a06b006481a4531803214c2740c0191d0103c600c80f0a13f0064852465d80321972835c019213d15e600c8578a0670064819505f8032417a820c01920d5403600c90409c9300647244f5d80324032769c0191da539ce00c8e729ce30064738429980320a62552c0191eb91d1e00c8746838f00640e3451d8032147237ec0190df9032600c80c888ff006423f4033803200ca458c8b10a222a92535c50d14d543d628790f487a70f4c27d510180321eb450881bc9f933f2456050ff8a1a2aca6ebcabd155b143455649ed869239824f5c9eb0b6e27b255cc5d91bad28b6516850d145d2aa655c8aa90a022a9255cc503157143d628688ae9f9314345584ae195863f245704f5b803236ec7ad8032a1b718f4159c0190565405e00c9016983f08e460f50d58baa19f2092c019025a04927cfc68f1f3d3abe7578f7c9d9f16ac76750d18b6e3dda862c33b215f1a4c0e583869c071a441e641bd8d260cfc70141b78baa1722058c1bd016206da856c157132141de07f9076a113110c1ec507789ce0582710c34920ee359a60dc34504dd20c60588072803320c426f801896df068c0da47e98b8e173414d8e968f1735545b7459f88661e2a1f5ce2109c9019e10f807b0b3a019c1f5823d0191166604780c887d7054c22b845d0b3a0fac23185990b3e171c339866f0a9a1392252c6710cf20e32007c45d094a30ca006c7e9001e0032505c4ef08be306a324c649141542162ec8e78a08b0eec6ba4e8d9d1a411283ac63d1b7712b46dd506f8386317a6ddc4ab00650ea61d48dba9943144457c4c7f888e181423e4c7d8ab2236c66f4c798baa159c12285c8834f069c0d2819f035632820d3cc79033a069c63f4c7998fa31e282cc7b50b91412e29f848c983b01cc783803918393b261a08ec89eab12b408a48a181223d5244acaaf15ee0ee458d4893912a224c4504acf8a3214545674c85834606b46424c8b80c2018c64548d98a1a21ca464c8c911b140862159020a087144457e48c98a1e))) (q (q (ReplayFast.packedGroup 6 0x3c646014b1d980a34fc2008d3496373c241fc8bfc962b031c1b44ab19a7e300c2048d2c8f0b1e143344939956222f243acfbd10e921de0e38d168a0b141428888768a0b21cc282893893ff3cbc7a18d9493e727cc4ff4a8983d63cc253cc343118124ee286893a9353142451d43519f6e26a218bc50d11f504ce1a88133062d22ce459887a80b7016c1028639189521368348a890a1a29e21c8c39110992c4e2868a48920b3ddc48242918522088a310c4810c412a16286889891c7190c4714a75950a143453a4b099aa21532580c0df18fd06e606e81b8800b035400243bf863e3caa080c101077d2bfe0688c4490cf119c433484d88022132431c0db10c50ec60d183b0800f0a2c00341b9834606e257acd4f181e0ff46a54aeb838e0652572c3b913e12b8e1dc83b714752b660de8e5118252b4e14b88c094270ab4721402da01a00b24fcc1c921060414799465d867e07045fc402d8cba00b480b48ef93f2284a293c1650a4d23a61318d0a91cf080c0958ca89187144447388e8904b230c288882491d323bc2d688e8915322fc45485111563141457848a9917e22a246bcab111ad2b3619e82c50ad5239e2d885b711cd2b2e16d89ce8e071c0c46985b711ad1c0e55885b70e052b267e38b349403293c4d3c50d148123562d6826591aa09924ccc9a7133127f64fe850d141127d63e2850d13fa2a0c1a48a48861714344eb42c3a02227d2096c12d040607dc161412d868602bc186812d20190496092830a85870d0c092900d060d071605e80bf038a0da416148cb9196143c82149879f36143c28688a4911b2234500488b930e27c4288888a930f143c2868888912b0ed444a469d8d3a261a561c5b50b76239a560c2051b9527e628489f88f17066c3c58194957f411c60184031a652af6322868291af328446b4ab18a1e14344634a019402142c445488d8a1e22324f5c9eb1405298e1da8b1c946b2b7c54549eb8a1a27da447ca030a1e223a26bc66509ad23167a685a28cc302fc16b45a9858e01ec11b456380aa01640cd439fa066066a078cb010a222372034c39f00d23d1410280f10b62158c2d489aa8ac72b0c2b180f08b5318542e985590c82197c1108efb1de60e6c4f540f180d23d1410280f1097e0e7e33085a90b7a16c41cf8069146a231455f4a358ba62af430a48c595ee142426f8b408cc316a4561856380d2174c7eb85b1004e19842bc8f510a0214342878b090ac623124e0c50d15fd19862d885bd14c5158e09d81210ac516a60788ac30b522d442da8ac109be15822d4c66101e216a42da8ab109be01a47a281eb01e21a1451a45a98cc22b0c03486151e8a07ac2e9839f01e2409417980270a1e16a4477811703862704781813b0af1270607889c115c92b0e03486150ba60e7c55ec65f0442262c38e8efa956314345944aaf8d2635e2556cdbb09ed296616281bc873f0e7c0344a3194b228c2330c0f10ac315842838b14873f198432080270ab2174c7a28615022a3d847eb8207214a0e7c3f449c18b6a27045bd868514cd081e10381f9006527ae01388e59e363f5c10380328953081c7a242d386be0c92078c0690bae03c42548e7905a63e7c0138cdc91c70d0c61047698a2221ea254c06920622f8403441758916120c63341158c82156425440f1918201a40ba80f10bae009c2bc8e09010204ec09090e706ca313c08a8165160903c601382d10ed2380c47280f08f9f17c4773417580d20e2c457817500d20e2c2da89eb11c505d6332817509c90f8e6d587b10e861ea4399834f0d0a41cc721406987c601a43e780270ba239e47cf82d319b92aae38188d39f4e234a455c8ab15152356287850d1189099613288d487c72aac1f185b5157a16d455643e387c62aac5a4850d163529be54f85b514dd2aae2dd83e30b5a2afc531c50d155d1f3e53187cf14c60f8c2d68a3094c72bd41f185ad14b126764ce850d1355296628390e894632c4c2868b4091c7238c2878b4093d7142c71c499f803a37b2358c5130d61051e2e8862081e30b441c180f121ce0a7c0a340f1804e267c078838293cf345c6f68f3293cb00c412449bb8c723a5c2e449ad83ce172a4cfc69109120e12194c2e7065123ce2e885ef0c2d23961af8480891319ec84c44818902122406448df8cf641c245ac39b1fb517de02e8b3282eb088459f903d02ea3fe42fb836490fb21f47dd47ef9f6a26c23d2cac9169d15f6164908487c701a4138c65f04421fba0bac2d102ea42c402782210cbe009c28f827100f63d341af857d019109c6110865f004e0c9c3d28ff908ca17dc0648e7f00f605d2034c66500d20f8c56e84d104e20f8c2d685b716d619942848b2287c701a426a82710b6e16ec1f18ad904e216ec2db89ea87c7088403483e310422cfa2b0cb430a122be228bc529019112fe4d6850d133d01a603484df04e216ec4f3406984e216b42db806915862daa1b3c467063b0a54064406984e216dc2dd806915b219941108acd0ac20c72034c06904e216dc285850f168504c67f489ba80d3088413885b700d2239446e856111e501a613885b706ce01a46d587a71ad604c45a18b2f151e145c52941319b561e9c6ce82210cbe2ac419387a5064a3fe41e781310bba12fc52c8b6c86cf197c110851f004e402c04082331eba0d9a034c2710b6e01a2138ca7109aa) (ReplayFast.packedGroup 6 0x263c4fa8c3306c60f0c0c984550922277407681550aaa04fc087853f005e2a52036c02d0cf60d04036830905d235f44f781fd1aca263c1b18343078627d4095855f1d3e078c2e485f91ba2064c2488a11104d04ae321867b0682157c31d86350fd2135461985a680db27bc016834303fa35f44fa8363078634841a189ef068235946be898f0256048c17f855f0cf63a7c1ac821b03d208e455583b700da2b8c45c83b913ee0dbc53943598066227c55583b7077224e2182c55f11b6387c2e6421f843e0d641a98a20843f271c1a789d683fb29e4016412d958e04b42b28384818b0acc06280910b9504b66348ac7074e0f9466f412985ae28a4117402d825a07f40168c650252070c3c541fd89aa04b20acc06d11cd04b6016812d004205642b283050b8e175428281e30062092401680bd1bda419c11a81530252066a0c9c19315a6351c2028d4c8327353c5848d5682b300b40ac812d832604b20acc02d02b2087c01883a71ba20e8c53181fd221d0e8e0ac80311ba200b41d18465074a0f7c6c0841704690e9623283a509b60fca1d2c3a5074e087c321859b1d8619cc63287e8875b08142c043a382b200b44f78c65074602041ef8660874700b4094802118ca05644f783a3085219846f6870887470fa4272421f81260e8c0964159843e0564243802d166a334c094863b0c72138c1e183ad1d62427a214c0bd017e17f2062c2b30b8616fc06080c4843f00b4669863918ca121c1748a63005a334c5608b35090e10a404084d910420f2c015802d19a604a46328b3513de087c6aa8e5e904318e431d8421075a116c09680bb092510a60168dcb1582334c24383c308512046744870982a6066a10fc66102aa208410f85f9206510a631c863b075a10a475d812c8e0b159453142d7852a0b5a330cdc10bfa19844084429891a2c6c214429185221c222d4c44f15fd121e0168093025a0c162168b04857319443418e870f7d0a464ed835913962892137c49f0469073e2da85bb169105362da85bb14de2dd420a8a14805b0c1466886391ec200b4024c4e1118100b618281fd005a0b242ec8f8e805b230426f89ef060a07f476489f50786230429b8cd105d20d8c59a85d5057200b45a08b79039e092c56e85a9052233b46598d4b017205340a1804918c2332c0d38704839f17547c785d50c7218ec13786e30746073a137c5d504de0f0c59783ad090e0544119426fa21609ba57dcafb16662d32182c30512bf2c8c46048f18b7616bc57d88f0812f025c62d48f198b62c944af809711e12ca62e88ab1061b17bc7cf4305966a190c59f8205061a0c14091863b0c6a18e41748b28967f2cfc5554b41913e00b259fc8c113de138459f88c911ae27d44658f7b04c91f163e29037069e0d4c4e44b3f8b0623044f7836309be13844c783c31192261c4fa88cb11160a0c5718d20966b080c7344291846e0a44119489f805e10b46dd889e96670ed41dc8b1e95f70edc1dc8afa965316042e9905f0fd12c8e3218b72963b432c1414b1b844e2082584c3f91a952b4e1ff83fb1a9127d64c389f506a6222a563c3ef1dda31a406389ac956340ec2af8efd0bde36e2531c5d11dde171a1c2c3f320ba0e124f7c9ef09be00524f7cad3002a0204460812909b219724e1c24915c923a6216889e8aff07ac55588d704ca382c46540c58aca172c06285fc8a0b15942e744a7883a08d21c0c3811e650da67e58b56867715fc335430197d6141200ac301052e0052180c30118ca0052180c301002a0cec0e081291b960e0c1c68cdb00aa3f0c1b443018602334c00a43018602129a473ca6316950c0618080150676080c0e088e9033522e61db83b912691a361db83b915e5129e6e580159182135400a442987862ca2200c54909190c1e2af8f6f094e00ca00ac401060e100400a84e5037a08ac6e54401802a10a43468400885300542728693080307040948b1c870b30cc558432b88022fd200ac33b002a0cac0a8830c8657005419d822b0ad60c1c27242eb8baa3d9a14ec29d0b0e162469b429d99fa16146834015802a43046cc82e906760a74563868d18ba2c6a14ec8e7002a430441e8d99201a0ba417582cf058a419c19582331646139414e90c48657160482f83d4802b0cec32180150d2231aa00ac1f7067600542b5832b09c90a762b2829d17ee03244ea83e70852168431989ee86571a347828c5d07090476248845b1bee030c62a4015840a270c15f8225059e07dc473833b0c8613948838693218a2c741e1812306020514195883d005a22e4349811d16662c2400a4b338566124422d842916690476159811d0c662ccc00a8c33065a2cd612c85ce966712443c7845b0b490cae15f8225059e07f40fb88e706760cac1098faf0e9218c475d802d019210a41d68ab19c8e173a4e1c4e1115e13842468c5d1562270c55f440199fa10046804b2f8baa171488548b989ae22e2572cbdf0b9127de57289f685370a6c12445cb8b92172c04982b2965300544c74b239d8218d46cc4b1d86762c741c3430786763b040a88635060d2b6e3cb8490958f0cec2b584e4823b04742d343278cbe0c9a08ec11d018a36d2380c701158e2b3c56d4b1d860e0efc0aa4385846a2fdc1c24b1b98de0e12558cab11636102c2028bfc963730142038d2e80d71a4c0354abf957e2c7200ac0151636)) (q (ReplayFast.packedGroup 6 0x222c4c3887d04ca192c16d8f211dbe383c76e81ed03e2154425987a90f3a20cc45e882f0e660e5407e8179077a264457143a79e8a230c01680ab074e143428888d7111621fc4c382650f961f3450284d105b63cc40f681f11dbe3b742a888cd076610e43d487af0f4e42ac3ce86ad0e520aa415884a10c1204cc2f0869a874f3d1426b83b71dbe09920adc15b0b7623540a1888282b7056c46543a58ba23ada0adc0ab0ba21a3c1d2821f1ae217740ad8e370f621d0c3d487330e4200b443e8783124221cc4ff8910874b38dc3d38d6b0f521ccc3be80ab0ba23d14288850d112635c42ee8f9f09ae3b64313854f04720ccc44d433d8ba2258a055c0ab11810c9e110808104650c260348308815702ac094cf45155502ae19380ab00d243043498309058a21e41a390b10252232a184c30910f90c9e7a28aab01560cf40348309064d0cf63498eb3059a0cf443c806b053233742418f48864f02ac860887c815702ac7a287031e8a2b3410c8aab06133ddc118c8750a1a3ee2055c6931e8a0b4405585d11cf218642f786651586263a055c0ab046217bc42540ab86120b443498c0d0f9219ec41e848911be08dc68c80ab045e33a462c8e6f068e0a842ee8e830b3a094c64a8d7109aa350c4a88d348623174c193428986220a22080c06102010e7e758839e87470fec307438581ba21aa1b2cc6d22010d667628f5a864f031c63e428985121272118c309059a1ed41688ad71ca608c2184c8c106120b4482b87c886132304168901906110c362e8861886133d1426b802d155621f41328f7711723b7a183cc6d158a0322181cf7706032514286894e85fb121447942b38502406a10ec21d04b909d682f8aac84e315642e985cd0f9e1c4a137c33f03820e3210ecdbd133e087212ec1c9067e279a123c151102108760e489f92205086e116893d02a9007e00f855c843300b443e420395f2143c46341f78142028c0f4c9d50685053e33e819b03861a520a1c5d1061904e60d68eea82471c4c60a8249018e3b9a024c509078100b602482970059016e32d868a8093012402d40af95f62b82041c219043a270a02dc8c900b604e4016405b9afa097402d82710059016e016805b13de305c8438c5080b7020c02d8303005a0a5c4af825c80b700b414b8083040607dc12e89ef02461774057814300b6053c034814b11964194192414f8bba09bc034866509ca232c6b68d710a260d1c7b481490649016e040805b0469050e747821b079502be041825d024600b46d78675052e07ac1128227028e02bc2f880690cca1edc2728155091614fc2aa88d109f6050a057c083044a00b46d7867504ba051c09185f30bba0a5c4f7806909be02bc0538480824700b46d786750106080c12e85d10246053c2e585c90c62147a0a7c25d005a020c1018daf0cea1744091829703ee07ac03480910e920c9409d83270287232c71b87a90efa0bf44124123844a1862057cb5d0cca199c3d38d6b113a2c3c453834f0d0d020e0168c19024602bc53582e713de190c60b8c51010608641598e8c815f190c4f7825d005a0b9c60c80af14d6048c0a185d103d200c410c8567029e347413a85c6829f174412385c7029e17c429a4247a19a053a0f4c64313de097401682e7183202bc53581230ba207a42e58143048d09d624f822e829f053c46042478bba37c40348247093e0c02123c8c1029e144c123414f829e3da2123cd6d119507a60f1874920ce0c1c1924143814e0acc184863321be10b42158033043207a41238365064a050c73f822c814f09d405343438b96024415987a100650d0670590c30ef50c9e0fb8dbb11d23d72184d07504322da40f44307828608b212ec02d052e097217ecceb166e140462642e98aa2164a160c46719bd09760168a6b05ce27bc12e865f04420c9c28f808320922754462425d93de00b4034866d0f4e35ac3d786ad1196261c46b82650bbe40b45a3825d122509d631b909a84bb143c54242058a1a29320fec2a316c5073e3cf873483272c4c52b414d96a61434592412d8f8a143410f41299ae209942ef88d6821f2d342868b1e812f2c0c2868b3080db115c6d6402d821e00b202dc49f039e1082016c06d005a19ec04b820500b6006c846409793de00b403681fd09c2263c33d8343068204b41e189f506c619d409482fd05fe064c33185ff058208ac11386190bba17cc12e83c3032638540a9814b216e09d40a688f102562c7c475809712b50b0633a867b0582186411785f304460ba40a8830885830d0433d8643058218440a883090c7626ea096c06d03fa138409482fd13de00b41a189f5131e0d8c33a867b025a0bfe72390cf0c2d0bf626a81fc825b0f0c09642759ab2321413a412d825a2bd213acd4f1a2a318468f8c8b0b52356210dd0a50e09073e3ed83f500620e9c53140ab815a20a4055412d825a30242018d46825b10241fd8c0a82572bec0e785b5112904a60168341156201b6036810f89be07f2062c567018901b6036802d0686220a036c9ef005a043c036834313ea08142bf410f83fa138413a806d005a0d041a1867b13de0eb456e81290612043c5638031025904a601683410cf627bc31c82e9138602f4830812920b208ba087c36313ea054457a406d83fa35944f7802d06820d0c33d86431d3e35f4036830303ee080c17e8305060e) (ReplayFast.packedGroup 6 0x49c162813c82eb180423c413d9bda0e0209dc0d501b232fa097c09308be3a02056c4e70a5d029e0a58c9480ab030c2494029803602ac2b08a3108fe2d1200fd0310ba61564886801f1e8a15e424181f905de04ec1b282d2803f00a42e9801e805344345f084730ba6156416989c306be41840a48382803707341af83470d2600b42708acd03960154014801b18da443410580a705a20ddc056823d015621b4803886910c23b3c43240ada21a030c05d8093011a00ac00d8d81064e0f1c24880ab18a62112053d10d0052006c1058c6d0186024c048838d135a3a8405380ab1026401c3e8885b21ba1fca02ac1cb159a07341af869300aa04bc137838d135a04f42a6851d00f603d40568df1043504f64d6845b019201ec2458429060a08da097c055039a04bc37e823307a622a2097c1cd059e2b341bd821d115101560e581cd06be1a4c02a867b071a01ac2448e8080ab072c0e6835f0d260cbc252812f063e0c8c190813b027a05d42a6814b08be14d4277822d0192436c02a80f482eb04bc0e68323063e0c841af817508aa428c25a412f839a0cbc26f81cb0d2609bc566835f005a173c22a8df700f6122c0aa904b18ee04bc21784f90c6e35cc10945cf8a9a117c064807b01ea37c40aa432f839a0d7c1678e811bee10ac22f87ad1151073634981cd10f242bc0e587c90cf60afc1978e810b9e26b4244cdf70911173e50884670a990cbe016808f0052024400d808d004e4434105832f20fe1f52027c04f189504263288315021236a22e5c5a91c1d170e1a785ad1f52367c7bb8d711e4e3f4406d81a3050e177c7cc42cd9f622bb416645bf80d21e0a2d4c1eb1e8916063a187270e6e27fa2a7d08b12f504d607b813484db09b404985d70d1e0f3430b84611cfd15160fc907484db09b420c861484db175c30a855904d9078631e81e102224292160c06501161124367427d84fa3cb2027c2c10a8a013c12c81e3046912060168998861b141c4d442c18902153c04881dd0c2a3b4c18690530cea0b046bd448183ba0964240861a8a9f153c347830c8a9f077412480bd018e123c84a430d83ba092412c85f3061915160ee802d041505e631381790a9d0c461ea83111c3d06662eb8fd71fe201442fb8199017a3fea135c0551a2237bc13585448aff10ec6c283d681a303448024567888210c43cc456587f21aa22aec0df1d161c6228fc7451e8d146e36d874b0972113c3f08f388a0b00f4039831b01aa32da26dc05f00ca2ffa26cc1ab0d9512c622d85fc894301ac10e449f99fa113c681449d80d235c2244c45f0a99121e2e98aae8907175c34882d10102439c31042d381060b4c4e144818b861714826447f80d238dc6f1847e8427020c109447f80d2177c7bd860b068e0a8c85f44738aae3f841108aa308ca3a0411085570cbe19047798aa32162081c1cd86148843196c33786731dae3c6c2ab863f04423bec779839b040d051e2ea842d028e04c21c6c6730cf60e321d9c2ed07650dee349837b22123a02192cfaf064a1cbc7fc43f587722652119cacd0d26392c119821c87e72cac1dd8b5a87d30ee41db868d15fa2bbc239851b092d0f964cc81ef00910b5e21482d6878319ec2e443b383ea3f021b2c2211f5d016602c820a84670cfc2b582bf00d603246098ac50a5218dc3d6836508aa091c2e781e30e92077411943898c8a3e4219ec24502610c1e2ea8c5f13aa059418342fd87720edc53942c1803a05940908e5e84bb397403c41c58e421ccc18141478582171a081c02d020504c68158358820715a4081825d0b76137c26b410384ba009c13281030262212c0e28cdc826309742db8560820709742d685bb004e040c34885d105a230a419e81470be612041c4410384ba16dc09885b702063eb4477410385fa040a1c4c93113d23eb44c643438d420e1a183cc7906850c0e6ca8e231c310bf6284895684bb09745a28303058a097413281c107060bf41a38d710bba38dc3d38d6b0ac23d8c518879b21c90c0e12e89991eee0126024893b1291097612e8a5904c9097612e826507ca0f0212ec26505fa0ecc2898303059e0afc12e8113060e0872181c26507123db418143b38766304a1f2c2cf057e087412e8c6d060e11fc88843c1837a09921d9cb1515b61eb21d6cf7712250c0e18187ee85fb1f64132c02d015607ac43e82651c662232132c0ab03d621f479885b71c56235c05582650d1e0e9417e8efd0bde157c1129026874f0b745654309951202aa0adcf3110f904a611c83bc815704a4016830902b601a4055887d130e3ddc11885d5119638dc3d887430f521ccc39083a70a1e27fc51d43a79c6e1e9c6b58645113222f416e8db3076612c43524309805a21f40ad8069074e3cc40f683090496144428683ac877b177487243b39b3e0d3c36343ad9196226c3e587cd0c8a367c1a78fa91fa209ec11f8f271ae2036c702845303463932184c30902b50e9e0558986872b25fc101cf77124505e611c903882b723040ad83a702f216dc101417981560e9c10c81790b06235c44589870c9619a43d387b11ad61ca43a183951066143c3e343a79e8a1c0c0bc802d01561444286858311ae222c4c3887d0f9a192c33487a70f6235ac3948743072b232c70782db205229a480a83531d26366c2f281ad1faa43b20bcc0ab074e3d143328d97005a))))) (q (q (q (ReplayFast.packedGroup 6 0x28c416b901e838300a43328212809300a40248665005a26640e08069042708540fa8f770f5229c439082059fde3d120e0c02d1332012408182c314e2044e2d48e32809312040248b1711820cfc2e98cce809329c4460833f0092333c58b404991820cfc339867700922c5c0898c6b0ac1044e2d5811280932c5c01481ef00921c943c08ceb02273174518404983ea3afc014c113009234340168b17040a01a410a87a90e661c840fa88c1067e266416e8e3103d60b3458b820500d208543d4872103ea266471881eb1b2a045c58280751182175417582cb014600a40e08306840b040c10941138226012410282150f52213458b88c1068a07d45a2834f1f5206c40e28480842b19b458b4205962e21341028213a06229c2102c069058616b40fa82831689079e0348f268227012458281e7022507d61868205147d044e109802d11820d1431f85d5206201d410e86590abe262c1168513022617242e68a710ac20b0c5a285dd0bf6282c32886810c7a1f0411e86ad03ea30440ffc5b90429044e2ea802d068a090c122823d20ea07fc089423d85e240cc77b4113868a007405182f104ee18f47388113032d08b603a88c1047a2acc119421d805a230410e822d046608f60ff81f5026108ce2ea834504ee0adc051833c845b01d401682a3045a12645388561058626645a28a310ca20b6c2ef85510b563392116c4f708562aca10ec51314e215841618999168a28c432882db0aa216ac24b8f710f7a1f0c3be879d0e863c34257843915e629cc29e8ed0842700b4460865b0baa40c41d9821303d607fc098821d14e215844cc8b4514620d0416c8ef0843b196c110898b064a1324299421380ea175432d82130442262c559822e842723045a28561206229c403a83b31462177c2d5864d04260ba4106822f05460aec163860b0a561e4c3be8f0d07d208562718aba8427177c2ea83450f121dfc3e087951ee2182c28982a320560d64051827683cf012452e88c083a70ab47e641cd84e218520d9c673068a0284879882c81130a8c11c8088834f1904243415581aa376209ec29f0f6a2b92097c965132502c61c984351a36402404d40a7879a10647f840898bb2306a03cc551134632c44d8405581123aa2003c2c5000e0cfc123400782aa0b44167800707ee2afc22c805518264002003c2cf05a2001c22c80551826124a02ac6fd18da0152003c079000e070416782d117de32fc0408fc9198218040978cc280f3001c053807902aa2ffa03cc0a700f2022c0e082cf057e0b44040822904563f240588cef0b06008c09e8d231a6633f467181a1088203740e940239e9e008a058c0b102ab118c7518e80827b118c6098530816334cc69a86011a6d029e03c800702de0b3c168836b072e04bc09d894101621d443a986f91b9a04f46e481a1033e029c5fd413b879e04ec114822b053a33a4682862f1a8904ee6038585180902c616882cf00f204bc1cb800702de0dac4a087510ea61be46e6813b027a37240cf80a701622f92053c0811f92029c0a58c96827b300c6a082290456340477a8ce682770c3c09d8dc91806350411484511a0104ee18780b7033e085409d808104523f246838d01014f1804053413b97ca0c845fa412f838204bc28e808d004504be67781c1067e0e1c3398e9f13a902c626481a680f3001c097816f059e0b441b580791922300469c819f010208a406e81b31f9234ec67f86f7004e18041448d3d0a3a349203cc007025e052c6004007825e07040b782cf057e0dac037813d027601e435c86f902aa06cc0d0819d016232bc692808f18ce14742318d3d099234c400381a7064233fa058c1c1027601e435c86f906d605bc0aa80b10a6e06cc0ce81a10d661d146f0874b027a0b140e690b9096e14bc273850915d1073629b806f0992069c187853308c6348c6568bbf06420c8c0898dc319fa323c6874155838204bc65e81c1027601e435a86c102de05546ee81cd03ce119c740808d186d079e0e08cc2839b05bc0e0813b00f21ad436081551bba073465d8c3708c6023474041cd80f21acc3a581c1072e2ad466041a79d3619720aac1c1197d04f603781c1058a0b3c0aa8127027a035406680d91bda30fa09ec1c100de0554097816f059e01e435986b50e961b0409e81a7039a023c0c38e810a3a084c2318cbd03ce377465f41e798760e5c55a8c40839b069c09e80790d6a1b04359812f038205bc16282bf039a4364011822d0466079c10e4233994a377461741e78426017c0d2844d050e079c65c8ddd186908b60e08cbc839b07040378155024e0b141678dec834f01e435c86f902de0dac0d98805033a31ec03c86b90df205bc1b58805027a1ad436086b30e9607040378155025e0b3c04781871d0214742318c91034e30b46138397156a30aa0d3c037013610cc649413d80f21ae437c86b50d821acc3a5806f03820554097816f059e0afc1b58c130a62118c233813d034e061c0e688050342309464c8ddd1935073610981cd0356320410ecc831bba308a0e6ccc7198a0e5c55a8cca827b0afc1678c13038214c42338463087e01e435c86f90d6a1b04359874500de0554097816f06d606cc09e8187042607346638cc5199230e41cb821b88661092109ccd5188600dc6ed8cd6839b017c14687b3089a30f209ec2cf03820cfc1c3806f02aa) (q (ReplayFast.packedGroup 6 0x32c78380370d6a1af436087670136142c23b428d85122fd4624823d03ba000c1448c49014e34042198cff087633ec1ce8a5b194e282c05d80bf017a03d467e817f196a39c467a844300ca3a445d484c7099218f464485c1034a3b94683417f98922fd40538d01088608f4065821b0dee1d8c0bf8cfb051a11dc76384330577329c78e8cfe851b029c29e8d0084e3032c78f809b15d209c20bfc17f02c50a2611e80e101c62fd465a8e57014e340400180f519fa03845fa80e3196a0014221823d019602fc35e8767051211f429b8532800b12dc264800519110a260728cf5014e07d60b48d0082db0d1c1b688630706205a07ac0f5007700ec62440f5817e000c6828f5319f6131411e80a71a02032c21d80f519ea03ac5fa82bb02ea341c0b687db19fe17d42ff8d8082eb111c0ba416d99f6029c680843b000608f40658ba9065a282c67f844108ee14dc7fe40f580063d4c67d80a71a0210ec04a8ba9017e3414262823d0546181c0fa841717ea03d40b685430a5a20042238cff1a0e1f6c277832c83eb35446da8fc90b36186a0b6c23d014e34040658d051e0e181c6e74003800603460538d011a0614ec65a80e901de08d2001cd03000633f401d8c4902da32d4074804900fe33fa024c0e917ea00dc02480a71a02111411e8e5b01de33d40748bf5014e3404222823d0876171467d8cf301a2077438740d1849e09ec032823f1b16074466c90a503ba03440d481ad194e042c644416d810a01940538d01088a08f406581a302da0e14367821b17ea03ac0b48cf482db01240538d01088a08f40fa8bf501d633d413d8cf3051a1d8c3b0874f0eb2171467f8397086642e468d84230972329c273816d191107d60538d01088a08f4065821b0ec610f423b4049814e3404222823d0196012467f839708661ff423b40499a0e012467a80eb17ea03bc65a8065047a029c68081f505121c1c15dc21b0ec50a260248cf501de32d40d180eb17ea029c6808445047a032c05f85e30bce15fc67d821b0ee214942738ee6843708f40ee41f5996a341c04280a71a0208f41c286011a0901260428065014e340411e82810c0a2c041c28763196a385c074804882d3181c682403b81ca038411a40039a06000c01d8cff02d2312407281f482d3340c001803b19fe05a45fa80eb03eb33d4140827b03ea341a0eece171e0d05a601d8cff016e029c6808445047a032c05f81690d661af43b7876708ee10ec6bf828919f505a611e8f068077029c6808445047a086c3b187611c2e1d64360803b19ea03940758c4900933c1c5fa403b847a029c6808ba904fe0a0413d8cf91a0e33cc01d8c490866027466c81dd02d233ec02e8f0717ea03a415d8049196905a67a38e6d09ce13b40b78169194d0aee05f80bb0736104401983ef1b22165c083403b99e6029c68080e117ea341401d8cd904be3ad210dc23d014e3404065847708663124072821b19e9000e0538d011a06111411e800b1892038407280e319ea086c5fa8cb5014e340411e80cb00be1d8c3af8e170762000c039428d847a029c10d8d008017029c6808d03088a08f406580bf010a002c6448061035a1d5c36a875f0eee11dc21d843319f633fc6bf828989ce148c25b871c8017029c6808d03088a08f406580bf017a02ec0058cb501d224345fa8cf5006e01cc35e876704372124682407f97ea00dc0538d01088a08f4878400b810a029c6808d03088a0a2425b828d0e8a0ec4005807f043633fa03fc05f17ea01fc619428d847a029c68080cb017e1d7c23b843b0e3a33ea144cd03034602140538d01088a08f4065828d0eae1dcc3af84e708ee10cc144428d847a017c5fa807f099620aa138cc7301e633fa11ec3f7014e340405f80bb175208f4682840b080a2fd467d80eb01c203a4028839b0e3a3d4c67a8c49196a0fbc25b84cb0986340c303853b03463224030828d0502341c2cb903504e10a360538d01088a021406586a70ee610cc27382899afe33fa138c27f0f2e33e211ec0a71a0233f4116c3ff1a0908760a58c88842b10cc109cc6319fd07d62e28cf283af2fd467e81c1880634120ccc4091a0903ce0b78173194e041479f40a781e603b411a40758346067c6818c8909922172024cf1f18e500a60fa8029009221340538561055a00b44cc8075058606644f640a780ea0b0c0168999009221342e880a7162e1a245a281991f9a07f468441998052092c0f583e51e8a29c2053c0a7005a07044cc40a780ea0b0c01689990052012442680a714e23e8c38f8e130e421cfc3948d6b04960f9416d8b4503ea0d4c7e68da91a12366c82a8da31eae0a9415581a308a6161c0eb40a7805a266403a82c3014e044c58b40a78052012442680750586085410982ad0ac20a8c344821d18963fc4053855b03320f1210ec0290092213403a82c3042a084c15685610bae0a8c34486190bba00b44cc81eb1a122d1210ac049109a0d240fa4213805a2664024884d00ea0b0c2d48e6083ff19541a985df1dfd01d6024884d005201d40138069162e33342b082ad168a07fc53884211462177c3268eff069e07d20ffc07500d22c5c66681ff0ac101d601689990092213401481c1162e33342b082ad00ea29c4311873f06e207d41a78b4480eb00a4024884d005a26640e08b17199a15841568b050496346403a8b450842) (ReplayFast.packedGroup 6 0x2fd429b8d01017a341205fc1a50db61b9c3ab8c7102be09e41ab830f06c233e205ec1a5006e0334205809f1e0e10cc35986bd19fe1b9c3b38f4b09ce3b9c5b8843f1a0e180423e40bb9a0e0a0467a40a7814e033402040a780520514644815102de14dc5fa81631a02152c65a80a71c7d02de0da80a78dee385c6ea8d04813f3c1c066815c813b037478386b50d721b0437c8ddd1d8e0aea03fc0dd04b901f60008ad504fe341c28e8cf880f738045fa4049804e110c0008763058209e406484671a0e05d402a8281086633cc67a8e671891010e000843b01723122020c15117e900ee73b8f0680470dac5fa80d9010e2ea4011837906fe33e467a827f1255008e02b8001194633641cc826904c233d449b8cf2801b2a9411a400b880a3412002c1491911000e22384451a0e41ac6814001807600146818003196a029c680853b088a08f4065808502d211dc3b0875f0eca1b0437c800b0372026c0008041006e0ec466c8bf5045633d4152809e801700346398003196a002c0b78173013900360538d01000a340c0018cb50a76111411e80cb007e05ec03e8cfb001a38f404d400d8016029c68080bf0866008a001c003017e02f43a380ef189233d407a800d0d8602f405f8747189203a45fa800b014e3404235859f19f6008e7738cfe801b02f405f8747189203a410d8bf480170014001863b09ce13e4005816f0946000a005c00b000a0342005c023196a03a40068c49000a340c02180b7001601fc67e804919fd010e06580a71a0208f40028d03088a00346248023196a03a45fa80ef19ea010c03e8cfb0006148c25b80bb19120efc67c827f0429010e0ee87708047003462480a71a0200146818445000608f4065853b034601ec67c8043191201f467d80230177001468180bf096e12e438e8cfc80fb10ec71e8e6c80f7001468181a3014e340429d800d1892032c0da80051a06068c0538d010a760214222823d01961bcc37d876f0ece149423b867f0866341c67f85c5050a002c3ab806519f900360538d01000a340c2228003047a032c07080e501c62fd467a8cb500be14ec006804319f20e0c1b6827f03721bcc0b68bf309be206a021c1a3077e12dc011c5230eee1bec0da400d814e34040028d0301c632d429d80e10196322471f86f71c2e02ea002c003047a029c68080cb000a06fc65a813f001a33ec03d8bf50a0a00f435986b50d721b9c36086f90046329c0218e6d107606d4624853701ca3f9467a84e706da058467c80ff0219010e03e803a8047003467d823d014e06fc03d8bf50a0a1acc3a2802300063404088816b1e7e010a03ec00d19f608f405381bf00f62fd428286b30e8a008c65a80031a0205cc0798ca719fe04440b584e71e8d01ee01181bf196a000c0708c4902ce003467d80a71a0203846248023000600140df8cb5027e39b435f86e700f60efc2518b3b191241dc653407b81d6008c0df823d00fa05fa011c16f001a33ec0538d0100462fd40b1803a804705bc0068cfb000600140df8cb5027e08f40538d01019603ac0708cf5189210ec73686c50d921be43b38e7d1a0e008c73d8cf8801b003403d8bf482ff33d465a8cf9070639aa0b3c1730946329a09fc1a1033e33e4086c3bf191103ce0bd80f2801b06fc65a810d1912067c037805f0006029c68080cb1ea633f4221817f01ca33d40068e17200a33cc0f2813f0116021c67f8ca702222fa209fc00300de06fc65a8f5319fa05fc0728cf500be0434644819f014e340422180cb001a385c8028cf303ca001431d813f19f22b54683886702223b840b3413f80de06fc65a8f5319fa05fc0728cf5014e3404221805f10c61acc05d410d80de017c0df8cb5000a000c11e80a71a02032c1df810d027e33e4176814518e600e47a9807319fa1acc221817f01ca2fa467a8cff0116218a0dfc005017e3a4207ac24b04a6093c66c8cf303be0922021c4e71e8e33fa002c1bf000a131467e4005800a33ec0708c490086029c680843b096e27143a687590d8203d20dfc4b7000a33ec0538d0117ea131467e803d072100160538d01000a110c7a98cfc81772fd4006c23d1cad001625b8003014e340405d84c5099233f4644800d17ea00140048cb51b1a214c65381bf0945003667e80030c6a08f405380cb017e02f407580e919ea32d40cf800d050209ec6838cf303ca09247088ce1071d08565fa8037010a08f406586ca817733e405d80bf017a09c465a8e7119ea09fc10a8c4901d22fd401b8085047a032c26484d9191109c667c84b7047a032c0d0827117ea03ac67a827f098a132467e800d191109c605380051a0108560538d0101c2038c5fa8cb5000b13140028cfc82d3029c21e8d0081e703cc63940f581c231240748cb51e3e31cc065809b04e205bc0b984e7013b2de465340038006029c68080cb01ea33f41448c49051a03ac0748cf5196a027467d843b0086341430385650ec61d843a787590d82271413884b709ce2cea04ec28d051231240538d0100a2107410a828d01d633d41448c49014e340407a8cfd088608f406582bf19b20274364876702d211e215fc28d0512312407a8cfd00062ea415f80e9196a029c6808443047a032c7fe853708ee1d843608f1f02a231ca15fc41d00a2131c2608cab0aee18f2146c289189203d467e8bf5051a029c6808443047a))) (q (ReplayFast.packedGroup 6 0x4160048cfb01a61acc18d80a681a712dc0048cfb0e961b6c4e28cfd098a003c68140139e7212e437287551d39002601b8c73020a3124004801319fa0434680804301a605ec0bb8cb5194e054c5fa832b183a1acc0a48c890a362ebc681410d820a3124004801308aa1064086410580ae00041cc839d20620f2a04fc16f0e19021673b807280873404069803718e600fc04f8bf5008633fc6e38ddc8087027c5fa80851a0200dc639803f0012004c1958042813f0214680803718e6014420e8153196a052c6448213033e10cc29e8d28810b340401b8c73007e33ec0b18e6d17ea1b0c36c80850966047a042c03718e603dc10e4043887a027a009c40f1865003e01b8c73096e132c09b8c8880130e7425b80930002021400783f7081e107420c8cfd17ea136c6808d0501b23c1c22186b30e960f641ee8013053a00242308c890992340c0ae8c66801f0e7425b803718e6041400790e10996340c64481ad20b6363435c8f0700862fd2082c1051a021154086c0e10f6e32d2082c105021a2fd2091cb710245041625b839d19fa0414069803718e600fc03984430d661d2c1ec8013001232242648d0300ca02140498001028a1184064815d9c4e09e45f98cf8828b33f422184b7006e31cc01f80d300e61acc3a583dd02230a746824009801236344298f39194e296c681410d873a010a082c39d08d20fdc021832a801f0fdc87083f71a0604141fb839d08ba36446348c3300022ea46bf800f09ce157c0f0810d1a0243f47fa83c2821b12dc01b8c73000211142658c89027211d429d810d196a31240c2870c821b021401b8c73000203dc0d68dbf04f21662082c815186503fe64480ef033e00dc63980f519f610d46948537083e03ca07ac4b719122f8c67e90b7214d03ce0008d5b1ade42a2077c03718e61e3436e86c1086e3c7a071c78d1911038667e845500022ea40708bf5083e42dc248848f1a06038c624804b1bda3c9472940e181c233f401b8c7300de035407586b30d721d2c37c80ef02de05ec62490b30e3613cc7658d030a36155464440ef800203bc67d8d050ffe341c03a80e91bed03be22a8001073a106452d848f1a0614dc5b740eb806e404c63940e199fa06c401b8c73194e03e40b8819d01c22fd401c80d501de1bdc37a8e171bbe01cc0b080eb1d9503be0d88cfd01c22fd406a803718e6329c0ce817108aa00040da8537091e0fdc27f8f1281c3329c22a80370002107c85b848f1a060384624804b21a63792074c295054233d40748cf881d7139c6bd40e981b639ea071c53701c6152c65a40e3810a113c032803718e600040d180cf02f6376413c8df681c300dc639803f010a113c032853701f206a40bb854b196a033c76384cd1bb21bd412582791bbe058436684e7047634744f28cf281a3000422d82988197322407b8f38817334040208cfd1a0a0ffc27e80b9017a340c2338529053a169426940bd8972087205ccd011a0a0ffc0138001017218043038d07063a33d205cc04307423f2434783c3079a08ac625404380a20f12020c0410736010c02884110789010e020839b0a6e340401b8c7317ea00e406c840f07da10fc682840b056a010a05bc433078a015c6244043804e000423e88490c0233d45838d06808333ec29b8d010086150c68184450082029e0a98bf480830004203831b01b2027435e8cff0ece024c3ed847d00823412021ccfb006e31cc2598d01196a037401b8c7319f6011c29b80431a06068c0538bf5082e30cc67f84311a5231240a58c891ba602c60b78e52814f14dc04e8cff09be30ca021ccfb0a6e34040218c8902962fd404e8cff09be438204ec31b1cba159a021c4631a0232d406e803718e633ec023800100c2067c6e9816f02f605c46248ca71862032413c809d19fe010c2038e5317e9027623184f30a69010e04584410862360a020c60113aa341a01bc09d00a600dc7328cfa806f00a40a88bf5014e312401b80cd008634042a5853f196a340c05b8cff08960e4c21a80b1194e010405c875a8083041467f80411cb2108a05cce171d5502c60b980b0816f00a404e805309aa30ca021c053013a05445fa8043088a110468190e119fd029e0008041017102760a88bf519fa014c04e8d010656110c0218cfb01b20104014853700021c348508c49073a3c1c67f86bd0866278204ec05319fa00a40a88bf50a7e340c0a284d5191212e40e084fc80a7137c0144043808200a429b8043063639743cc4041808233ec04e8c49031a32d40c38ca7033a00a40b7853702a22fd406a80b680830274624818d196a061c653819d0322014c0b780290002029c06880410a6e2ea406a81b50dee1be470b80bd19b2395467a835d0a9102f680e8ba9106e097c1358cf519e6127c78840a780820274624818d196a061c653819d005214dc0b78d0101ba06d437b8e171cae34042058d04813b00a40b78537014e33ec0a88bf5017a32d40658d01013a0fdc732832a813b0334783809d0d72340c37c8b6e8197032c6538189014e33ec0148ba9083215242e983c281a3103422b8de907161242065c0bd196a05445fa80a719f60254014853702ae3b1c0cb86f70cea385c6fa8f0707ee032c014853f2142340c0a2839b191233f407f8f38819715347a9832a817b05440538cfb02de00a40c18ca7017a050464440bd8a96) (q (ReplayFast.packedGroup 6 0x136059803718e6007467d8047000a33fc006844b00fa0fdc03986b3082633f436f851b191201346828cf5004e284414e407d803a33ec0cc801d009212dc13c8cfb001a000403e8cfd08ae398c015c02b019101f601b8c73008e02cc03986b304f2001467f844b079e1b7c28d85831912013467a81110c2212c2024c0b3006e31cc00e8cfb008e001467f8049191201f45fa807f010e33f47658084810f132c0cc84fc80ff00dc639801d19f6011c0028cff001a112c1fb80730d661d2c74e841319f901f6024821c809b000413f827b050233e46798d0701221c2a024c0b5000a33fc00e8cfb072600dc6398047001a068c04580f70f1a381c0248bf501de312402a804d19e90156025822b19b20754028404d84fe09ec1408cf919e6034468340499b1a1ae4075401d80aa322401b8c73001a01343c68df50dee007403e80b31c7e14dc02483f7000a33fc00080ef18924074246848f0592116c05d407d801a0154644804d006e31cc07b804907ee001467f844b0346022c5d48dbf1e7a033c06a8cf518922fd4025901d1a220d741648400809b12dc25c804c80ab01240a58bf51a0a100c67e84cb17c501365f18cfc8093007402a8ca7011e0124026807582962fd2026c00519fe003422581a3006e31cc000805f0072035403986b30d721d2c3a28aa70df209e40da80c908ae33f41cb90b90a2a109a024c00d006e31cc644804d17ea00e406a80730d661b6c28d8048809b10640028cff01fe312438d80f509fa1354026838b09190156006800519fe00dc63980f909da3c4c1be8bf50dd637d40a58c891e7201263c68cfd096e2f8a00ec03718e605bc0bd871b1891006621a841a801b340c0068cfd003200741168d00803b01fc68140199a06006400090b5006e31cc681804917ea00e406a80730d66385c03a800d19fa010c6248057003a32240cf8054803b340c03a80431892015c0468019003a13f40068cfd000a33fc2248397006e31cc0248bf50072035403986b30e960f6c3298e1700ca022c0008ba900aa067409f81a1194e33e40858d550a3a0c8c6838cab0b1600cc0e8869701f603f43b684bc80ab02340028cff0892019404580010eae09e403e80c919ea119c683805500a3399c679404980ea007400c800100fe010c62480b9013e01fc0218c491a02037403a80d300a201bc00e800519fe003467e839708920194045808708ce341c0568cf5027634144a0874f009102b614086050ab9021e04680dd00de001467f83970892019404580010a5a032427382791c9a1b543688dd90eb21d5437c842307b603a4238813b0aba33d2021c03718e605ec021407f8002006485a4075800201d422c8019010e123a03ac00519fe003467e8449072e006400e8cfb010e01d43b086b500fe0f6c03281b10116340428280dd0bea2fd40568e4d01a7067c10e40ad8bfe160c13c85e31a0e119c2fe408799f6001467f800d19fa112401b8c730a6e14fc68080dd0862027423b8bf50ec21d9436086f91e3e3124729816f029638fc644407f803a00640028cff001a33f4224874d0e9e1d8c03a85370a7e340406e843108ed01d60028cff000201046b78d0080831d640568f46803b003467e800519fe00dc0208c728033003467e800519fe00dc63983f70032137c00e8041896e132485c80e1191100661fb800519fe003467e83970892019401b8c730002106420e8d0117ea341406e803900e6009c03d86b30e960f6c14e851d19f2068442f801919e500760028cff001a33f422480650116000467d801d08b2107c5fa8d0501aa1b7c6ea8027053a1acc03a875704f2032200ec00d19f6001467f8d010862037467e8d05003a15943b187610e9e1d641eb8f47053a139c7f3401d804e0004303860119ea0d9c683400d800200242628041098a118c2994009898a118c29f8413092a354c41f84e4800b00dc6398005196a0024624817b001a010a004c005196a002467d803718e600040068d0101ba021c21f845d08be118467e8d0301a6341c1fc81a30a7606d40b781711ca637946538bf5003a0c6c36f807f02d61acc38384e70ede177c2924087801a34040028cb5001233ec01b8c73020a021c25b84c5099233f4644844307f23a74070cd8f0f19021e082800d1a02001465a803718e603840438cfd1afe30cc30f84e7082e329c7898bf4810f04145d4808717ea394c7448345021a150486a410d810e2fd47448e53020a001401b8a9718bd021e0068d01000a32d429e800d1a02110c0328105000a32d4049803718e600040648279010e329c2798a5b005e36f2043c087033a05c40aa4105800a32d40068d0101ba00dc6398d03034614ec7a080d3801233ec37b86f31c2e034c18d8bf5020a33f420b8c32820b002467d86f71c2e0c6c5fa874f1a0602f44e240e1801233ec1fb83f9186633f2006c005196a00040708413186613546ad4005806e31cc0048cfb008e000400284550a962b443db849319fa0fdc20f8d05020a341c00687fe820b024c66e400da1ee2fd2002c0931a02054c0028cfd08ba0524644800919f62fd418d8e17000734045fa80d900be00040068cf9035608d40018e7310be33ca002c00508860414086800919f6054c5fa831b0d661b6c70b80d900be000479c8d030a862a5c6238ca704f2021c0d286ce821b00dc63980f70009) (ReplayFast.packedGroup 6 0x346c2738ca702d6070c380402380323404006801307da00840018cfb000a33fc0008ba9086a02cc6244019800a33fc0018cfb003a2fd4203831b013a1acc35a85370e8a01047a38acf1a05004e0018cfb003a2fd4006800519fe115c2318d011a06101c18d809d09fa1acc28a851e800700341cd8003096e0fb47ed800b196a052400684631a0600745fa84b717c6340406c8d07087e00dc6398039000a33fc0458c89035a004c67a82811bf5004e00684631a0632240d6801d17ea036468380c700be002c65a800519fe022c01b8c7300261acc70b86db142e04d467c830f1c39004e00e8bf501b200dc639803900e1000e006800b196a000c5688d008007341400e8bf5001a102c27e800309963222001c01d17ea3414205803718e600e406c80730d661b6c70b8469004e00340058cb520b606b46818463000500360058cb50292002c65a8153191233f40028cff006e31cc5fa8039001a075c01190b8801b2fd40068c8919fa12dc25c8d03038200dc6398039000a33fc67e83970892004c68080d900e61acc3a284248027002c65a85431ebd003601b8c73191203dc0028cff19fa11240058cb5001a340400c8cfb003a2fd476580131a06151c01584b71ebd00ae0238e9d00471d443aa8d8d0d7a20c482d401d8016054c65a4019991200346808cfd001632d400c8c49014e001467f800b196a10642a580f3038200ea00ccc89001a34040058cb517521c6c0c781530832152c309848c801b001467f800b196a10cc2188c4919f6015c76d8ecd02de329c00680d9014d00360d28469006e31cc0028cff19fa1124032800b196a022c0a98bf5065600e40398023017e1aca005c03718e6000400681a30032340402180dd0a7631240058cfb0e1a05bc0da86f71bea007467e80750195007600c8d01001633ec015801d000a33fc1cd80b6805700ac030804c8057003400c8d010a7603740028cff0896068c045803718e600ac0be8dd88057002c67d801d00563224024807500aa341c140805119e901d600c8cfd00ea052c1954075800a33fc1cb8e170e9e006468080dd006e31cc844807d209e2fd202ac39b09963f6a024c019008631240058cfb00ae02340068d010a7603740d18513000a33fc01b8c7300021bdc3b181b50376361c0b78171055202946538cf504b6098c0858f7904ea3be427b402b80320034680853b01ba068c01b8c73005633d40288d07009237d437b8f40809300dc63980f7001633ec00e80490019014600c80431892002c67d8057050e0142015c03718e603dc0058cfb003a003400c8d010a7603740028cff0896068c04582b31a0e00ac23d87631bea01263c68f39096e22d467e402b803207d2005c019008631240068d010a76001467f844b034610c404e8bf50016037423b87650df202c40da401d801a0064680853b000a33fc0158cfd003a33ec04e841717e900ae1fb802b003a33ea015c00519fe0e5c00680191a0214ec06e844b0862027423b8bf50ec601f43a79088803b0fdc00c804318920034680853b01ba068c000841d00f61bdc04f81b4803300340d1800519fe00dc639801d19f6011c015801907ee107c2098bf519fa03540398e1705810066015801d19f600340d1800519fe00dc63980190092312406784351e3e02b436186bf0a2a37d4553878d009b017c03a8c88809300ac00e800d0346001467f803718e6012467e8085058201346fa80871d950126024802b000a33fc00e8cfb072600dc6398047001a112c0d1808b00022ea403f84b70996003c6448d8d00c203dc36886a31e7a035467a805517e90136015803718e6007467d8047001a068c0028cff010a0b043a78e170171006602480190056001467f801d19f60e4c01b8c73008e003422581a3011e312405a8cfd010a0b04026874f1c2e1d6421183b5017301cc85c807d17e902d60028cff089600dc6398001175201fc25b84cb191204e429b8d5a811f0e4c21a8f1f2012108a03fce63004200bc22b808f1e6a01fa059c457011e3cec6ad408f908e02a203fc5490cfa125434484e4809b00ac0028cff001a112c0d1808b00ca021472640498032001467f801d19f60e4c006803718e6329c276837d0dd61bc46fa875d1a3610d41da8c491e262fd40a58e531d12322483780f310a5006601b8c73003a33ec023800d000a33fc00c8ca701f205c42768049023d006600e8cfb001a068c0028cff006e31cc5d4804d0a6e02b4624801901aa036c5fa8cf500960d742a4826700fd006602680191912052c04740ad886a34a2047c537005600dc639801d19f6011c0028cff001a112c0d1851301162fd402f81550d9e05bc70b8f7900e611b427b8ecb0956398a00cc04d0a6e00ac01b8c73003a33ec023800519fe003422581a30116000407b8dd3003236fc0b78c49096e12e467e8f931cc50136026848c810f052c05e80e2810b007467d800519fe0034225803718e603545fa814b1912341407b83fb002501fe0c58e14809b0134015803718e6007467d8047000a33fc006844b0346022c5fa80d51bf5013600e800d000a33fc026845b08ae01fc624814b01fd01fe67e8cfb000a33fc225803718e6052c7448c8915723cdc07b80131a0a1694095404d8002123a024cd8906f900ae0268bf50092107c00084b700fa33f4731827908ae00aa03ec0bd0019)))) (q (q (ReplayFast.packedGroup 6 0x3f240af84f102c63d140f5864b0cd60dac3d487b10e421d0c7d0812f1fc5059e79480e882c722c4016815f09e23f247a281eb040223dc4998e0f1a12180c7e6415f805a13c40af87a90e42058c7a281eb1f4242ea0b1c4f11e8a07ac7d0897b130a069c3b4415f916235a4278415d8c522b24311894682ab072c2a641338b1e0002003c00704dd02f605e84be823f3e8471889c6809f013c0e64111835a0442074cf831d26114c1a982db0e861c9c357837106e63e846cd80db034604ca061c9c1165900364c38029005a2a4c4bf805b068a03a45478155023e2a4403987af0d5a1ea4399872100d2003454688191f9e2a1c511902f1b2a07ac08b8c110472090c19c815720422baa02dc15500b6057454580e9151e248c54890d1018505760aa811f152201cc3d48721144600b40ae8f44823f016c0aa400d82aa003402d8a90801b003454585a902aa01cc3d48721005a25fc7188a22801b2a4c0aa80e9151e002c548815f001a29b2005c5df0b561544187807300163d940268e2b093a1ebc13e87890d5a386c2c88fdf0886037c08f415f8aa203a454785df02bd05565398155151a014c53680e9151e2a4c23785b30f8a1e420aecfef12fd05560298a6d01d22a3c0ae8a9102c62a2c17e815512461aec061415581d22a3c0b18a8b00a629b40ae8a910b7a27643258a7308de42ac15182fd1aea07ac1328a930cd21e9c6b581550a2608cc83e41638186057454880e913b22a3c0298a6d0b7a172a0afc77914e505766b2802882ab1f146db40e9805205542be8a6d09c22a4400c8a8b01d22a3417e8ede82ab00645458923005a25fc0f78149152203a45468ccd13b23e8c39287811ffe13745364149805a2a2c0748a8d0b5a0e52074c02d0052050c41f8a91005200645458a6d0b7625fc10180290d1e0b241d240238292008c03987a90e423d140f58e31147603a42ab86410cbe140417b8a3d05b218f425590928293008c03987a90e423d140f58e3101d200a428682f7003228bc52986251d323aba09cc64500a9008e014802d0032176c7a285570c82197c31485d3221a0c4421680231c92151208ac0131e8902b604d8a4e807f00fc487409b875a25d201fc02d146e375c51c85bf12e1004e03481eb015a1c5c3ca8051221a17fc12580130472095412b82a7055e04e401f820702920c4201fc01f03d602b43df8069022a0e2433487a90e420bdc17d862705be060401f809a8273007c88681eb015a1e5403486090bba3f8460a81390292081a09cc0ad0f2a01a408a83890cd21ea43908e31144e3f7c515409b80d2007c08a83890cd21ebc3c481f9061e181421e809b0d861afc70d82110b260a6c7f08aa1103e2af409c8d6c802701a468981eb00d202b438b879500a20f5438985dd0292182c15380128293174c1d54013803e44340f580ad0f7e01a41878207022a0e2433487a90e4238c417b82df04821c4439c8a2b157a004c6b640ad85aa1eac05682f6818b03142e14147818a15720a2c0c51bb104fe0628fd4827703141d14139818a2fca09bc0c5142d04060628100826b031485e4133818a1a62095c0c51dc5047e0628e84822303146df410d818a379a085c0c50d45041606286d481ff031436840fd818a393207dc0c50d9d03de06286d2802f031400b40f5818a1a7a079c0c50f4503be062821681d7031438c40e98aae3e547f085570c82197c1ef859d1de6174c88688e481c7438c0a640e19b4a03661db83f481ab16dc79840d38f3e1d02068c0d108a611146af40d19aba111c6b040bd874e02f2067c6511c81031606280cf0f5201cc06887f70a1a1fe2068c0cf0f5235a406240cf805a1ccc06788071eae1fb2067c7330a1a1f9c7ab8802819b197c3218107075200ca065c7311c85031e270802880ff17540b2807f006207a40a340c580521384428850d1085030e016897e818300b44ca40bf8bba144c0d882a318f202de1a282330ac604c2049c5b7016d024604880930182030c40740bd85ee12fa05dcb990cf902e66ca8da111fd02de01684be816b00b44d540b3868a4352058c3111e8902b631280690cd1029e16a80a58b523e8204fc64b1fed02662db8608811f0bbc5be408b8baa07da043c3f7025502161a98f6a80ff157c062407d8cae04ca03dc7150e2608e46b14077869e05e203ac5a91f9901c62788dd700e2016e02d802880e322c400f8f45040201c4039c0690cd901c602f8fc90f521ebc39086ad040a01a451c8a1f121e0ab45a3804d0bba3f84519405f8716006445740578e661b8202ac6690f521ebc38a86ad00a3358c60f8b46809b177c2d88df280932b745e34047971a010e5ea83fd179d01060668099183900ee1038f44807331e40984037803200a2015c88505f5008e831857a803b193477f40198d1e3d143208c6b04da31d2009c1af06b5003e198819701ce1532006c4dd0051002e32387850b2500260188021041500161a7849c80070d4c77f4001800200745fa800d000a33fc209840f1a0233ec18d86b30e8a2402000c01d17ea000c67d81990012340c000803718e600745fa8039001a28740074009800213140064001801a000400c8d010026002c0048d028027000c67d801d03322fd2005c03718e600745fa803900ee001467f844b0046003400983ed005e000c67d8393001632d435987450846) (q (ReplayFast.packedGroup 6 0x2f6c0bd8bd4808703b429f82bc808300f4010841721c219dc01a862d0b8d00f60108081007a00d400486770ce2186401080ed0c8218b4315863f178e2b7471d85a0807b010c01a80210c5a18ac0238041099e00f403385a2807b00f401f8035001219c433b861d0c8218fc56e8bdd17762f6c5e7860502b1011e01a800900420fdc20e841717962f545dc8bd7173e2f4c5e880d10c060a0403081ad01be043421d81471725010e01083cf099e010420e803500122f245ce8bc517862f1c5de8bb7050206b406f813a80830084338863f09ca054c2a64035806a00a201ec0210c8237f201ac0210c8201045e18035007e2f1c20283ff177a37f45df4035978e0fdc0048bb700822f0c06f803d0a6e0084320863f0c0e105c20e8bbf177a110c36b847d00021d8c113874f17460f5c2b68583006a2dda020c021083e116c01080ed092200f6320863f007a121401f8bc707862ef42f78086804301040108043090a00a2021cb850c820f0c01f8bbd08122f1a020c021007b00248824021978e2e1401080530c8200fc0a8840b02f100d6316867700d204f482c402792ba16dc4b040218042002411b402180422e145de805d178e009c5df8403083200fa013c6411bd100860108009176e2e145e48bc70dd21024359803f0e961ffc2098bbe8043002411a845b053e008404680e70191008614f81db004e0ebc00486410cf219c433b8643007a010c10585c500b200d45db8b85171e2ec405d8021049e06040204043801219e433b85c504e500f602182230b062f1c0048bb7170a2efc5e0803d01ad010e320863f04422f1c5c78bc1086a365a013c0090c8218fc11a859d178e104c56e40098252014c01f80270086002414a8bc7008e11945d68049170e1e3c0a840498012011c23280490c22428a024cbc300a604a4004804708ca2eb45e38171007d011e0238bc70012014c320862d0c5618fc2d38add0c2205fc00480530c8218fc5e38add0c2200fc1ff8bc2808f010c023400980860024023c22917090026023805302521904338863f0cee002417f80488013011c0048053007e190431f8bc715ba1fec164814d0b762562023cfbf0cee18b409480531866171a021c64100a60f0c0948043186601bc01f863f09ca14dc025806d008e102c0a88bcc8097014c0948043186619c433b8efd05fd011e5ec8bdb013a2f3a021c053007e19041e1802180de05cc021400980a600fc09486410c5a18ac321824b0042002411583c9044a3f741f880468043092c0298129012a0394025812f1cc600840ba80a916fd05d60298129025e398c0108be3007e05d420480a9172d05d60548b90825f012c029803f025e4074023c04702e705cc3b58b8882e70fec2018b86825f2e5c5c9840316fd012e5c7804b015103965e18095025e092c029803f1d121fd40728053025237b445080211d2a014c09486710c7e0faa097c0530c822e5409783c3172104be029803f080a2e5a04ac1730496014c01f864102ee05f40ba83c3012a05440978b8682a310242028b8a812b19040298129012a092c0b9817702fa05d40bf83c3051e00fc316862b0cf218fc1148bbd010e02bc7ee80ab02a20f9c1cf417f807e19045e8840521f105d6029803f0c8218b4315863f02fe05d45e58409171208a42d3808682fb05dc0be8bd502ff0a3c013878e82fb014c01f86410cf218fc5ed83c3179e101c0578b8d048e02aa0bbc053007e05dc20183fd02ea2f3a0bbc177178d05ee1fc90fa82ef014c01f864107f60ffc0bb817987862f320bbc053007e0fec1e7809502521904316862b0cf218fc3218175170e2e9411484e502a2152c2d38bab1736066c5d0858902f61bfa0bac05321dd05ce0298641078605cc02981290c5a19dc0bb8175186617320bbc053007e0ff412586410cf218fc05780ab02ee09441238b8082ef19e41238b8282eb2e9c1288bb482e72e941288bb282e310145de4027804e2f1a0b6c4d1007d04be2058bcc82531354014407d87c207f47bf407186a61cac39f87bd1b3601f41b88e931f060a2c06d85210289017e156909c807f031c01488b100be135c00d88b100be01c426b80730f621d0c6eb8fc900d200b4094803f132625ec2a78bed1e4e3f8c53b83710bba144c47b81b1054631e405b8988807f13a4458805f1bae01c47e484d700e61ea486881290e661c84034816d007e247c0978d9f000a05a42af82390bba0f020b6c4d70dda0d1403480730f521ccc3908a2d02d33ea40d88114825322c402f807109ae01a40168fc91bae05a40b688bb10f6228c44b800b1b3e001409488b682db00b428889851bae05ae034830882d322c402f807109ae01cc3d88dd71f9200b401f81690a2205ac47b89330b02247a0b5d0d1130905a643890d110f501c602f898f00e2220a0b1c01b005104be0168dd711621f5c47b8933126200fc48f8645018901c6458805f005201c403987a71ad61ea4034802d0ba2070c4968345059215ac2748dd7145a1ccc390877d025e0454376415f8a1a0032097c0e112f6153c0bc856e822b0d3c181407180e61ea4034802d1bae188c34e405f916215a4016805f061e057c08a8fc9071601c408a8fc9003222ca08ac0730f5e1ab43d4871500d204547a281eb00a204ba0afc05f061e15a4038802d206223da097c01f12f5017e02f802d1162) (ReplayFast.packedGroup 6 0x3b441b88da701b60a940a2405192ce188c481404f807e0054003800d07720f0c2868a8306c6087c69040479ad20d4c3d387b11ad61ca43a180e91f063a4c04f901506e617a42f581ad0556051200ac007005a0054024888e802b28d40b780150fe225b44df83531ad21adc6ff8b6d0f521e9c3d885130346114c3998d6b0e86405406d8281028a2c6428c89b30022321c8568978802b00543d387b11ad61ca44f587a5004b0094719804505b6192c18c87431f0a10541a98dff193e03a480a8d9b08a60a040d1858d041e036c07d810117e101060168350802b36ac4044007807a005401487d9067e1a4c0de8c1309aa01ac00382470526055432e879b024e048408e4015802a02ac0f58e330206223a01ecacd005100862808010802b00a400480150042040c4b6864b007e26f47be87af0d5a16f401e81c9155e266c237860d05460e3201ec01502062202010c009002a040c01485d1155e2202008c0c70021007616d83530e45004659e8041010e2c3402c801100a20084125804f153228341a9807b1c6e011c5b285b5007e00b44da803d003a2d84032c2a30095011e5868051010e0044010824b00b201040278a0d14be0b8454c8353207608e47c68332807b01640208b0d010e0044010824b009e014454c853914190086028802114be40c401e4021807a014403280212062011a032c051010e40c454c403d80a2010402c804f12a500861a78b0d0c8a010402c8021205e367c7e881eb011100860088051004240c45064021807a0194586834f05ba014402085ff20622154010406580a225548188b64807b0d3c16e8051161a00440208583207608e481c8da30e6e1ccc0f587c30e7e3d1478a8abd1c8641544a98a0d08a6068c09f803c80a300240208b0d010e1744322805900523c944718051124a1f7448b88fd018a2ca44aa40518012014402c8041161a021c00885d10052238c032896b05c2260479285ff165226dc76e80631c5501960288b0d010e0104014868f0ba219147bb81ef1f6616ec03e803f02862a6a028cb0d0022010402c80290ba2238c4e68fad12ed004658680730f621d0c3d38d6b0f5e1e243d4873300d20c3c32280410bfe021c02c816f00ca020449287dd122e3ea472180051e2a068c14080db08a6014407e892f1bbe00440ec816120d90206586807300ca0164020804f00f6174401485bf11c618a203dc7a90e4201042ff8087153200b452f89b51c620b740314065801201640208f25005101461a79039066e189c17282e302c21bbc6f5877501de03fc2f680650b29011e01689b4808300b402089b9010e2a74586804700e61ea4530872105ba0bdc0318b3c808f021c0208a9d141e01445b38b0d167a192c01689b910b2298406282828083021c8478b0d012a01040238f77167a38dc3d38d6b0f6201ec0f681670102241c3ee89171c6e1ec43a187a71ad61ea43998f2f1b3e3ea478a8e43000a06a414380db08a624ba040cb0d167a01040238e370f521ccc3908059068a05a4040404780822c3459e8e370f621d0c3d48733008e00b40438059130202741a285d5016225ac7cb89768163025459e802d010e2604586800b12ee26dc00280a984421774863409d810e00b44c08b0d1c6e1ec43a188fd055a390c4bb4095967a014401689b5010e2a640208b0d14be010e1a780431b3d01065868051010e01a42db8a99141a2cf432583530082254c046c0d31fc50106586806900a216dc506802d136a021c54c8b3d06a60b6c125804114bd01ee58680511c1e3cc450680730f521c847188a5e808f07ac028802d161a2cf4322807b008e02344da89a5208a265a046cf311591011e586864500d216dc50689b506a6011c7d0407b961a01440168087153203544c04051810e41f45858f4503d62c3403d8051167a0234156801307c22732046cb0d2062241c034902f122d0146818802d12d623f403980690f521ebc38a86ad0b52014203dcb3d161a00b403d8113137101ee1a98b0d0c9640c4016808d00ea23f47f180031e8a1cfc2ee81eb00f502365869031005a0ab447e80a71e8a1efc0f58f830c06383a043c059067e00a452c84a0810328f42868a4a80df3d14058861503f2048a027c559009d01b62ee85df01c5019e1dc803e80c71ec43a187a90e66415472183d1207101860b5826480bb036c0754059917e2bc428888ce80af2b9c64e90c10abe197c06683290b9a050412c838280930c3c13288ab00920c3c13288ec80930c3c132864b009200b402b86690f4e1ec46b580e91101015e355804906a635a420a8dff1f0a1e9c30182810346114c06d87290bda1cec3ba81050256018c1894049861e0124016830f04ca137c01f85b5015607ac70788808097174473c404984ca2382023c71f0e4235ac39f8aa90d05010e3228d711b6640bc7e885e7008a09340f940418b62191401a8a9f007a1e1c0e78e74807b286415c872b0bba015a01ac5b1006a1e1c50c82b90e5a180c6d840359cea1cf439b86030f862af2010c035003b00741b88587004100d632282a3006a09ec01e82b91622042422980db034603aa01ec20d0b0e08bc0f58f7e806b39d46d1873503d61cb47f5822e80431d043968a18801300240a58020801300f401a8021001219c433b80410c32010c02980351f7e002433b86710c32190431f803f15ba))) (q (q (ReplayFast.packedGroup 6 0x1e9c6b587af0d5a1ea43998069005a01fc32f8503002200a452c880b001a025479881eb00c6157c1d9809b00f22adc028808a813701cc3d786ad054602a47ba4079868a00246088233036601e204ac00100c201cc0148a59001a140c008802d0f621d0c3d38d6b136225d472180051e2a02fc82a407f80c2000403f808194b200a203fc00100c20d1403987a90e661c84034800d00fe29445aa8169016901fe030802d00020d1403987a900a600a4405850300221ec43a187a71ad61ebc35687330efa01a476f8ceb087207ac031860d0546175413b82b70466028403cc2430a2d018e25f8a53004e2d62030c0ab03d600b40304053805a0004014868f0012014c0f5806180d2056a029c001015600ee1a285d9010200a200bc9951c6228ea000c001001f058c0814001800200ec00780691eee01fa007c0010076003c868902303de0e9c717400f807601fa000c0011242057c000c03b00fe003c03987b10e861ebc3568069007600044b0801705620dd406e860c802f00ec016800f00e61ea439987b10e86000448e82dd012a1c846ca805300d21df40318f3103e207b43f1896101ea1ebc356809b014e00ec016806100e61ea4390891d1b2a014c3f180691e6207c40f6877d00c6005c727810b1bd61ccc0b78d8b067205842808078814f3dd409b860c8137024c3f182dd002e393c11f8332812b0d341b9819d0669024e154834a80c7154c2b784b300f1014e08c8078800300ec00780691e6201cc3d887430f4e35ac3d4873300c2009c48d800b123200040548df2800300ec030800f00d201cc3d487330f4e35ac3d887431e62009c48d800b1232191400080a90d01000601d8061001e01a403987a90e661e9c6b587b10e863cc4013891b0016246400080a90939000601d8061001e01a403987a90e661e9c6b587b10e863cc4013891b05520ac4005891904421ebc356830f06aa19fc04c844501e60002013c16f069e36cc6cf8e191e2a390c07c8f0b0dde393c6c5400f807615a402985b7004e246c007890880a7014c01d807f103a3cc40f6866917ce3f443d487a70f62036c39087331ad602e417a83011e4e35c40d184530502018c47f87d31c49018e0b3800f1235014e322864b121500ee03080290ba2238c029807300d2025401d86230126018c83d809a80c71c842ff82dd1c62018c180409381262482029c569000f014c00340958ad21ea403980070052050c039833a812715a428681488077024c4be8973134600ec0708edf1652267201dc34f090a00ec03485ad0506259a049d08102be024c3a087ab0a1a01cc4ba800f12d1024e04a8093062d02562b48007012a14344ba409580ca390a049c5ff00d201cc3d487a70a1a1df46b5809b0fd60d3c78a8e43000a3ea401d845305560a940d1848501ee00fc3ba8fd30bd901fe030809300fe01cc3d88743005a12fc04a850d1362003404d8a1311f5025647c897d12e6284c4d1407f81260d8c01684bf00fe02540968d26813f137c00340959306000c4b74061805a0182046c28101d501fe4f9864b0cd21ea42b4802d012901e64a789b121a22d62030c06110f900ee53b8f9d1e4d00ce0b2807f0065003e7c583530e6a1efc007893f1b6e13ac008400f86d60d4c39a87410f7e24fc86b83731b6e2af40ab82390362144c2ee84f90e2600a431b8049036e1724339867b001d000e03c8b1d00f20d4c325803b0d06000c5f687bf055a28040169031014e23d201dc64b0bba00ec30186690f4e1ec46b58167005a41e201dc64b202a3c043a085130f563b1481586690b6e2804828803a80f3192c0c98349011a16dc0168fed0cd22f9c18087a90f4e06c41a2877d0e661ca40e280791c1902363d281930692192c818808d0601027616d8e370f4e35ac3d88e0f02ce018c5324095802214040ae408983861a4c1a1408781963cba042c0230185002600480b281030024610407d8012053a03dc0091e4901ae004907480b3002482040518012041a027c0091b2500e6004867c804b002431e4007805a013c01f80150b76001c012811700d6014401c807c80a300a429b826502de16ec71b87a70f6235ac3a1805100f64054791808506a63e0c14088fb0fd60dcc22982ab03460512028c0290a6e09940b785bb0a1a014420a808508a60162035c007002a00fc02780250496045c2dd806b0c8a38dc3d487a70efa1c8439987290102368406c8edf1c1a41e2040c5bb010225a44f882f90c4e2d7a035c015009e00fc01c8081141100e601f85bb0c9619a43d487211b421fba012c009005209940e185bb00d602cc62f8cdb02ae028c043864b0cd21ea43d387b10e6635ac3948991007214344b98025149100e6004826500523c9452b85bb0c9619a43d38d6b0f6202147c180890a26177401c40898c52059c59c408784ca0d142dd808112d2282471b87a90e421ccc08a89c8810309941a285bb0cda14344fe87a912ce1c843998169138d01ae2dd806b00fb01ec028c5bb0a1a01447b9407b920a25a2035c5bb0c9619a43d487a70f621df439987290e8601ac1db8edf16be15d4313850d0f8a02b41b883151072359a035c5bb0c9619a43d887430f4e35ac3d487330efa01ac1dc8edf0aea01ec47c8e2112e501ee31180e9128901ae4ca8623126901661a9864b0cd21ec43a187a70e5235ac01288f90fca) (ReplayFast.packedGroup 6 0x4c286801080bb001c02dc50d001d0166286802680af143401540558a1a0082029c02d009d000e01f80030001014600e804f8a1a0092026c3530e7e01c41b9402f80461434017400b85ba0b6c0054049804a011e0f78026800300040874043800201b2020c00106d100fe000814c807b00041f94039800202ba01ac001012d00ce00088c880630004406402f80022a42015c00113f5009e0008942804b00044d0402380022a02010c001164d007e0008840803b00044d740178002281a00ac0011299004e0008b2a802300045ad400f8002291a005c00113a1001e0008a54800b00045ab40038b5e00fa000c003206200a40198007000a01cc3d4872109be00fc001834514b21ccc034802b00020f0c69783b5164229ec0b48a40800b000c818800f00022d3c427801500222a2c00585ff104601a43228003049612740f38be71fa2114c0d18004802300f4001400f800600f4000800320622d3c125802b151600a42be8b4b0016280c16d8353013a00d4527400b80022d2c545806900022d3c0158043149d000e014800f0006007c0d3888b001e3d140f58e330055000e013800f0056007471b87a90e42029400180210016009c00e8e370f521c8400784a9005600b400885130072005c0098f4503d6009200bc031005e0d62009c00f003200e4013801d0ab212a4886802b0002016453a8f4501e2004c02189148023002c013801d1c6e1ea4390800f0ab212a48868003003200ac7938d6d0bba41447a2820703d60bec08d8011002e224402c88dc802f35b42ee8f4503d641443228f65002e21bc02a8886802f1564254910d00b20212008c4ad0a4e059404782908017009c00e800f000600ac25b80410016005c0118501002200e42898f651e8a004c00089270086246200bc0410006009c00e8e370f521c84322800f00563d140f580171e8a07ac02a830a80170104013801d0006143c322800f008e3d14437800b110d011e01580030a1e003c7a2801311b10106007801911ae009c00e800f0082003c2d4800f096e008c001849b004e00742e98559003200ac8178501002200e42898d6d0976299c0418132808338dc3d48721003200b47a281eb017900760078027003200ac0348f4503d6010400e811313be0f8c4e7401d925224243ef8d0900ea1eec00e900308a60a040d6805c808301040078027000600ac1188f4503d601a4287850d1112074c4524041801e3d140f58069004e000c00c802b009e00e4289850d023e087c3dc4027801e00ac0138f4503d6010471989d28083010400780271e8a07ac0158e310e4e1ec4335866d0c9216f40b64041801e009c7a281eb005600647198a1a804f000c2868a49001e01cc3d48721040a00aa001c00f005a009c00180730f521c842d4903e8007009c007801916b2282403788cb034e000c02d40278056003c013800d034e00b400d8f4503d638b40124027801e0064013800f00563d140f58e330d0a2722013c00f1e8a07ac015864500d240bc489805514a5003e0158001004e252c5a7884f00822a2c0078a03009205bc0148537008d003e013800111a601cc3d887430f4e35ac3d487330e4201a4013800100822a2c0158b4f005a003c05640418052006c02040278052009c04f404180662b6401440278052006c02080270002269a013c02b0066009c03987a90e421ec43a187a71ad61ccc034800e8083000456f403380022aaa015c219005a1fbc014802d005612fc0199031008223ec2e981a700b60ab402680b51e3607ac09c806912d2000c314404180820082027d03100dd010602085dd0066156460a85d31daa3d1438990310c2a078c12c84a6808300cc3588039895204c40fc8f44806700b400083508057000401480190081009e00087a4804b3e84718802a802f3e8471888fe801f009c718400b83d60152002c0db011900062b48007002e143402980010baa0244332800f000a005c03987a90e4200cc522800b0a1e290c44c8345004a0b6417382ed05de25cc28082f90022045c045807c804b143c44c8021148a002c521855f0cbe009400083450baa024403987a71ad601a433284ad007212ac34a804f2042014450580570bba31e40db8dbb048621da02bc0011be60a8c456823280a31b8c7f984fa809f157c32f802509ea1b8c3978e3480672924002c0010baa00140278028800b005c02980730f521c84000800511963f142868029068a00242ea8091052e070c4d18d95022e20b40ca8cdb0766028c0194005802e143402980010baa024400b80730f4e35ac3d786ad0f521ccc3908069005214040088005130e29fc1a2800b14fa197c2af80571822014411c8243048a3c5c2ee86e3085a10ac0e3806112fa3654711833880c30b9c092405783d638c44be82e703f6082403540518a26000404d8232800b00042ea80730f621d0c3d38d6b0f521ccc3be80691e2a4154721800500ee144c0d882a30bba15c463c81eb016e02aa00bc0170bba018200bc05100a62be457e800b15ee000451d80730f521ccc63c90e50472005c73a80c0802f00042ea805100a62be451d8afd00162bdc41a80730f521c841a3834f001a0204055805703d6005a030c00100a2014c57c8a3b15fa20bc03987a71ad61ebc35680690496001424e8f17013237cc13f81af026901460008061068a014c03987b10e86)) (q (ReplayFast.packedGroup 4 0x1741f081eb03de3d14000400780060102002c06902de000c005805d0062004c0028011001a005c0148537000e0d1400c801505460ac400f82390039007e81c8da30e6a1ccc022872d0e7e29a46e99054803b175415b804313c5005639e81ff1fb208e41de803e800f00540e982ad1aee001a009c00300aa000c034805d0026015c01182f300921944286802700420dbc02f80010472174c0214013804600c4001805d00d2002c02a8057068a05bc01485070a1a004c00f8019022e04640e1906f038a055c395873f0f7a013404380cf14d2024c74982b10bca044200cc6510496365438f8d6b0e52384c8168e0c800f00040f581ff0ba600aa001c0290072000c00a803b0065000e01c8011005a007400c80010d1e00bc01b81ef000e37141f082a30ba20e9473c8002807300b4027802f006e00e4392871f0f0235ac709805b00320004286803300f6004c01381ef0ae6174403b403980b600cc00c80011c6207bc03d8058806f00bc0168033007a007401d8015006e0e2c01c40378022001c01b800103de0f840328028807b014c019803b008e00dc000803d00520eec033804b05460f840074047875e07ac7f880010776011a034c02d00a10126286801280471434011402b9e3600fa010c0210046009402481d30055018e286801480c3) (ReplayFast.packedGroup 2 0xc70066000419f802900360222000c03300c200b4000800d00c6017400180090d2a01441a2802f000e00141a7800a801b00bc0008003000e0014012800f004e0d3c1a280090d2a002e00581b1038a1ef4816803f09aa00d4864864f1d71002e1a78f8910ae055c08b906e800300bc00382ad00d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25043 : (runProg 6 (evenMask 217) (s25043,get4 s25043 0) p25043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h79 h84 h92 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4372 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z903 84),(R Z5466 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1825,(R (R Z6842 u28 28) u92 92),Z1825,Z1825⟩,Z2884⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4946,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u7 Z1139 7),(R Z5606 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2062,Z7196,Z2062,Z2062⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z402 1),Z5209,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1322,(R Z5722 u102 102),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z7592 u28 28) u92 92),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3500⟩,⟨⟨(R u46 Z670 46),Z5344,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1652,Z5974,Z1652,Z1652⟩,(R Z2612 u116 116),Z3780⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R (R Z5510 u93 93) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1867 u116 116),Z6895,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2930 u116 116)⟩,⟨⟨Z287,(R (R Z4978 u93 93) u127 127),Z287,Z287⟩,⟨(R u71 Z1175 71),(R Z5646 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z7298,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3322⟩,⟨⟨(R u76 Z467 76),(R Z5236 u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1384,(R (R Z5742 u102 102) u127 127),Z1384,Z1384⟩,⟨Z2418,(R (R Z7733 u28 28) u92 92),Z2418,Z2418⟩,Z3564⟩,⟨⟨(R u7 Z713 7),(R Z5371 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z6318,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2660 u116 116),Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4545 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u53 53),(R (R Z5536 u93 93) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),(R Z6944 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z325 71),(R Z5005 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1215 84),(R Z5669 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2216 108),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3373⟩,⟨⟨(R u76 Z573 76),(R Z5265 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1544 126),(R Z5769 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2486 108),(R (R Z7762 u28 28) u92 92),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3616⟩,⟨⟨(R u76 Z796 76),Z5409,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1754,(R (R Z6546 u28 28) u92 92),Z1754,Z1754⟩,(R u117 Z2757 117),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4688,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R Z5563 u93 93),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z7007 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z361 71),Z5036,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5696,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7520 u116 116),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3427⟩,⟨⟨Z621,(R Z5311 u127 127),Z621,Z621⟩,⟨(R (R Z1600 u79 79) u93 93),Z5817,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u121 Z2547 121),Z7831,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R u65 Z847 65),Z5441,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,Z6725,Z1797,Z1797⟩,Z2831,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4384 u93 93) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R (R Z5472 u106 106) u127 127),Z907,Z907⟩,⟨Z1834,Z6848,Z1834,Z1834⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4955 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5610 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2075,(R (R Z7217 u28 28) u92 92),Z2075,Z2075⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z422 65),Z5219,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1338 u92 92),(R Z5727 u102 102),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7634,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3506⟩,⟨⟨Z684,Z5355,Z684,Z684⟩,⟨Z1656,Z6002,Z1656,Z1656⟩,Z2623,Z3789⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4474 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),(R Z5519 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1909 117),Z6911,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z296 u102 102),Z4983,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1191,(R Z5655 u102 102),Z1191,Z1191⟩,⟨(R u121 Z2125 121),Z7344,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3328⟩,⟨⟨(R u76 Z478 76),Z5244,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1390 u92 92),(R (R Z5751 u102 102) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2429,(R (R Z7741 u28 28) u92 92),Z2429,Z2429⟩,Z3572⟩,⟨⟨(R u7 Z720 7),(R Z5376 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z6410 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2664 u116 116),Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4560 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u93 93),(R (R (R Z5541 u93 93) u102 102) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),(R (R Z6961 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5010 u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1221 84),Z5673,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2222 108),Z7456,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3380⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5270 u106 106),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1554,(R Z5774 u106 106),Z1554,Z1554⟩,⟨(R u108 Z2497 108),Z7771,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3632⟩,⟨⟨Z800,(R (R Z5421 u93 93) u106 106),Z800,Z800⟩,⟨(R Z1762 u106 106),(R (R Z6566 u28 28) u92 92),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R u117 Z2767 117) u125 125),(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R (R Z5586 u93 93) u127 127),Z1118,Z1118⟩,⟨Z2030,Z7024,Z2030,Z2030⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z5044,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),Z5705,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2296 46),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3443⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5317 u106 106),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5830,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z2560,Z3708⟩,⟨⟨Z859,Z5449,Z859,Z859⟩,⟨Z1805,Z6766,Z1805,Z1805⟩,Z2842,(R Z4272 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4412 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z5487 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,Z6855,Z1848,Z1848⟩,Z2914⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4963,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5615 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u102 102),(R (R Z7251 u28 28) u92 92),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5224 u93 93) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5732 u102 102),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z7646 u28 28) u92 92),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3522⟩,⟨⟨Z695,Z5361,Z695,Z695⟩,⟨(R u1 Z1663 1),Z6070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2634,Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4514 u102 102) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5526 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1925,(R (R Z6922 u28 28) u92 92),Z1925,Z1925⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z304 7),(R Z4992 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1202,(R Z5660 u102 102),Z1202,Z1202⟩,⟨(R u46 Z2143 46),(R (R (R Z7360 u28 28) u92 92) u116 116),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3341⟩,⟨⟨Z493,Z5253,Z493,Z493⟩,⟨Z1464,(R Z5759 u106 106),Z1464,Z1464⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z7748 u28 28) u92 92),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3589⟩,⟨⟨Z758,(R (R Z5381 u106 106) u127 127),Z758,Z758⟩,⟨Z1717,(R (R Z6454 u28 28) u92 92),Z1717,Z1717⟩,Z2671,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4583 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R (R Z5546 u93 93) u106 106),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z6990 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z337 7),(R Z5014 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),Z5680,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2273 108),Z7476,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3386⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5284 u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1559,(R Z5780 u106 106),Z1559,Z1559⟩,⟨(R u57 Z2509 57),Z7782,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨Z811,(R Z5429 u93 93),Z811,Z811⟩,⟨Z1768,Z6634,Z1768,Z1768⟩,(R u126 (R u117 Z2800 117) 126),Z4116⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4925,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1125,(R Z5597 u127 127),Z1125,Z1125⟩,⟨Z2044,Z7076,Z2044,Z2044⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z369 71),Z5049,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u93 93),(R (R Z5709 u102 102) u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2334,Z7546,Z2334,Z2334⟩,Z3449⟩,⟨⟨Z653,(R Z5328 u93 93),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5854,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2582 u54 54) u58 58),Z3753⟩,⟨⟨Z884,(R (R Z5454 u102 102) u106 106),Z884,Z884⟩,⟨Z1815,Z6787,Z1815,Z1815⟩,(R u117 Z2854 117),Z4289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4432 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),(R Z5502 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1855 108),Z6871,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2926 u116 116)⟩,⟨⟨Z268,(R (R Z4968 u93 93) u102 102),Z268,Z268⟩,⟨(R u71 Z1169 71),Z5626,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z7259,Z2083,Z2083⟩,Z3318⟩,⟨⟨Z450,(R Z5230 u93 93),Z450,Z450⟩,⟨(R Z1365 u28 28),(R (R Z5737 u102 102) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R (R (R Z7695 u28 28) u92 92) u116 116),Z2404,Z2404⟩,Z3545⟩,⟨⟨(R Z703 u110 110),(R Z5366 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1680,(R (R Z6130 u28 28) u92 92),Z1680,Z1680⟩,Z2655,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4524 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5531 u93 93) u127 127),Z1023,Z1023⟩,⟨(R u46 Z1935 46),Z6937,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z317 7),Z5000,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),(R Z5664 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,Z7429,Z2207,Z2207⟩,Z3355⟩,⟨⟨Z519,(R Z5260 u102 102),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5765 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),(R (R Z7754 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3610⟩,⟨⟨Z782,Z5394,Z782,Z782⟩,⟨Z1726,Z6506,Z1726,Z1726⟩,Z2678,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5556 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z341 7),(R Z5019 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z5690,Z1235,Z1235⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z7491 u28 28) u92 92),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3415⟩,⟨⟨Z602,Z5298,Z602,Z602⟩,⟨Z1566,(R (R Z5787 u106 106) u127 127),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7794 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3663⟩,⟨⟨(R u1 Z828 1),(R Z5433 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,(R Z6666 u116 116),Z1787,Z1787⟩,(R u126 Z2813 126),(R Z4210 u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4932,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1129,(R Z5601 u102 102),Z1129,Z1129⟩,⟨Z2053,Z7173,Z2053,Z2053⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z392 1),(R Z5197 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5714 u102 102) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7588 u28 28) u92 92),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R u46 Z659 46),(R Z5334 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1635,Z5866,Z1635,Z1635⟩,(R Z2607 u116 116),Z3763⟩,⟨⟨(R u84 Z894 84),(R Z5461 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1819,Z6820,Z1819,Z1819⟩,(R u117 Z2863 117),(R Z4331 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4379 u93 93) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R Z5467 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1828,(R (R Z6843 u28 28) u92 92),Z1828,Z1828⟩,Z2885⟩,⟨⟨Z194,Z4947,Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R Z5607 u102 102) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,Z7197,Z2064,Z2064⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z5211 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R Z5723 u102 102),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z7594 u28 28) u92 92),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3501⟩,⟨⟨Z679,(R Z5351 u127 127),Z679,Z679⟩,⟨(R Z1653 u92 92),Z5982,(R Z1653 u92 92),(R Z1653 u92 92)⟩,Z2613,Z3783⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5511 u93 93) u106 106),Z969,Z969⟩,⟨Z1893,Z6902,Z1893,Z1893⟩,(R u57 Z2939 57)⟩,⟨⟨Z290,Z4979,Z290,Z290⟩,⟨Z1182,(R Z5652 u127 127),Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z7301,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3323⟩,⟨⟨(R u76 Z469 76),(R Z5237 u106 106),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1386,(R Z5744 u102 102),Z1386,Z1386⟩,⟨Z2423,(R (R Z7734 u28 28) u92 92),Z2423,Z2423⟩,Z3566⟩,⟨⟨(R u7 Z714 7),(R (R Z5372 u102 102) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R (R Z6362 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2661 u116 116),Z3841⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4547 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1053 117),(R (R Z5537 u93 93) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),Z6945,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z326 71),(R Z5006 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1217,(R Z5670 u106 106),Z1217,Z1217⟩,⟨(R u108 Z2217 108),(R (R Z7452 u28 28) u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3375⟩,⟨⟨(R u76 Z574 76),(R Z5266 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1545 126),(R Z5771 u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2487 108),(R (R (R Z7766 u28 28) u92 92) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3619⟩,⟨⟨(R u76 Z797 76),Z5415,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z6550 u28 28) u92 92),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u117 Z2758 117),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4692 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5572 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z7010,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z362 71),Z5037,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1253 57),(R Z5697 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z7524 u28 28) u92 92),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3428⟩,⟨⟨Z623,(R Z5313 u93 93),Z623,Z623⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5822 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u121 Z2548 121),Z3691⟩,⟨⟨(R u65 Z849 65),(R Z5443 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z6742,Z1799,Z1799⟩,Z2832,(R Z4249 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4396 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z915,(R Z5480 u127 127),Z915,Z915⟩,⟨Z1837,Z6849,Z1837,Z1837⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4956 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5611 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,(R Z7225 u116 116),Z2076,Z2076⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z424 65),(R Z5221 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R Z5729 u102 102),Z1339,Z1339⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7637,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3517⟩,⟨⟨Z686,Z5356,Z686,Z686⟩,⟨(R Z1657 u92 92),Z6010,(R Z1657 u92 92),(R Z1657 u92 92)⟩,Z2625,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4477,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1008 84),(R (R Z5520 u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1911 117),(R Z6915 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z297 u102 102),Z4985,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1196,(R Z5656 u102 102),Z1196,Z1196⟩,⟨(R u121 Z2126 121),Z7347,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3333⟩,⟨⟨(R u76 Z480 76),(R Z5246 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1391 u92 92),(R (R Z5752 u102 102) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2438,(R (R Z7742 u28 28) u92 92),Z2438,Z2438⟩,Z3574⟩,⟨⟨(R u7 Z722 7),(R Z5377 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z6418,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2667,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4562 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R (R Z5543 u93 93) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6973,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z334,(R (R Z5011 u102 102) u127 127),Z334,Z334⟩,⟨Z1222,Z5674,Z1222,Z1222⟩,⟨(R u108 Z2224 108),(R Z7459 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3382⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5271 u106 106),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1555,(R Z5776 u106 106),Z1555,Z1555⟩,⟨(R u108 Z2498 108),(R Z7774 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3642⟩,⟨⟨(R u76 Z803 76),(R Z5422 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6602,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R (R u117 Z2769 117) u125 125),(R Z4081 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4728 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5587 u102 102),Z1121,Z1121⟩,⟨Z2032,Z7026,Z2032,Z2032⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),Z5045,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R Z5706 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2299 46),Z7533,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3445⟩,⟨⟨(R Z650 u93 93),Z5319,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1606,Z5844,Z1606,Z1606⟩,Z2564,Z3716⟩,⟨⟨Z864,Z5451,Z864,Z864⟩,⟨Z1808,Z6770,Z1808,Z1808⟩,Z2843,(R Z4273 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4416 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z5491,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1849 108),Z6857,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2920⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4965 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5616 u106 106) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u102 102),(R (R Z7252 u28 28) u92 92),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5225 u93 93) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R Z5733 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,(R (R (R Z7650 u28 28) u92 92) u116 116),Z2401,Z2401⟩,Z3524⟩,⟨⟨(R Z700 u110 110),(R Z5362 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1666 1),Z6074,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2635,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4515 u102 102) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5527 u93 93),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1928,Z6926,Z1928,Z1928⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z305 7),Z4995,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),(R Z5661 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2154 46),(R Z7368 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3351⟩,⟨⟨Z512,(R Z5257 u127 127),Z512,Z512⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5761 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z7749 u28 28) u92 92),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3591⟩,⟨⟨(R Z779 u12 12),Z5384,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1718,Z6462,Z1718,Z1718⟩,Z2672,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4584 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5548 u93 93) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R (R Z6993 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z338 7),(R Z5015 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1227 84),Z5681,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2274 108),(R Z7477 u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3388⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5286,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1560,(R Z5781 u106 106),Z1560,Z1560⟩,⟨(R u57 Z2515 57),(R Z7785 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R (R Z5430 u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z6642,Z1771,Z1771⟩,(R u126 (R u117 Z2803 117) 126),Z4193⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4926 u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1126,(R (R Z5598 u102 102) u106 106),Z1126,Z1126⟩,⟨Z2047,(R (R Z7097 u28 28) u92 92),Z2047,Z2047⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z370 71),(R Z5055 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R (R Z5710 u102 102) u106 106),Z1288,Z1288⟩,⟨Z2336,(R (R Z7568 u28 28) u92 92),Z2336,Z2336⟩,Z3469⟩,⟨⟨Z654,(R (R Z5329 u93 93) u102 102),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5855,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2585 u54 54) u58 58),Z3754⟩,⟨⟨(R Z887 u20 20),(R Z5456 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1816,Z6806,Z1816,Z1816⟩,(R u117 Z2855 117),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4443,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z947 84),(R Z5507 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1857,Z6873,Z1857,Z1857⟩,(R Z2927 u116 116)⟩,⟨⟨Z269,(R (R Z4969 u93 93) u106 106),Z269,Z269⟩,⟨(R u71 Z1171 71),Z5627,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z7260,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319⟩,⟨⟨Z459,(R Z5232 u93 93),Z459,Z459⟩,⟨(R Z1366 u28 28),(R Z5738 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2407,Z7698,Z2407,Z2407⟩,Z3546⟩,⟨⟨(R Z704 u110 110),(R Z5367 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4526 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R (R (R Z5532 u93 93) u102 102) u106 106),Z1025,Z1025⟩,⟨Z1937,Z6939,Z1937,Z1937⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z318 71),(R Z5001 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),(R Z5665 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u44 44),(R (R Z7446 u28 28) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3357⟩,⟨⟨(R u76 Z522 76),(R Z5261 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1539 126),(R Z5766 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2463,(R (R (R Z7757 u28 28) u92 92) u116 116),Z2463,Z2463⟩,Z3613⟩,⟨⟨(R Z783 u12 12),Z5400,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,(R Z6526 u116 116),Z1729,Z1729⟩,Z2680,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5558 u93 93) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z7001,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5020 u106 106) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5692 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7503,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3422⟩,⟨⟨Z609,Z5301,Z609,Z609⟩,⟨Z1574,(R (R Z5788 u106 106) u127 127),Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z7818,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩,⟨⟨(R u65 Z840 65),Z5434,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z6682 u116 116),Z1788,Z1788⟩,(R u126 Z2816 126),(R Z4212 u102 102)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4940,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1132 7),(R Z5602 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,(R (R Z7178 u28 28) u92 92),Z2054,Z2054⟩,(R u126 Z3208 126)⟩,⟨⟨(R u1 Z395 1),(R Z5198 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5715 u102 102) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7589 u28 28) u92 92),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3475⟩,⟨⟨Z663,Z5340,Z663,Z663⟩,⟨Z1640,(R Z5867 u127 127),Z1640,Z1640⟩,(R Z2608 u116 116),Z3775⟩,⟨⟨Z895,(R Z5462 u102 102),Z895,Z895⟩,⟨Z1821,(R (R Z6839 u28 28) u92 92),Z1821,Z1821⟩,(R u117 Z2864 117),Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4380 u93 93) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z5468 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1830,(R (R (R Z6846 u28 28) u92 92) u116 116),Z1830,Z1830⟩,Z2888⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4952 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5608 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2073,(R Z7200 u116 116),Z2073,Z2073⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5212 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u92 92),(R Z5725 u102 102),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3503⟩,⟨⟨Z680,(R Z5352 u102 102),Z680,Z680⟩,⟨(R Z1654 u92 92),(R (R Z5990 u28 28) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2619,Z3784⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4464,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),(R Z5512 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1894 u53 53),Z6908,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2941 57)⟩,⟨⟨Z294,(R Z4980 u102 102),Z294,Z294⟩,⟨Z1184,(R (R Z5653 u102 102) u106 106),Z1184,Z1184⟩,⟨(R u121 Z2121 121),Z7302,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3325⟩,⟨⟨Z472,Z5239,Z472,Z472⟩,⟨(R Z1388 u92 92),(R Z5745 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2425,(R (R Z7735 u28 28) u92 92),Z2425,Z2425⟩,Z3568⟩,⟨⟨(R u7 Z716 7),(R Z5374 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z6370,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2662 u116 116),Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4548 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1056 117),(R (R Z5539 u93 93) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z6950,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z329 71),(R Z5007 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),(R (R Z5671 u106 106) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2220 108),Z7454,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3376⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5267 u102 102) u127 127),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u126 Z1546 126),(R Z5772 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2488,(R (R (R Z7768 u28 28) u92 92) u116 116),Z2488,Z2488⟩,Z3620⟩,⟨⟨Z798,(R Z5419 u93 93),Z798,Z798⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z6558 u28 28) u92 92),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u117 Z2761 117),(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4704,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R Z5574 u93 93),Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z7016,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3071⟩,⟨⟨(R u71 Z363 71),Z5039,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),Z5699,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R Z7525 u28 28) u92 92),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3430⟩,⟨⟨Z632,Z5315,Z632,Z632⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5823,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u121 (R u117 Z2550 117) 121),Z3692⟩,⟨⟨(R u65 Z854 65),(R Z5444 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,(R (R Z6754 u28 28) u92 92),Z1802,Z1802⟩,Z2833,(R Z4269 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4400 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5482,Z917,Z917⟩,⟨Z1845,Z6850,Z1845,Z1845⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4959,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5612 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u102 102),Z7239,(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z427 65),(R Z5222 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u92 92),(R Z5730 u102 102),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7641 u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3519⟩,⟨⟨Z689,Z5358,Z689,Z689⟩,⟨(R Z1658 u92 92),(R Z6022 u116 116),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2626,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5521 u93 93) u102 102),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u117 Z1914 117),Z6916,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z298 u102 102),(R Z4990 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1197,(R Z5657 u102 102),Z1197,Z1197⟩,⟨(R u121 Z2128 121),(R (R Z7355 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3335⟩,⟨⟨Z483,(R Z5247 u102 102),Z483,Z483⟩,⟨(R Z1392 u92 92),(R Z5756 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2449 u79 79),(R (R Z7743 u28 28) u92 92),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3575⟩,⟨⟨(R u7 Z723 7),(R Z5379 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z6422,Z1706,Z1706⟩,Z2668,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4564 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R (R Z5544 u93 93) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z6980 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z335 7),(R Z5012 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,Z5677,Z1223,Z1223⟩,⟨Z2233,Z7468,Z2233,Z2233⟩,Z3384⟩,⟨⟨(R u76 Z583 76),(R Z5275 u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1556,(R Z5777 u106 106),Z1556,Z1556⟩,⟨(R Z2504 u110 110),Z7777,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3644⟩,⟨⟨Z804,(R Z5423 u93 93),Z804,Z804⟩,⟨(R (R Z1764 u102 102) u106 106),Z6610,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R (R u117 Z2770 117) u125 125),(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R Z5588 u106 106),Z1123,Z1123⟩,⟨Z2036,(R (R Z7058 u28 28) u92 92),Z2036,Z2036⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z5046 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R Z5707 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z7537 u116 116),Z2310,Z2310⟩,Z3446⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5321,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1614,Z5845,Z1614,Z1614⟩,Z2576,Z3722⟩,⟨⟨Z873,Z5452,Z873,Z873⟩,⟨Z1813,Z6773,Z1813,Z1813⟩,(R Z2848 u53 53),(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4420 u93 93) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),Z5494,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1851,Z6863,Z1851,Z1851⟩,Z2924⟩,⟨⟨Z247,(R Z4966 u93 93),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5622,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2081,(R (R (R Z7255 u28 28) u92 92) u116 116),Z2081,Z2081⟩,(R Z3315 u127 127)⟩,⟨⟨Z436,(R Z5226 u93 93),Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z5735 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,(R Z7658 u116 116),Z2402,Z2402⟩,Z3528⟩,⟨⟨(R Z701 u110 110),(R (R Z5363 u102 102) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1668 1),Z6082,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2637,Z3828⟩⟩,⟨⟨⟨Z35,(R (R Z4516 u102 102) u106 106),Z35,Z35⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5529 u93 93),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1931,Z6934,Z1931,Z1931⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z312 7),Z4996,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1204 u20 20),(R (R Z5662 u102 102) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7413 u28 28) u92 92),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3352⟩,⟨⟨(R Z514 u12 12),(R (R Z5258 u102 102) u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5762 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R (R Z7752 u28 28) u92 92) u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3593⟩,⟨⟨(R Z780 u12 12),Z5391,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1723,Z6466,Z1723,Z1723⟩,Z2674,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4625,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5549 u93 93) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R Z6995 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z339 7),(R Z5016 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,Z5682,Z1228,Z1228⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7478,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3390⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5287,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1563,(R (R Z5782 u106 106) u127 127),Z1563,Z1563⟩,⟨(R u57 Z2521 57),Z7786,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),Z5431,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1777,(R Z6646 u116 116),Z1777,Z1777⟩,(R u126 (R u117 Z2807 117) 126),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4927 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1127,(R Z5599 u102 102),Z1127,Z1127⟩,⟨Z2048,(R (R Z7131 u28 28) u92 92),Z2048,Z2048⟩,(R u126 Z3203 126)⟩,⟨⟨Z386,(R Z5194 u93 93),Z386,Z386⟩,⟨Z1296,(R (R Z5711 u102 102) u106 106),Z1296,Z1296⟩,⟨Z2339,(R (R Z7578 u28 28) u92 92),Z2339,Z2339⟩,Z3470⟩,⟨⟨(R u46 Z656 46),(R (R Z5330 u93 93) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5856 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2586 u54 54) u58 58),Z3756⟩,⟨⟨(R u84 Z891 84),(R Z5457 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1817,(R (R Z6808 u28 28) u92 92),Z1817,Z1817⟩,Z2857,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4448,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),(R Z5508 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1859 108),(R (R Z6891 u28 28) u92 92),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2928⟩,⟨⟨Z270,(R Z4971 u93 93),Z270,Z270⟩,⟨(R u71 Z1172 71),Z5629,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),Z7278,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3320⟩,⟨⟨(R Z461 u12 12),(R (R Z5234 u93 93) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1378,(R Z5740 u102 102),Z1378,Z1378⟩,⟨Z2412,Z7699,Z2412,Z2412⟩,Z3550⟩,⟨⟨(R u7 Z707 7),(R Z5368 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R (R Z6194 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4528 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,(R (R Z5534 u93 93) u102 102),Z1028,Z1028⟩,⟨(R u46 Z1939 46),Z6940,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z321 71),(R (R Z5002 u102 102) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R Z5666 u106 106),Z1210,Z1210⟩,⟨(R Z2212 u44 44),(R (R Z7447 u28 28) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3359⟩,⟨⟨(R u76 Z529 76),(R Z5262 u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u126 Z1541 126),(R (R Z5767 u106 106) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2469 46),(R (R Z7758 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3614⟩,⟨⟨(R Z784 u12 12),Z5405,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1734,(R (R Z6538 u28 28) u92 92),Z1734,Z1734⟩,Z2683,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4648 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R Z5559 u93 93),Z1107,Z1107⟩,⟨(R u71 Z2016 71),Z7003,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z343 7),Z5026,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),Z5693,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2285 108),(R Z7510 u116 116),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3424⟩,⟨⟨Z611,(R Z5302 u127 127),Z611,Z611⟩,⟨Z1579,(R Z5810 u127 127),Z1579,Z1579⟩,⟨(R u121 Z2542 121),Z7824,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩,⟨⟨(R u65 Z843 65),Z5435,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R Z6710 u116 116),Z1790,Z1790⟩,Z2825,Z4221⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4941 u102 102),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1135 7),(R Z5603 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,Z7179,Z2055,Z2055⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u1 Z396 1),Z5200,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1319,(R (R (R Z5716 u102 102) u106 106) u127 127),Z1319,Z1319⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7590 u28 28) u92 92),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3491⟩,⟨⟨(R u46 Z665 46),(R Z5341 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1642,(R Z5868 u127 127),Z1642,Z1642⟩,(R Z2610 u116 116),Z3776⟩,⟨⟨(R u84 Z901 84),(R (R Z5463 u102 102) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,(R (R Z6840 u28 28) u92 92),Z1822,Z1822⟩,(R Z2876 u127 127),Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4383 u93 93) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5471 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1831,(R (R Z6847 u28 28) u92 92),Z1831,Z1831⟩,Z2897⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4953,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5609 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,Z7209,Z2074,Z2074⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z421 65),Z5214,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u92 92),(R Z5726 u102 102),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z7596 u28 28) u92 92),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3505⟩,⟨⟨Z683,(R Z5353 u106 106),Z683,Z683⟩,⟨(R Z1655 u92 92),Z5998,(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2620,Z3787⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4470 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),(R Z5516 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1897 u53 53),Z6910,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z295 u102 102),(R Z4981 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1186,(R Z5654 u102 102),Z1186,Z1186⟩,⟨(R u121 Z2123 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3326⟩,⟨⟨(R u76 Z477 76),Z5242,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1389 u92 92),(R Z5750 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2428,(R (R (R Z7739 u28 28) u92 92) u116 116),Z2428,Z2428⟩,Z3570⟩,⟨⟨(R u7 Z719 7),(R Z5375 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z6374,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2663 u116 116),Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4556 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1062 117),(R (R Z5540 u93 93) u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),(R Z6957 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z332 71),(R Z5009 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),Z5672,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2221 108),Z7455,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3378⟩,⟨⟨(R u76 Z577 76),(R Z5269 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1553,(R (R Z5773 u106 106) u127 127),Z1553,Z1553⟩,⟨Z2489,Z7769,Z2489,Z2489⟩,Z3627⟩,⟨⟨Z799,(R (R Z5420 u93 93) u102 102),Z799,Z799⟩,⟨(R Z1761 u102 102),(R (R (R Z6562 u28 28) u92 92) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R u117 Z2766 117) u125 125),(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4708 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,(R Z5578 u93 93),Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z7022,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z5042,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),Z5700,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,(R (R Z7526 u28 28) u92 92),Z2295,Z2295⟩,Z3441⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5316 u102 102),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5825,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u121 (R u117 Z2551 117) 121),Z3696⟩,⟨⟨(R u65 Z856 65),Z5448,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,Z6758,Z1803,Z1803⟩,Z2834,(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4404 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,Z5485,Z932,Z932⟩,⟨(R u108 Z1846 108),(R Z6854 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2908⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4960,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5614 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u102 102),Z7242,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z428 65),(R Z5223 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R (R Z5731 u102 102) u127 127),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z7645 u28 28) u92 92),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3521⟩,⟨⟨Z692,Z5360,Z692,Z692⟩,⟨Z1659,(R (R Z6062 u28 28) u92 92),Z1659,Z1659⟩,Z2632,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4513 u102 102) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z5522 u93 93) u106 106),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R Z1919 u102 102),Z6917,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z302 7),(R Z4991 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1198,(R Z5658 u102 102),Z1198,Z1198⟩,⟨(R u46 Z2141 46),(R (R Z7356 u28 28) u92 92),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3339⟩,⟨⟨(R Z491 u106 106),(R Z5248 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1461,(R Z5758 u106 106),Z1461,Z1461⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R (R Z7746 u28 28) u92 92) u116 116),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3579⟩,⟨⟨(R u7 Z725 7),(R Z5380 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z6446,Z1712,Z1712⟩,Z2669,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4565 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R Z5545 u93 93) u106 106),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6983,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z336 7),(R Z5013 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),(R Z5679 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2241,Z7474,Z2241,Z2241⟩,Z3385⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5276 u106 106) u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1557,(R (R Z5778 u106 106) u127 127),Z1557,Z1557⟩,⟨Z2507,(R Z7780 u116 116),Z2507,Z2507⟩,Z3645⟩,⟨⟨(R Z808 u79 79),(R Z5428 u93 93),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1765,(R Z6622 u116 116),Z1765,Z1765⟩,(R (R u117 Z2771 117) u125 125),(R Z4084 u106 106)⟩⟩,⟨⟨⟨Z141,Z4922,Z141,Z141⟩,⟨Z1124,Z5592,Z1124,Z1124⟩,⟨Z2042,Z7073,Z2042,Z2042⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u71 Z368 71),Z5048,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R (R Z5708 u102 102) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,Z7540,Z2332,Z2332⟩,Z3447⟩,⟨⟨Z652,(R Z5326 u127 127),Z652,Z652⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5851 u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,(R (R Z2581 u54 54) u58 58),Z3750⟩,⟨⟨Z882,(R Z5453 u127 127),Z882,Z882⟩,⟨Z1814,(R (R Z6783 u28 28) u92 92),Z1814,Z1814⟩,(R u117 Z2852 117),(R Z4276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4423,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5498 u127 127),Z943,Z943⟩,⟨(R u108 Z1853 108),Z6869,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2925 u116 116)⟩,⟨⟨Z267,(R Z4967 u93 93),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5624 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u102 102),(R (R Z7256 u28 28) u92 92),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3317⟩,⟨⟨Z440,(R Z5227 u93 93),Z440,Z440⟩,⟨(R Z1364 u28 28),(R Z5736 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2403,(R (R Z7691 u28 28) u92 92),Z2403,Z2403⟩,Z3530⟩,⟨⟨(R Z702 u110 110),(R Z5365 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1672 1),(R Z6094 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2651,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4520 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5530 u93 93),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u46 Z1933 46),(R (R Z6936 u28 28) u92 92),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z314 7),Z4997,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u20 20),(R Z5663 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,Z7418,Z2189,Z2189⟩,Z3353⟩,⟨⟨(R Z515 u12 12),(R Z5259 u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5763 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,(R (R Z7753 u28 28) u92 92),Z2454,Z2454⟩,Z3596⟩,⟨⟨(R Z781 u12 12),Z5392,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1724,(R (R Z6494 u28 28) u92 92),Z1724,Z1724⟩,Z2677,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5550 u93 93) u106 106) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R (R Z6996 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z340 7),(R Z5018 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,(R Z5686 u127 127),Z1232,Z1232⟩,⟨(R u108 Z2276 108),Z7482,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3413⟩,⟨⟨Z599,Z5295,Z599,Z599⟩,⟨Z1564,(R Z5786 u106 106),Z1564,Z1564⟩,⟨(R u121 Z2535 121),(R Z7789 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨(R u1 Z823 1),(R Z5432 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z6650,Z1782,Z1782⟩,(R u126 Z2809 126),Z4205⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4929,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1128,(R Z5600 u102 102),Z1128,Z1128⟩,⟨Z2052,Z7139,Z2052,Z2052⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z389 1),Z5196,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5712 u102 102) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7582,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3471⟩,⟨⟨Z657,(R Z5332 u93 93),Z657,Z657⟩,⟨Z1634,Z5860,Z1634,Z1634⟩,Z2596,Z3757⟩,⟨⟨(R u84 Z892 84),(R Z5458 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,Z6809,Z1818,Z1818⟩,Z2858,(R Z4327 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4449,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),(R Z5509 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1862 108),Z6892,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z2929 u116 116)⟩,⟨⟨Z271,(R Z4972 u93 93),Z271,Z271⟩,⟨(R u71 Z1174 71),Z5638,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R (R Z7297 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3321⟩,⟨⟨(R Z462 u12 12),Z5235,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1379,(R Z5741 u102 102),Z1379,Z1379⟩,⟨Z2413,(R Z7703 u116 116),Z2413,Z2413⟩,Z3563⟩,⟨⟨(R u7 Z710 7),(R Z5370 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z6206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2659,Z3839⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4536 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u53 53),(R (R Z5535 u93 93) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,Z6941,Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z322 71),(R Z5004 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R Z5667 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2213 u44 44),(R (R Z7448 u28 28) u92 92),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3372⟩,⟨⟨(R Z545 u79 79),(R Z5263 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 Z1542 126),(R Z5768 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2485 108),(R (R (R Z7761 u28 28) u92 92) u116 116),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3615⟩,⟨⟨(R u76 Z795 76),(R Z5407 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1741,(R (R Z6542 u28 28) u92 92),Z1741,Z1741⟩,(R u117 Z2746 117),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4668,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5560 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z7004,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z344 7),Z5030,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),Z5695,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7513,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3425⟩,⟨⟨Z620,Z5305,Z620,Z620⟩,⟨Z1584,(R Z5815 u127 127),Z1584,Z1584⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7826,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),Z5440,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,Z6722,Z1794,Z1794⟩,Z2830,Z4241⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4942 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1137 7),(R Z5605 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,Z7193,Z2061,Z2061⟩,Z3231⟩,⟨⟨(R u1 Z398 1),(R Z5208 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1320,(R Z5720 u102 102),Z1320,Z1320⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z7591 u28 28) u92 92),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3498⟩,⟨⟨(R u46 Z667 46),(R Z5342 u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1646,Z5954,Z1646,Z1646⟩,Z2611,Z3778⟩,⟨⟨(R u84 Z902 84),(R Z5465 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1824,(R (R Z6841 u28 28) u92 92),Z1824,Z1824⟩,Z2878,Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25043 ok25043)
