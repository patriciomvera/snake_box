import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s37439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490073) (lf 127557308186704) (lf 90117)) (node (lf 6375858207) (lf 1080973871060746312) (lf 6375858207) (lf 6375858207)) (node (lf 16711622839) (lf 8855301946572114755638) (lf 16711622839) (lf 16711622839)) (node (lf 6376005665) (lf 1044928581970771988) (lf 6376005665) (lf 6376005665))) (node (node (lf 10268778629) (lf 3342667) (lf 10268778629) (lf 10268778629)) (node (lf 12148121765) (lf 7084360455804573614104) (lf 12148121765) (lf 12148121765)) (node (lf 13624713411) (lf 9150611991234194735176) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 6272613645666841002010) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 810731505138958360) (lf 5436088337) (lf 5436088337)) (node (lf 15771984035) (lf 1080962877085319220) (lf 15771984035) (lf 15771984035)) (node (lf 128107132035271) (lf 7305631303900850290696) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407411994831) (lf 792723700276658212) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 711652314142883974) (lf 119858847449099) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953460881) (lf 8633977040986658373676) (lf 12953460881) (lf 12953460881)) (node (lf 14027448521) (lf 7674512144379207122956) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161176) (lf 891809489148756016) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1138823) (lf 3309863) (lf 1138823) (lf 1138823)) (node (lf 2214797329) (lf 126458468032614) (lf 2214797329) (lf 2214797329)) (node (lf 12752142506) (lf 1080983769551077430) (lf 12752142506) (lf 12752142506)) (node (lf 15369789603) (lf 6125012669280108625942) (lf 15369789603) (lf 15369789603))) (node (node (lf 1663115) (lf 3424613) (lf 1663115) (lf 1663115)) (node (lf 10847144907794593103878) (lf 7379562404179991855128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495683) (lf 1080990361923141718) (lf 13490495683) (lf 13490495683)) (node (lf 16175145161) (lf 909828290133966874) (lf 16175145161) (lf 16175145161))) (node (node (lf 5570207763) (lf 1080947480969019403) (lf 5570207763) (lf 5570207763)) (node (lf 1062946280693907620) (lf 1053947876390813760) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12175328513094792527882) (lf 8781397851398063046664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303419363561) (lf 828755801064947750) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573015638421454868) (lf 900819990360948790) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12282388643) (lf 7084369478396991160372) (lf 12282388643) (lf 12282388643)) (node (lf 1720516) (lf 8781343810401557757964) (lf 1720516) (lf 1720516)) (node (lf 210014640521278) (lf 999906881764573252) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1409392645) (lf 1409392645)) (node (lf 864779649611399312) (lf 1080989262411497483) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12953575583) (lf 8855337980866691924032) (lf 12953575583) (lf 12953575583)) (node (lf 128108474179749) (lf 828753600967917590) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647185) (lf 3441009) (lf 647185) (lf 647185)) (node (lf 11879637129) (lf 1035911484024733720) (lf 11879637129) (lf 11879637129)) (node (lf 47833655337027) (lf 9150639029324633423974) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071986469458690218) (lf 1044926383752790048) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1243006692703223812) (lf 14631010439) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11879702695) (lf 125358956576868) (lf 11879702695) (lf 11879702695)) (node (lf 14027366541) (lf 855758701897170952) (lf 14027366541) (lf 14027366541)) (node (lf 9445818463007429755056) (lf 7674728331454972461094) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 828750302635262088) (lf 900825487650652224) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101167217803412) (lf 981894682009731124) (lf 101167217803412) (lf 101167217803412)) (node (lf 5973401673) (lf 7305703363693911605260) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 122058139484248) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8338730055520019054755) (lf 810733705034629144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115288670369) (lf 8634112159970596012096) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 1071957876451164182) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 1044936280432230564) (lf 819749700650844204) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1646665) (lf 6124994647185017716744) (lf 1646665) (lf 1646665)) (node (lf 62129856929871) (lf 7674737335355692335136) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12147990677) (lf 119858310512651) (lf 12147990677) (lf 12147990677)) (node (lf 62126769446929) (lf 981883686356418604) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731143) (lf 1044949471886704648) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 909828291207708714) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 1080969472745799744) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015642742935) (lf 8486529193584326639668) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489179290) (lf 8191264172823892541452) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211535) (lf 936856480538820676) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 1071978764487606360) (lf 155659)) (node (lf 14966595743) (lf 14630436875) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 8486403093894271664182) (lf 136902151184565) (lf 136902151184565)) (node (lf 5973352481) (lf 936849887495585812) (lf 5973352481) (lf 5973352481))) (node (node (lf 110511187435657) (lf 3342675) (lf 110511187435657) (lf 110511187435657)) (node (lf 15369412773) (lf 8412526029114077249560) (lf 15369412773) (lf 15369412773)) (node (lf 14161600707) (lf 9150639012831959007304) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 6272640667264605274138) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456909) (lf 900803493189845003) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 100066027814966) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 1044923083607244808) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855513644349823500462) (lf 936849888569327652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 1035926879402246196) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 1026915279752052780) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948497) (lf 8781316788803793485836) (lf 16174948497) (lf 16174948497)) (node (lf 136905775456441) (lf 127555160703024) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1204363) (lf 3244331) (lf 1204363) (lf 1204363)) (node (lf 88521357631641) (lf 131956026171504) (lf 88521357631641) (lf 88521357631641)) (node (lf 104465551409306) (lf 8855464076158700388406) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772442819) (lf 7453178242589612261398) (lf 15772442819) (lf 15772442819))) (node (node (lf 9887652990688889487364) (lf 3408231) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745419427) (lf 8633941001194523066392) (lf 11745419427) (lf 11745419427)) (node (lf 15369543875) (lf 1053967671760863332) (lf 15369543875) (lf 15369543875)) (node (lf 61030076604459) (lf 8191246166121964421146) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 98966516588596) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 119860190478408) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 792708307113869320) (lf 14698504387) (lf 14698504387)) (node (lf 132507191877809) (lf 855785095410728998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84122774184073) (lf 1026920777309929479) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 8412535051706494795828) (lf 1482805) (lf 1482805)) (node (lf 1605780) (lf 6272631652368769122316) (lf 1605780) (lf 1605780)) (node (lf 17248952513) (lf 936857586492899398) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 2886000675) (lf 1080990363466727526) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 1035933474257289280) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 1044926383081701398) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 385055) (lf 3359091) (lf 385055) (lf 385055)) (node (lf 15637733513) (lf 1035947771264024600) (lf 15637733513) (lf 15637733513)) (node (lf 56630687948871) (lf 5534653800828964536328) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726117) (lf 7305703374689027883040) (lf 15906726117) (lf 15906726117))) (node (node (lf 10268876947) (lf 125354795368459) (lf 10268876947) (lf 10268876947)) (node (lf 12819226795) (lf 136354072854648) (lf 12819226795) (lf 12819226795)) (node (lf 129756332376204) (lf 7674728314962298044424) (lf 129756332376204) (lf 129756332376204)) (node (lf 811059) (lf 891803991590617126) (lf 811059) (lf 811059))) (node (node (lf 87421711769747) (lf 105558888153099) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437512784544503578662) (lf 8855337974269622157364) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106505241) (lf 909828289194442764) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 1071978769453793374) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 85772108218392) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194036617376) (lf 1035937872303800392) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 882787996242837526) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (node (lf 1044936280432214152) (lf 119858311430188) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933703852103) (lf 7305586267904576503816) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584210991) (lf 936836689329520672) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830433718291) (lf 1035922479140667403) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702701) (lf 819749695953223724) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 5534689831825006821388) (lf 14966989007) (lf 14966989007)) (node (lf 974935) (lf 127555698245674) (lf 974935) (lf 974935))) (node (node (lf 86321998758028) (lf 109960223178824) (lf 86321998758028) (lf 86321998758028)) (node (lf 9076653869361651925158) (lf 8634112153373526245428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 127552744783884) (lf 778327) (lf 778327)) (node (lf 3326223) (lf 909835982286176326) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3178785) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 126450683002891) (lf 12819095703) (lf 12819095703)) (node (lf 12953526425) (lf 119858981945398) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 7674737328758622568468) (lf 7181475939) (lf 7181475939))) (node (node (lf 1138699) (lf 3342681) (lf 1138699) (lf 1138699)) (node (lf 125905692565637) (lf 9150395792063801491480) (lf 125905692565637) (lf 125905692565637)) (node (lf 8338874188302428700867) (lf 128657491050582) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712016103) (lf 8191102050933888303130) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940553) (lf 119856968171531) (lf 14026940553) (lf 14026940553)) (node (lf 1351106279510458380) (lf 1053942378832674870) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936859236700815496) (lf 1044925282630533128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1974385) (lf 1071957877390688292) (lf 1974385) (lf 1974385))) (node (node (lf 18143619768329) (lf 1053941275965161483) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187603) (lf 1053962171115716652) (lf 3557187603) (lf 3557187603)) (node (lf 5839151171) (lf 6125012663782550487052) (lf 5839151171) (lf 5839151171)) (node (lf 140754200477880) (lf 891817192172601406) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1597587) (lf 3440941) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 136354072559627) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592311) (lf 9150620988537844842550) (lf 4362592311) (lf 4362592311)) (node (lf 55531981545509) (lf 7010483406417541988374) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10537279629) (lf 3391851) (lf 10537279629) (lf 10537279629)) (node (lf 15503581351) (lf 981894680130682904) (lf 15503581351) (lf 15503581351)) (node (lf 15369576645) (lf 1080990369036763238) (lf 15369576645) (lf 15369576645)) (node (lf 1630361895557480490) (lf 999883785980543002) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 100066028216374) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 1080973872201597000) (lf 7449485359) (lf 7449485359)) (node (lf 129207314800843) (lf 882806691161735176) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419314385) (lf 936849888703545382) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715094462601) (lf 1035927979182309430) (lf 101715094462601) (lf 101715094462601)) (node (lf 169328347856916) (lf 7379562419573154644020) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641470535) (lf 7305658327697637818380) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 1071965575314260038) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3244351) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 1117019160754192486) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 1035947773948379200) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 1044931880639922198) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 3375481) (lf 1187979) (lf 1187979)) (node (lf 12416491657) (lf 8486529178191163850776) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768226848774) (lf 828743704423596040) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974509) (lf 891813892027105312) (lf 1974509) (lf 1974509))) (node (node (lf 86321931657349) (lf 131951865233419) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040583343) (lf 1117018062383415396) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 7674737322161552801800) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 8781559997477323096102) (lf 2023635) (lf 2023635))) (node (node (lf 120407060603027) (lf 1026926274868150283) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957911) (lf 1035926877187522612) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901657) (lf 1071957875780075532) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 936853182003937342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3260743) (lf 1368199) (lf 1368199)) (node (lf 10773348923200854310916) (lf 1053928084913078296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027619828400288) (lf 1026940575230492744) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 135805726941351) (lf 1044943975268007958) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 3539327) (lf 1140957193) (lf 1140957193)) (node (lf 10994736874783047434250) (lf 1116987276057837612) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120437257) (lf 1044917586049024008) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960527) (lf 127554086961184) (lf 7449960527) (lf 7449960527))) (node (node (lf 84022336846697872777953286) (lf 1116987273641295883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686383) (lf 8633895976193365557292) (lf 16174686383) (lf 16174686383)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 936849889374634032) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 1026930675263766600) (lf 2214846487) (lf 2214846487)) (node (lf 9076653868811560468630) (lf 9150639001836842729524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610177917086) (lf 828750302298767380) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277077) (lf 8781587036667273412678) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 136348502523990) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433594008) (lf 1080963973643943990) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 7181459523) (lf 8781541973183208931348) (lf 7181459523) (lf 7181459523))) (node (node (lf 614411) (lf 3514795) (lf 614411) (lf 614411)) (node (lf 30239724199971) (lf 8412535036313332006936) (lf 30239724199971) (lf 30239724199971)) (node (lf 1459205866317692932) (lf 1053967664244621398) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16712016101) (lf 828759098794573850) (lf 16712016101) (lf 16712016101))) (node (node (lf 7674638256168252833928) (lf 1035911484024225803) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 105563585953856) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249731208) (lf 7305658325498614562824) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657386792661942320) (lf 1044943976207532068) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 48930482233365) (lf 1080962875944468532) (lf 48930482233365) (lf 48930482233365)) (node (lf 1482931) (lf 8634112148975479734316) (lf 1482931) (lf 1482931)) (node (lf 1728659) (lf 7305604284502109274124) (lf 1728659) (lf 1728659)) (node (lf 2097388) (lf 127556101013566) (lf 2097388) (lf 2097388)))) (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (node (lf 725166411895472272) (lf 1053967664244621323) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4228309023) (lf 981894682815037504) (lf 4228309023) (lf 4228309023)) (node (lf 1603336999258325028) (lf 1044923084546768918) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11610988677) (lf 3285391) (lf 11610988677) (lf 11610988677)) (node (lf 11879637157) (lf 8855337958876459368472) (lf 11879637157) (lf 11879637157)) (node (lf 1613957) (lf 1117024663613931632) (lf 1613957) (lf 1613957)) (node (lf 131407411962027) (lf 828753601639006240) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 105563585773579) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 126454307012694) (lf 4228243495) (lf 4228243495)) (node (lf 14027415693) (lf 999900281473581064) (lf 14027415693) (lf 14027415693)) (node (lf 9445818464107210014896) (lf 1071957877524906022) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 720660063086346376) (lf 1080963973643681803) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101167217918116) (lf 8486367063997741006900) (lf 101167217918116) (lf 101167217918116)) (node (lf 103367511432038939215151126) (lf 765688908372852748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 114361558040656) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 1117021359777448042) (lf 12013854883) (lf 12013854883)) (node (lf 141300197744825) (lf 8486529200181396406336) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208400242012120989734) (lf 936849887629803542) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (node (lf 15637881009) (lf 8634112137980363456536) (lf 15637881009) (lf 15637881009)) (node (lf 8486430125394151096454) (lf 666607517547266056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941677) (lf 127555698163744) (lf 1941677) (lf 1941677))) (node (node (lf 10268876933) (lf 864785690750451723) (lf 10268876933) (lf 10268876933)) (node (lf 62126769446959) (lf 1080992563899269226) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302214727) (lf 8781541966586139164680) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 1071984265803972646) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 1053947873035026439) (lf 14698111123) (lf 14698111123)) (node (lf 101717107859607) (lf 1035947773143072820) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 7674737324360576057356) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 1071984267414585406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760533807327459983364) (lf 3457353) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369281699) (lf 7379472332187444281368) (lf 15369281699) (lf 15369281699)) (node (lf 5570601027) (lf 1117012567778066504) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 127553415872534) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731785) (lf 109960223064075) (lf 2214731785) (lf 2214731785)) (node (lf 129204227498147) (lf 119858848301108) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101460473106039078920) (lf 7453178234893030866952) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507192090831) (lf 8781397866791225835556) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546408279781031942) (lf 900818890580885556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686381) (lf 900814489246040108) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 7010429357724455305228) (lf 1712209) (lf 1712209)) (node (lf 136356019617974) (lf 1071957878195994672) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 4228112411) (lf 1053952271081603079) (lf 4228112411) (lf 4228112411)) (node (lf 12953526455) (lf 981890284097372214) (lf 12953526455) (lf 12953526455)) (node (lf 778321) (lf 828753600833699860) (lf 778321) (lf 778321)) (node (lf 3277079) (lf 1071984267951456326) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 1071971067906162768) (lf 155653)) (node (lf 10805829787) (lf 1117002667811340360) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 900819986804178998) (lf 136901614297241) (lf 136901614297241)) (node (lf 729169) (lf 7305703368091958116372) (lf 729169) (lf 729169))) (node (node (lf 110511187370117) (lf 3211601) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611185285) (lf 7379508360984463310872) (lf 11611185285) (lf 11611185285)) (node (lf 14161584323) (lf 8634112164368642523208) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404901) (lf 828750302701420570) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 819738704125280280) (lf 5436219409) (lf 5436219409)) (node (lf 8633859947400709554314) (lf 1116991674104348724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 7674566185375712411656) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994799) (lf 1044931881579446308) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 819738705199775878) (lf 119858848161844) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16174817457) (lf 8855337969871575646252) (lf 16174817457) (lf 16174817457)) (node (lf 16174948559) (lf 666609716570521612) (lf 16174948559) (lf 16174948559)) (node (lf 25233924184) (lf 1044943977012838448) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 4362346521) (lf 126458467762187) (lf 4362346521) (lf 4362346521)) (node (lf 12752142490) (lf 1117012566570106934) (lf 12752142490) (lf 12752142490)) (node (lf 15772475619) (lf 6272586621870053474326) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 10847144912192639614982) (lf 981890282084106264) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571876035) (lf 1117019159478976598) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712016073) (lf 936849887898239002) (lf 16712016073) (lf 16712016073))) (node (node (lf 1812127763) (lf 1116976279532273688) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693907596) (lf 1080969474155085888) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198019) (lf 7305676339897124077576) (lf 13893198019) (lf 13893198019)) (node (lf 132507192074449) (lf 1044928583178731558) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573011789929414664) (lf 100064618528822) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282388627) (lf 7379517383576880857140) (lf 12282388627) (lf 12282388627)) (node (lf 1720468) (lf 6272613637970259607564) (lf 1720468) (lf 1720468)) (node (lf 210014103650366) (lf 127556503666756) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 1117018060974129252) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 9150485886046581620800) (lf 12819292335) (lf 12819292335)) (node (lf 1062977070778040516) (lf 7305658333195195957270) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 253963) (lf 3457393) (lf 253963) (lf 253963)) (node (lf 15637815463) (lf 1053925882802651160) (lf 15637815463) (lf 15637815463)) (node (lf 47834058006599) (lf 9150666050922397696102) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071986469458493610) (lf 828755800662294560) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1243022085866012676) (lf 14631010315) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819243183) (lf 126458468204646) (lf 12819243183) (lf 12819243183)) (node (lf 15906414733) (lf 8191210127429340741640) (lf 15906414733) (lf 15906414733)) (node (lf 974947) (lf 882796792335859750) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 900825483422728203) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 8412616116499787612212) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 792710506137124876) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 15570763864) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 819740904289386520) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 8855473088855513284672) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 7305766419586253045782) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 1044931881714614408) (lf 864785696924631084) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120453701) (lf 6493929528659879837704) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929839) (lf 891800693055733792) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12147925125) (lf 119858311290924) (lf 12147925125) (lf 12147925125)) (node (lf 11215908654132681342992) (lf 9150395803058917769260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 999873890375893000) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 936849888971980842) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 1080969471201902603) (lf 88521223348365) (lf 88521223348365)) (node (lf 135802505322663) (lf 8634103146174271488052) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410617757850) (lf 8781559983183671934988) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244303) (lf 1044949475913236548) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 130857453863000) (lf 286731)) (node (lf 10671579287) (lf 125353386082390) (lf 10671579287) (lf 10671579287)) (node (lf 12416622745) (lf 8633977046484216512566) (lf 12416622745) (lf 12416622745)) (node (lf 1585318751787155488) (lf 101165002588180) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 13490069641) (lf 3359063) (lf 13490069641) (lf 13490069641)) (node (lf 15369281669) (lf 8486313005409049673752) (lf 15369281669) (lf 15369281669)) (node (lf 15235342531) (lf 9150666034429723279432) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803303) (lf 828753601236353050) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940557) (lf 900803497686532120) (lf 14026940557) (lf 14026940557)) (node (lf 24741897609229) (lf 119858982518838) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 7305649318299359805448) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080995317913600174) (lf 101166076330020) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 18143619768341) (lf 1035926877187244043) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 1035922479141011500) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 828744804203675660) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303956185273) (lf 1071953475720118320) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1335435) (lf 3260715) (lf 1335435) (lf 1335435)) (node (lf 106113677910173) (lf 131956025982987) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 9150611981338590085174) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 693636811892932630) (lf 15772442787) (lf 15772442787))) (node (node (lf 1206988890464952330) (lf 3424615) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12282290339) (lf 8855301930079440338968) (lf 12282290339) (lf 12282290339)) (node (lf 1646789) (lf 1080989269525135460) (lf 1646789) (lf 1646789)) (node (lf 1630363545429098570) (lf 8781541976481743814682) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013707411) (lf 98966515908619) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 1026930676673052744) (lf 3288719403) (lf 3288719403)) (node (lf 15772246211) (lf 1044931879700398088) (lf 15772246211) (lf 15772246211)) (node (lf 132507057856721) (lf 882806693175001126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462613) (lf 1026920777309929483) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 8486322028001467220020) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775721031) (lf 738667310608580620) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303889133760) (lf 108863999901766) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 3422871587) (lf 1080990361923141643) (lf 3422871587) (lf 3422871587)) (node (lf 35738356162593) (lf 1053947873035206720) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070777794724) (lf 1044928582104989718) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 647199) (lf 3391859) (lf 647199) (lf 647199)) (node (lf 12416589989) (lf 1053962169773539352) (lf 12416589989) (lf 12416589989)) (node (lf 98530627489893313900199942) (lf 7305541231908302716936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941739) (lf 792721501253402656) (lf 1941739) (lf 1941739))) (node (node (lf 99516339626131) (lf 126454307283046) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 1035953269090599012) (lf 16040452267) (lf 16040452267)) (node (lf 129755929673868) (lf 882780299661443080) (lf 129755929673868) (lf 129755929673868)) (node (lf 679987) (lf 8191246172719034187814) (lf 679987) (lf 679987))) (node (node (lf 10671595675) (lf 119859653435456) (lf 10671595675) (lf 10671595675)) (node (lf 11437512784544503578646) (lf 9150485879449511854132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882073) (lf 936849886958714892) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 130857454469230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 55528894275589) (lf 119857237655576) (lf 55528894275589) (lf 55528894275589)) (node (lf 1153027620231119024) (lf 1053952271081717832) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526567) (lf 7674737329858134196246) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 1026915283510263852) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 7674521149379438624776) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960551) (lf 8191291205416773091360) (lf 7449960551) (lf 7449960551))) (node (node (lf 30238650343447) (lf 1053936877918584843) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 981884785868062764) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 5682263784414951669772) (lf 16040730831) (lf 16040730831)) (node (lf 974903) (lf 8781559999676346351658) (lf 974903) (lf 974903))) (node (node (lf 87971467526284) (lf 109956934729739) (lf 87971467526284) (lf 87971467526284)) (node (lf 9076653869361651925142) (lf 8855473082258443518004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967062734) (lf 828744804740546580) (lf 14967062734) (lf 14967062734)) (node (lf 3178773) (lf 1044946177512521798) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 126453166162006) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 1026920777310191670) (lf 16711688377) (lf 16711688377)) (node (lf 6778806339) (lf 891794095985967124) (lf 6778806339) (lf 6778806339))) (node (node (lf 106507) (lf 3318163) (lf 106507) (lf 106507)) (node (lf 125906229436549) (lf 7379517368183718068248) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 131956025983062) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 6494019610548032061466) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879587985) (lf 119856969113624) (lf 11879587985) (lf 11879587985)) (node (lf 1351104630041640972) (lf 1080963976596946998) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8560226109437932765320) (lf 8781388844198808289288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856716849) (lf 8781532974780047196196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48930482233367) (lf 1053941278180196404) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691405347) (lf 1080983768879988780) (lf 3691405347) (lf 3691405347)) (node (lf 1522263958621798418) (lf 6272586616372495335436) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 136905708339384) (lf 936853188446388286) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1597603) (lf 3457325) (lf 1597603) (lf 1597603)) (node (lf 106113677893777) (lf 136354072715384) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592303) (lf 8855491097756464660534) (lf 4362592303) (lf 4362592303)) (node (lf 195719848542276) (lf 7305631311597431685142) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 11611021453) (lf 3441003) (lf 11611021453) (lf 11611021453)) (node (lf 15503646887) (lf 8412616101106624823320) (lf 15503646887) (lf 15503646887)) (node (lf 13490495621) (lf 1117019166055792742) (lf 13490495621) (lf 13490495621)) (node (lf 131407546245347) (lf 8781650062872800903194) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14161207443) (lf 100066027552779) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 1117002669220626504) (lf 3154468903) (lf 3154468903)) (node (lf 129207314768067) (lf 891813890416492552) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789224625) (lf 101166210547750) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88520954912905) (lf 1053942375476805643) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387137825643986964) (lf 864790090273521716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 47834326425623) (lf 7453232280287582666764) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 936859785516154954) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 1080992560946429963) (lf 12013838499) (lf 12013838499)) (node (lf 175926222913568) (lf 1053962172457893952) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219142) (lf 855785094336987158) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 15637880997) (lf 8634103130781108699160) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821735768159698950) (lf 7010429355525432049672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 936849888300892192) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339658901) (lf 136349911933048) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 1053968767111741542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 891787498916200456) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 936839987864404006) (lf 2023603) (lf 2023603))) (node (node (lf 14698127515) (lf 1035933474257108999) (lf 14698127515) (lf 14698127515)) (node (lf 105015777091751) (lf 1053941275965440052) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 7453340366678639755276) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 999903577189843006) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3293511) (lf 1630343) (lf 1630343)) (node (lf 10773348927599370608644) (lf 1080949682677350424) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1597507) (lf 1035947774485250120) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 8781541974282720559126) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 83571943604235) (lf 2214731789) (lf 2214731789)) (node (lf 11745468587) (lf 819754098697355316) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 6125012661583527231496) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960495) (lf 1071984265401319456) (lf 7449960495) (lf 7449960495))) (node (node (lf 84023517438318590189256710) (lf 819754097288069172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607919) (lf 8855256905078282829868) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972615) (lf 6272559594774731063308) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 101166881636400) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128799) (lf 1026930675532202056) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719541) (lf 9150666023434607001652) (lf 106115288719541) (lf 106115288719541)) (node (lf 14966964382) (lf 7305631310497920057364) (lf 14966964382) (lf 14966964382)) (node (lf 3162391) (lf 999907975236354118) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 125358956404836) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819259563) (lf 1026940574022533174) (lf 12819259563) (lf 12819259563)) (node (lf 15504023779) (lf 936830092259754004) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155211) (lf 3539297) (lf 1155211) (lf 1155211)) (node (lf 56628540137507) (lf 8633895965198249279512) (lf 56628540137507) (lf 56628540137507)) (node (lf 11953940559313576148996) (lf 1080989262411497558) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 7305703371390492999706) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 1053925884748972056) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 119859653607488) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 7674593206973476683784) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 936838888352776228) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 48929945329673) (lf 864791193073483830) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170915) (lf 8855473077860397006892) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 7453178237092054122508) (lf 14698569923) (lf 14698569923)) (node (lf 7449862207) (lf 891820490707484740) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745649816) (lf 1053967666459263076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11732417495893667069982) (lf 8412616123096857378880) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 195719848296484) (lf 7305649325995941199894) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 11611119757) (lf 3309935) (lf 11611119757) (lf 11611119757)) (node (lf 12416508069) (lf 9150485864056349065240) (lf 12416508069) (lf 12416508069)) (node (lf 15369543813) (lf 8634112179761805312100) (lf 15369543813) (lf 15369543813)) (node (lf 131407411765419) (lf 7305658338692754096160) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 109961632866376) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 128653330301014) (lf 7449468967) (lf 7449468967)) (node (lf 15906463941) (lf 127555697967112) (lf 15906463941) (lf 15906463941)) (node (lf 8892402629997261095088) (lf 855775194571587622) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 828750302635278484) (lf 1116992772206690358) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101167217918100) (lf 8633941016587685855284) (lf 101167217918100) (lf 101167217918100)) (node (lf 103367511405016791359471638) (lf 8191120057635816423436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326211) (lf 999913478834339920) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 1117024658043895920) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 8634103152771341254720) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 101165136805910) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302667) (lf 3506553) (lf 1302667) (lf 1302667)) (node (lf 15637815433) (lf 9150638986443679940632) (lf 15637815433) (lf 15637815433)) (node (lf 1035937878814244998) (lf 1044916486537379848) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 1071957877122252832) (lf 1957999) (lf 1957999))) (node (node (lf 12147957909) (lf 900814488306286599) (lf 12147957909) (lf 12147957909)) (node (lf 35737416605713) (lf 1117021360918298730) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 909801897425715208) (lf 6375989323) (lf 6375989323)) (node (lf 135255098540210) (lf 792726998811541546) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043492070650799079562) (lf 1053947874981527616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802102669479) (lf 1053962171652587572) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 891789697939456012) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 7674737355146901635140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205138888510980100) (lf 3162443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517413499043) (lf 981879286967664664) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033746499) (lf 8486529204579442917448) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 1071939182068957206) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473609) (lf 9060401163) (lf 3288473609) (lf 3288473609)) (node (lf 15772000427) (lf 1026919681556774964) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 8781343808202534502408) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192090799) (lf 7453250307880231714852) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615582834835) (lf 98965106901044) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751766673) (lf 981894681472860204) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434569) (lf 7231790286609372577804) (lf 62127843434569) (lf 62127843434569)) (node (lf 2039929) (lf 882802289893998640) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 1053952273028038728) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719513) (lf 8412580088802280210486) (lf 106115288719513) (lf 106115288719513)) (node (lf 778273) (lf 7305658332095684329492) (lf 778273) (lf 778273)) (node (lf 3293463) (lf 999910174259609674) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 1071984268622544976) (lf 286725)) (node (lf 10805829783) (lf 1117002666804314123) (lf 10805829783) (lf 10805829783)) (node (lf 12953526453) (lf 981894682143948854) (lf 12953526453) (lf 12953526453)) (node (lf 729121) (lf 1044931880505704468) (lf 729121) (lf 729121))) (node (node (lf 13490004101) (lf 3244369) (lf 13490004101) (lf 13490004101)) (node (lf 15369347237) (lf 810731501582188568) (lf 15369347237) (lf 15369347237)) (node (lf 15235326147) (lf 8855473093253559795784) (lf 15235326147) (lf 15235326147)) (node (lf 136904835916005) (lf 7305631313796454940698) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731940489) (lf 900803493189844999) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 864791194482769974) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 720650713075810312) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080995317913796814) (lf 8781442902787499622436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 819742003801809030) (lf 1026919677798285323) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16174686353) (lf 9150485875051465343020) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 8191020978444014092300) (lf 16174948553) (lf 16174948553)) (node (lf 141303956300009) (lf 936845485422542896) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 4362346513) (lf 128657491288170) (lf 4362346513) (lf 4362346513)) (node (lf 12752076954) (lf 8486529194683838267446) (lf 12752076954) (lf 12752076954)) (node (lf 15504007363) (lf 828747003898052630) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887652990688889487364) (lf 3539301) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10847144912193109417990) (lf 8412580072309605793816) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1614019) (lf 1117021358502264918) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063176) (lf 101165405241370) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5570224147) (lf 94568469331975) (lf 5570224147) (lf 5570224147)) (node (lf 1062944631225090188) (lf 1116998271174115392) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698537163) (lf 1044928581165465608) (lf 14698537163) (lf 14698537163)) (node (lf 141303419363537) (lf 828759099599880230) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10330573015638421438472) (lf 119858982346806) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1466531) (lf 819754093999734836) (lf 1466531) (lf 1466531)) (node (lf 14094467220) (lf 720652912099065868) (lf 14094467220) (lf 14094467220)) (node (lf 17249018097) (lf 1071964475802632260) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 1053968765702455398) (lf 2617548835) (lf 2617548835)) (node (lf 12819292319) (lf 119859653034048) (lf 12819292319) (lf 12819292319)) (node (lf 1062977070778040484) (lf 747680007421476886) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 385035) (lf 3482023) (lf 385035) (lf 385035)) (node (lf 12416508041) (lf 1116976278525362200) (lf 12416508041) (lf 12416508041)) (node (lf 56630151028807) (lf 9150666053121420951658) (lf 56630151028807) (lf 56630151028807)) (node (lf 1062978719843958954) (lf 765699903489130528) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 86321931657363) (lf 14631010443) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 128657491460202) (lf 16040468655) (lf 16040468655)) (node (lf 129756332376260) (lf 1044939576281907208) (lf 129756332376260) (lf 129756332376260)) (node (lf 974899) (lf 8781532975879558823974) (lf 974899) (lf 974899))) (node (node (lf 1270031589404983306) (lf 900825487919087680) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 30239992635415) (lf 8486403092794760036404) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 1044931879968833548) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 130854232637528) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3195205) (lf 73735) (lf 73735)) (node (lf 29140078338083) (lf 864776900563173400) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197695649) (lf 119860189904968) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805324288199) (lf 855766398478565398) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695879) (lf 3359103) (lf 1695879) (lf 1695879)) (node (lf 1044936279761125512) (lf 900814493943660588) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933166964805) (lf 828744803935240200) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211047) (lf 8191246169420499304480) (lf 7584211047) (lf 7584211047))) (node (node (lf 6641530511650192507012) (lf 1026915279751708683) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124826914795126800) (lf 7084369473998944649260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448523) (lf 127552476348424) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 101166478983210) (lf 8121147447) (lf 8121147447))) (node (node (lf 87971467575444) (lf 1116998269764829248) (lf 87971467575444) (lf 87971467575444)) (node (lf 135802505322647) (lf 8855464075059188760628) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 936825694213242892) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 127556502880324) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3293467) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 125351037157387) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 8855337975369133785142) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 855765298966937620) (lf 1859683) (lf 1859683))) (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 99517413499013) (lf 8633886957998994522136) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161633475) (lf 125358956118102) (lf 14161633475) (lf 14161633475)) (node (lf 16175145191) (lf 7231871359099246788634) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805715081) (lf 83571944112152) (lf 10805715081) (lf 10805715081)) (node (lf 26941055082509) (lf 1026920781068402742) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 7674584199774221926408) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080995317645164718) (lf 999900283352629284) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13745439023113) (lf 1053941275965161479) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 1026940573351444524) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360086160) (lf 7305586270103599759372) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140754200477928) (lf 1071984266475061296) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 1597579) (lf 3309867) (lf 1597579) (lf 1597579)) (node (lf 106113677910169) (lf 131956026204272) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356211759) (lf 8634112154473037873206) (lf 35738356211759) (lf 35738356211759)) (node (lf 8634112179769926238370) (lf 8781343815899115896854) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9731940485) (lf 3457383) (lf 9731940485) (lf 9731940485)) (node (lf 15503515811) (lf 9150449835259330035736) (lf 15503515811) (lf 15503515811)) (node (lf 15369576645) (lf 1117018066544164964) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098538) (lf 936833390794637338) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161191059) (lf 98966516621364) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 1035937875927810120) (lf 3288719399) (lf 3288719399)) (node (lf 15772377291) (lf 8781442887394336833544) (lf 15772377291) (lf 15772377291)) (node (lf 132507057856689) (lf 891813892429758502) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520954929289) (lf 1026920779927552054) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387137825643986964) (lf 8633895980591412068404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 1044925282898968588) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 999907981276201030) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 6644097059) (lf 1117019160485757030) (lf 6644097059) (lf 6644097059)) (node (lf 175926223028272) (lf 1080969471202082880) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 828759098526138390) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 3424627) (lf 647215) (lf 647215)) (node (lf 11879620745) (lf 1080983767537811480) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 630578720528236552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 1044931881311010848) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537312403) (lf 126454307012619) (lf 10537312403) (lf 10537312403)) (node (lf 12819226791) (lf 1053967667600113764) (lf 12819226791) (lf 12819226791)) (node (lf 129756332327052) (lf 1044942874816839688) (lf 129756332327052) (lf 129756332327052)) (node (lf 1666396739890462770) (lf 1044943976341749798) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120407194837147) (lf 119859652853771) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512780695877238806) (lf 119858847727668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901705) (lf 101164465717260) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 891817185730150462) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 10773132750418740527108) (lf 1026906487148806168) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231119008) (lf 1080973869248593992) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 127008828350631) (lf 891795195497594902) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 3473791) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 10994466657705893576714) (lf 1053936881274535980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964745) (lf 675614716802023432) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076833871) (lf 1044949473497317408) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 47830836387863) (lf 1080958476085461003) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 8412535047308448284716) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893198023) (lf 5903624713299868942348) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 1071984266072408106) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 119860190306376) (lf 1302559) (lf 1302559)) (node (lf 9076626847213796245654) (lf 9150620987438333214772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 7305586274501646270484) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195157) (lf 936857580050448454) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 128649974693899) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 1035927976699150390) (lf 136902151184537) (lf 136902151184537)) (node (lf 6778806307) (lf 8191246162823429537812) (lf 6778806307) (lf 6778806307))) (node (node (lf 221195) (lf 3440993) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 819738700836945944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530236715075) (lf 136354072559702) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175145189) (lf 828755800259641370) (lf 16175145189) (lf 16175145189))) (node (node (lf 14027071633) (lf 1026904286984699928) (lf 14027071633) (lf 14027071633)) (node (lf 1351106279510409228) (lf 1116992773615976502) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1044945627757707400) (lf 828753600028393480) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317723713616) (lf 7674737337554715590692) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 48929945346057) (lf 1080962874132037639) (lf 48929945346057) (lf 48929945346057)) (node (lf 3691405331) (lf 1117012565899018284) (lf 3691405331) (lf 3691405331)) (node (lf 1794259) (lf 828747003226963980) (lf 1794259) (lf 1794259)) (node (lf 140754200363192) (lf 104465953390654) (lf 140754200363192) (lf 140754200363192)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677861009) (lf 1035953267681312868) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592287) (lf 9150639002936354357302) (lf 4362592287) (lf 4362592287)) (node (lf 195719848542244) (lf 720658409657204758) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 95118293049477) (lf 3457387) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005875298467) (lf 8486403077401597247512) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571875973) (lf 1080992568060018794) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245291) (lf 738678305724858400) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013756563) (lf 100066028249142) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 14631010390) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478159274122) (lf 936849886690279432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419117745) (lf 999900283486847014) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101715631349909) (lf 1053942377691824182) (lf 101715631349909) (lf 101715631349909)) (node (lf 169328347742228) (lf 981890283963154484) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 828755799320117260) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 111063023157322) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 1117021359509012586) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389105) (lf 1080983770222166080) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 882806692101259286) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (node (lf 15637717129) (lf 8855464059666025971736) (lf 15637717129) (lf 15637717129)) (node (lf 127007083520195) (lf 7305577260705321746440) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941733) (lf 101165807894560) (lf 1941733) (lf 1941733))) (node (node (lf 10537345173) (lf 136349911810059) (lf 10537345173) (lf 10537345173)) (node (lf 1450033) (lf 1080990364876013670) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 8191246156226359771144) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 999890383050309670) (lf 1859795) (lf 1859795))) (node (node (lf 10671579283) (lf 1035933476472012864) (lf 10671579283) (lf 10671579283)) (node (lf 105015777091735) (lf 1080962874132316212) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601495359512) (lf 855760900920426508) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3178765) (lf 127556100227134) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 11611185315) (lf 1116978479696379928) (lf 11611185315) (lf 11611185315)) (node (lf 4765294659) (lf 1053962172994764872) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 936831191771381782) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473613) (lf 10470088715) (lf 3288473613) (lf 3288473613)) (node (lf 129204361732267) (lf 864790094971142196) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852041) (lf 6272586614173472079880) (lf 48933703852041) (lf 48933703852041)) (node (lf 110620845065368920025317422) (lf 828753601907441700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546404981246148614) (lf 864790093561856052) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953460909) (lf 7379562415175108132908) (lf 12953460909) (lf 12953460909)) (node (lf 16040714439) (lf 6493920523659648335884) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 999900284157935664) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375612447) (lf 1035937874518523976) (lf 6375612447) (lf 6375612447)) (node (lf 12416639157) (lf 7379562420672666271798) (lf 12416639157) (lf 12416639157)) (node (lf 122610177917086) (lf 7305649324896429572116) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211543) (lf 127556637098054) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 4362346527) (lf 125358956118027) (lf 4362346527) (lf 4362346527)) (node (lf 12819194011) (lf 1035947773277290550) (lf 12819194011) (lf 12819194011)) (node (lf 15772459235) (lf 999880487445659668) (lf 15772459235) (lf 15772459235))) (node (node (lf 1269899) (lf 3375461) (lf 1269899) (lf 1269899)) (node (lf 56628540203047) (lf 8855256894083166552088) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 1117018059967332438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 7453277323980437848090) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1543675923) (lf 1053925885017407512) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 1026926278626541632) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486230763019452426) (lf 747672310840082440) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 202317723467824) (lf 999889283538681892) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 48930482233353) (lf 864791188308672523) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170899) (lf 8855491092258906521644) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 693631314334793740) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652382) (lf 936856486981271620) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 2483101701) (lf 2483101701)) (node (lf 864779649745649808) (lf 1080989262411497479) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575607) (lf 8486403099391829803072) (lf 12953575607) (lf 12953575607)) (node (lf 128108474425541) (lf 738672808166719510) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637733541) (lf 119856968679448) (lf 15637733541) (lf 15637733541)) (node (lf 15369543813) (lf 8855473108646722584676) (lf 15369543813) (lf 15369543813)) (node (lf 129207851638955) (lf 747685504979615776) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29138736029715) (lf 109961632350219) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 131951865233494) (lf 7449600047) (lf 7449600047)) (node (lf 13624713357) (lf 1071957875511640072) (lf 13624713357) (lf 13624713357)) (node (lf 9445818464107209818288) (lf 8191210143922015158310) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 828746454143238280) (lf 1116992771199516683) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 828761849185206420) (lf 8855301945472603127860) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215052822) (lf 1044928581433901068) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3416479) (lf 127557308973136) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 1117024657037197323) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744817) (lf 8855464081656258527296) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643271) (lf 999900282413105174) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433739) (lf 3539321) (lf 1433739) (lf 1433739)) (node (lf 15637880969) (lf 9150666008041444212760) (lf 15637880969) (lf 15637880969)) (node (lf 1035941177416278150) (lf 5682272789415183171592) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856929895) (lf 855771896036704288) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516339626117) (lf 900814492534374444) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446957) (lf 1117024659453182064) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 8781559980984648679432) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 1044931881982099498) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397525) (lf 1053947873035026443) (lf 88521223397525) (lf 88521223397525)) (node (lf 135802102669463) (lf 1080983769416859700) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489244874) (lf 8191246158425383026700) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326221) (lf 891820484265033796) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205143286557491204) (lf 3195211) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125905692565667) (lf 8412490000317058220056) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570650179) (lf 8634103157169387765832) (lf 5570650179) (lf 5570650179)) (node (lf 9076843046387410583718) (lf 1071984264730230806) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957257) (lf 136348502523915) (lf 5435957257) (lf 5435957257)) (node (lf 11745452195) (lf 1035926880811532340) (lf 11745452195) (lf 11745452195)) (node (lf 128106595147973) (lf 6125039683181291503624) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192058063) (lf 765702102512386084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 100615985504407) (lf 98965375336500) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607917) (lf 8412616112101741101100) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965257) (lf 7305577262904345001996) (lf 7583965257) (lf 7583965257)) (node (lf 206716307161176) (lf 8781532981377116962864) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228112407) (lf 1053952271081603083) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 8486367065097252634678) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376071249) (lf 747678907909849108) (lf 6376071249) (lf 6376071249)) (node (lf 3326231) (lf 127556905533514) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 127558247759960) (lf 548869)) (node (lf 12819112095) (lf 14630838358) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703129) (lf 8412616117599299239990) (lf 106115288703129) (lf 106115288703129)) (node (lf 663585) (lf 891813891221798932) (lf 663585) (lf 663585))) (node (node (lf 10268844169) (lf 3342673) (lf 10268844169) (lf 10268844169)) (node (lf 12148056197) (lf 981883685014241304) (lf 12148056197) (lf 12148056197)) (node (lf 13624729795) (lf 8855491107652069310536) (lf 13624729795) (lf 13624729795)) (node (lf 128108608659657) (lf 7453205266386399789082) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10805715085) (lf 900803497418096664) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 900819991501799478) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 8191075019440519381000) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080995317913796782) (lf 891813892295540772) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 819742003734659206) (lf 1035926877187244039) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132504104607889) (lf 119858310856748) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027399313) (lf 1044916486805815308) (lf 14027399313) (lf 14027399313)) (node (lf 141303956299961) (lf 999895880608448560) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (node (lf 10625612834976808763408) (lf 128657491050507) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11946770586) (lf 8634103147273783115830) (lf 11946770586) (lf 11946770586)) (node (lf 15504007331) (lf 7305604289999667413014) (lf 15504007331) (lf 15504007331))) (node (node (lf 1206973497100812292) (lf 3359079) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 88859811120685952352403462) (lf 8486367048604578218008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369543875) (lf 1035953273251348580) (lf 15369543875) (lf 15369543875)) (node (lf 1925227) (lf 999900282681540634) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 94568469331979) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693858444) (lf 109961632464968) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15772278987) (lf 7305703361494888349704) (lf 15772278987) (lf 15772278987)) (node (lf 141303419363505) (lf 8191147093527231856678) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929301) (lf 119858981683211) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466515) (lf 981884786404933684) (lf 1466515) (lf 1466515)) (node (lf 14094467220) (lf 1044923083875680268) (lf 14094467220) (lf 14094467220)) (node (lf 17249018049) (lf 909835988728627270) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 1053968763756265483) (lf 2885984291) (lf 2885984291)) (node (lf 864796144030826654) (lf 1026926274868330560) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1044961022799544484) (lf 8191102048734865047574) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 385031) (lf 3539313) (lf 385031) (lf 385031)) (node (lf 15637880999) (lf 1026940572009267224) (lf 15637880999) (lf 15637880999)) (node (lf 56630687899719) (lf 5460866824533992112136) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177963) (lf 1044928582776078368) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516071190675) (lf 125354795655268) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 131956026343536) (lf 11745452199) (lf 11745452199)) (node (lf 114362766885004) (lf 7305793433487435923464) (lf 114362766885004) (lf 114362766885004)) (node (lf 811091) (lf 7674737338654227218470) (lf 811091) (lf 811091))) (node (node (lf 1270031589404983306) (lf 105562176667712) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 34638307581975) (lf 8633977045384704884788) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 891813890684928012) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 127558248497246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 900805697582202904) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197630113) (lf 1026930672914841672) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608413863) (lf 8191210135125922136086) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 1044936280432230536) (lf 94568469676076) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 40136939708425) (lf 7010438362724686807048) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 1044943975939096608) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 1035922481355735084) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333678096) (lf 7379517379178834346028) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448519) (lf 1071984263790706696) (lf 14027448519) (lf 14027448519)) (node (lf 974951) (lf 999900283755282474) (lf 974951) (lf 974951))) (node (node (lf 87971467575436) (lf 109956934729735) (lf 87971467575436) (lf 87971467575436)) (node (lf 7010591510958326464662) (lf 9150611980239078457396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 999876089399148556) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1071984267817238596) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3326235) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 126452897726550) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 9150485880549023481910) (lf 136901614280857) (lf 136901614280857)) (node (lf 6913040483) (lf 7453376399873705295892) (lf 6913040483) (lf 6913040483))) (node (node (lf 7379382255801213173892) (lf 3178841) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229502117) (lf 8855247886883911794712) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235375299) (lf 126458467762262) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 7674593216869081333786) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456905) (lf 119856969080856) (lf 11879456905) (lf 11879456905)) (node (lf 1351106279510458404) (lf 1035927980323160118) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1044949476249747652) (lf 738665111585325064) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1076488969238724782) (lf 127555698196516) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 48929945346069) (lf 1053941277911760948) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187619) (lf 1035947772606201900) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 675616915825278988) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186360) (lf 882809992917844030) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1335443) (lf 3391789) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 136354072682616) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356211743) (lf 8855473083357955145782) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 828750302432985110) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3539303) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282355879) (lf 900803494129762328) (lf 12282355879) (lf 12282355879)) (node (lf 13490495621) (lf 1053968771272491110) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545428901930) (lf 8781587012478017601562) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403111059) (lf 100066027552775) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 1053952274437324872) (lf 4228259887) (lf 4228259887)) (node (lf 120410416439491) (lf 855785093397463048) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507057660081) (lf 909828290939273254) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715631349911) (lf 1035927978913873974) (lf 101715631349911) (lf 101715631349911)) (node (lf 169328347856932) (lf 8855256909476329340980) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106488855) (lf 828753600296828940) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 127556637884486) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 1117019159478976523) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028256) (lf 1026940574693621824) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365607) (lf 792716003695263766) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637815461) (lf 1117012564556840984) (lf 15637815461) (lf 15637815461)) (node (lf 98531217821732469624815622) (lf 5534689829625983565832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 855785095008075808) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147925139) (lf 128653330300939) (lf 12147925139) (lf 12147925139)) (node (lf 16040452263) (lf 1080989265364385892) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 8781532959386884407304) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 8781541983078813581350) (lf 2023651) (lf 2023651))) (node (node (lf 10537361555) (lf 119859653468224) (lf 10537361555) (lf 10537361555)) (node (lf 101717107957927) (lf 1026919677798563892) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 127555697999884) (lf 5973286937) (lf 5973286937)) (node (lf 3260681) (lf 8191246185913173721150) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 10773348927599370608674) (lf 1035913686403563544) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231053472) (lf 1117002666804428872) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 135805726941383) (lf 8191246163922941165590) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 1080958479038808108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 8191029983444245594120) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833839) (lf 999887084515426336) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 47832447000599) (lf 1116987274648551468) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460911) (lf 8486322023603420708908) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 6051198665889813790732) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 891813893100847152) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 119860189790219) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651826838) (lf 8855491096656953032756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967062686) (lf 8191029990041315360788) (lf 14967062686) (lf 14967062686)) (node (lf 3227925) (lf 1044949476047454278) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 131950455947350) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 1053942375477067830) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 1044943975133790228) (lf 7181492323) (lf 7181492323))) (node (node (lf 352267) (lf 3490145) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 981884784525885464) (lf 1368103) (lf 1368103)) (node (lf 1459221259681833026) (lf 1035953265466703958) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 136904835899593) (lf 7453250302382673575962) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14027202705) (lf 1035911486239457304) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 900825489059938368) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747592) (lf 7231871349203642138632) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 202317723713584) (lf 891802892078989348) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 18143619751945) (lf 1080962874132037643) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282405043) (lf 8634103141776224976940) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 7010456379322219577356) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 999903583229689918) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 7084274890716363292816) (lf 1035953265466703883) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228309039) (lf 900825484362317888) (lf 4228309039) (lf 4228309039)) (node (lf 1603336999258325028) (lf 8191075027137100775446) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10537246853) (lf 3539307) (lf 10537246853) (lf 10537246853)) (node (lf 8486322024707295297670) (lf 8633977029991542095896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1876165) (lf 1117021365079048298) (lf 1876165) (lf 1876165)) (node (lf 130307900137643) (lf 1044925284241145888) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161240211) (lf 105563586355264) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 125354795368534) (lf 7449468971) (lf 7449468971)) (node (lf 14027415749) (lf 101164197281800) (lf 14027415749) (lf 14027415749)) (node (lf 9445818464107210014928) (lf 127555698212902) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101715094446217) (lf 1080963975187660854) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 8412580087702768582708) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 7453250294686092181516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 1071967774337515594) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 1117021358502264843) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389089) (lf 1117012567241195584) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400238163494748198) (lf 891813891356016662) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 12416589961) (lf 9150611964845915668504) (lf 12416589961) (lf 12416589961)) (node (lf 927851487757353094) (lf 7674512142180183867400) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906676909) (lf 999900283084193824) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 810742494416699403) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695688749) (lf 1117019161895043174) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449747535) (lf 1044943974328483848) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 127554489614374) (lf 1859763) (lf 1859763))) (node (node (lf 14698143899) (lf 1035933474257109003) (lf 14698143899) (lf 14698143899)) (node (lf 135802505339063) (lf 1026940573888315444) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 7453376395475658784780) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 1071961172301512766) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9739988966106397196292) (lf 3424585) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 6641602569237720039448) (lf 12148056227) (lf 12148056227)) (node (lf 5033730115) (lf 1080983770759037000) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 999881586957287446) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957261) (lf 100064618266635) (lf 5435957261) (lf 5435957261)) (node (lf 11611234467) (lf 900818891990171700) (lf 11611234467) (lf 11611234467)) (node (lf 12101460473106039095364) (lf 7305604282303086018568) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507192090855) (lf 7305658340891777351716) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517546408279848181766) (lf 864790088797028363) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 981890283426283564) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 828743704692031500) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 127555698294832) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 1035937872303685643) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974297) (lf 864791189785149494) (lf 101717107974297) (lf 101717107974297)) (node (lf 778329) (lf 1044925283435839508) (lf 778329) (lf 778329)) (node (lf 3227927) (lf 1071965570348023878) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 1597573) (lf 1597573)) (node (lf 35736342700049) (lf 125358956437604) (lf 35736342700049) (lf 35736342700049)) (node (lf 12013887643) (lf 1053962171786805302) (lf 12013887643) (lf 12013887643)) (node (lf 15369789635) (lf 127553281654804) (lf 15369789635) (lf 15369789635))) (node (node (lf 1400971) (lf 3391845) (lf 1400971) (lf 1400971)) (node (lf 10846928735012479320070) (lf 9150404799263056248856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1459221259681832964) (lf 1053968763756265558) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16712081641) (lf 855785094605422618) (lf 16712081641) (lf 16712081641))) (node (node (lf 1812111379) (lf 1080947482513244184) (lf 1812111379) (lf 1812111379)) (node (lf 792728653582860428) (lf 1035933477881299008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1486246156383641610) (lf 8191102041038283653128) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 132507192107241) (lf 1071984265669754916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330320810210796666888) (lf 900819990092513334) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1499315) (lf 9150638997438796218412) (lf 1499315) (lf 1499315)) (node (lf 14161584277) (lf 8191048000041778364428) (lf 14161584277) (lf 14161584277)) (node (lf 210014640652350) (lf 107764488273988) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745617040) (lf 1080989263955099748) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575599) (lf 8633977051981774651456) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425509) (lf 1044925283570057238) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (node (lf 12416589991) (lf 1026904284635775000) (lf 12416589991) (lf 12416589991)) (node (lf 1630279) (lf 8855491123045232099428) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690250) (lf 8191102054232423186464) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 29138736029701) (lf 10470088790) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879702699) (lf 136349911810134) (lf 11879702699) (lf 11879702699)) (node (lf 15906513093) (lf 7305766411889671651336) (lf 15906513093) (lf 15906513093)) (node (lf 9445818464106941382832) (lf 7305793449980110340134) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 828750302635278472) (lf 900825483422728199) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 99517749035156) (lf 900818887292551220) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038389123694614) (lf 828759097855049740) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3449251) (lf 1071971072872398928) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 774704908015599640) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744801) (lf 9150611986836148224064) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726957799) (lf 127555698081814) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695883) (lf 3187075) (lf 1695883) (lf 1695883)) (node (lf 828759099600830600) (lf 810742501396086828) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035941177349128326) (lf 5903633718300100444168) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211051) (lf 1044942876427452448) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537312389) (lf 900814488306286603) (lf 10537312389) (lf 10537312389)) (node (lf 62125695672337) (lf 7379508371979579588652) (lf 62125695672337) (lf 62125695672337)) (node (lf 6375989319) (lf 936823495189987336) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 891813892698193962) (lf 991351) (lf 991351))) (node (node (lf 88521223397517) (lf 1053947875249963072) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642841239) (lf 1117012566435889204) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 1044943974596919308) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162383) (lf 1044943978355015748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205143287027277830) (lf 3244363) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125906229436579) (lf 6715425574329711493144) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 8855464086054305038408) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 6125039693076896153626) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288604689) (lf 85772108619800) (lf 3288604689) (lf 3288604689)) (node (lf 15772016811) (lf 1053941279321047092) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 828750301493461000) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058031) (lf 1044928583044513828) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6715326495144419672198) (lf 119858848129076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833297) (lf 8486403088396713525292) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226540187664) (lf 7453151215494289850380) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 25233924214) (lf 7674737344151785357360) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375596055) (lf 1080973870792310856) (lf 6375596055) (lf 6375596055)) (node (lf 12416639129) (lf 8633941017687197483062) (lf 12416639129) (lf 12416639129)) (node (lf 6376071201) (lf 7453250299084138692628) (lf 6376071201) (lf 6376071201)) (node (lf 3424537) (lf 999913472794493008) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p37439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c89d5187a1f21f228c2c8c710c2217c2295183900e21b28c0c3ff07d145fe83a8680a2fb01c4280866709b945ee2f48c90a21b443406750dd866643728bcc86d10fb238443e5177813e0cfc07647df80ca033c3ef88df0f9201ec00290dea2eb0dfc076510f822608e2437c0cf221e05ca3f1c0cf0fbe1f8c46f88cf0f9221bc03c8007099545be06787df0fc6237c46787c910de45bc2654535814214d28b9c071068203b28b5c1f9012a45aa8b8c7130afd45be003807aa2db0f1c877516b82460f1c89d5169807202a28b2c55100ca11ec8b2516780ca459627584cca1cb439406747e98fd2033a8b1c0cf0fbe237c3e4807aa2c301940c88172a2bf1f7c06750dfa1be0a82435c86b11be218c24c48cb91c6232c3a6512ba25620828adc06522b545763e6883a80ff019403f515b807a01da88dc19101f20cb4877c0652236224c410829f001e0014877511b80ca1f443fd911aa21b443415248539172214a8acc7f7101143ce00a80cf21e61ec2416c8931059219e4678866a2af0944191487590ae21d25cdcb9b019d1f863f080cea1eb033c87a81c4a2ab453c22948139026089a8a9c7cd0fb10bb604b82eca2a320b4895c8930fb50c7604d8109063a44aa8a7c8d510b9453644987b6a2971d7c3bf48d591ae23523f3c7e7019d41b60c583b0904b20948368362a29343041d751478ed217a43d05105820e4412472c8e711ca431a8a2c56b01d920660828818a1ab035406d90d4a28701bc10883d502fd450617780cf21e6209a89fc8df10492076467881c9027204c3e6c8cf0f9944c60349130a27b0644113513b80ce033c8878178a273024c18680a8a26f0ebc89ad0c10efd44ce413911506c941860279060a26300ec03b50c3a1861dfa3ebc8e10fad20de41b8364a25f408c44e50e78e9a439c44e512d89261682895c0570179447e04b80690492447c177881b22532384413510da21a2072884c069223d2e6e3ef88df0fa9206604d804d01791ee636f8b9a8f5f206441087af0f721f244399108a24f1f8c0675109a21201ea892c0cf099a1f8c891c8cf10dd4486410889310e5447e12482a0a23b11ec2da84d2a23701dc0018170a23302941b191178fae44564708838a2270284888c56501d9442e88580ce8fef233c3fb510f8fee443646787e2a2171f9482e8170907b1ee441e5109800e1332883c4a70c85441604d81e321a9440e46f87f2a203019c01e80f9032243fe03b90d7819e435c3e4480b9172202a875d0eb103143f60fb8170a1f7237c40c480791c2201a87cc8df10d543de06790f5900e43ce47087e0a1cb43943f350f1824e05fa3fcc7f91172207a877c17100ee43b63f990eb91be1f22874c8e10fd9439e47388c8a0a3028482850e5853e438e3dc8820a1c323a4458c8e31161437e41080cf0f721f9a86ec249053d436e34d8642a1b30d8c41bc0cf106e435e46f87dea1ab015405e48c388021e3a3e0c7c11185434e3af87c70f3d434625b8642a19f12c42d050278ae617d2427c75f204d1f163e2884e84b7096412d875a875b04ec13183ac8f8f1f1c47250cd81621532865c7610ef9432609d81b8a18f1d7c3d050c58f02430e1d890c191a621064718840a17f165485a47bf91aa1efc42e844c9117222c3e3c7c711a21e0285ec355089942ee3b684c70b6d42e61cb83baa16f16542d150b589561682859c13b07611ef63de8841076242c609d85a2a15f1dd43d383fd0f2142b63d2869f0f1d1a2e3d2868aa1571d7c3c050a98d461e4a853d055006942963b587a0a13b054c84e50a38446113a850c8591093239c424509f81d617ca84ec399081e0eea84dc1550b45426607584469087210c22787bf10b9425e47288e7107d424e2059092a12b0e341d850938732056c1dd4ff18dca131c7f848cd82de0f2a400c8cd0e991f0e3e188008d171a2c3c6469d8d3a1e32848c7bf109a0f2a847c8e7111542362118425074a0c0a845d0890eb50e1e46b884286e70e1c1b980ec8e3f1c7c3cc5089805e00c43165087846602c40f3508586c2087c2295083868e0c0a840c6d5096e151283fc6cb0a5a151283ec79d0e2a41ee47288e7117941e63b58431079141de2118427013e09441a48302a0eb02842b684870a6941ce20283b8a0e3049c0b2506f903241b646f8836a0d7035406c85f0a0d315cc833c2130bd9419606c80e90471418e2748d5689af01cc26b506180da04340d9808ea0bf21c482ec8b90ff1416e26c865d8cba19943ad505987320ee282bc0df01ca00d282ac25304aa1d6a829c0730ada135a828c56f0a6938562bb80ec9bdf38746f785af1c29413e10485eca09b1e9c3ca504b8ee61e4a824c10d040a06b411c424181a6038411e423b8482035411d50478ad21632822c0e70479410e0898388a0830d14386503f8ad2163406a85f08bdf159c03984fb08fe13622f5c5ef01d217aa81ec209207715a42f8503980da0444284808ea06f159c28184d6a06b1dfc819c6352063234c44fc8e3113d40be36c8798a05b1d643a883ff05660fb2815c7590ea2082c10683eaa05301740f550278efe1e7c812c8d12047239c47250218ec6172c3c0501f88061e4280ec13703b5406e3b28780a033165c2cc8034a02f1d141d7501586ba1c72809c257068e0ada808c5c30b9a30da807c5c30b9a300a806c35d061d) (ReplayFast.packedGroup 6 0x14b42ee528983a6177a943c7a9070611c2942c7a90f314a0e2498632a503057c2d3527f8c42187c01a527d8b2a177293dc099012e1aba8bac36d22e949e68a7844ea4ef05841df527586ba0c42939c835062549c625b85a0a4df0bec360526d85f61082935c251060549a604c809724c1499e46a88b2a4cb0dd4235526391aa1e02930c6110d61497e03488732246438c893800b0541497604c855d10f5496e04d810701d94966266918700f5495e10481151735495603385b5119e417c0bc52538c461afa928d18700f13dee27384ed1ef546b609791aca49f1b642a545d78bae4072926c0d901ae4724925c6230e1549261ff8186a48f07f41e38170a48b11fc8fa51fb8d9247ea899c307048e44ca872c09500d20ce40fc90e4a487081c11f5241842a17ca8dac0bb03cd19be31591b48cd319a4337875aa47f16542f1523d8c5a1d6a86fd0df221148ee2c28388a4730d0c1c45237840e08da245c48b09121d6a91ac875099548ce04b833521e948c687582a0a45f0f1c08e90dd0ff205c2916c4670f3148ae2b384d8a45311743cc52278956023a912c24522b643ac14f5223872e0ee2910c4fd09b1487e037821101d9473619991cca43b06ac0b247278da21c9c3cc521b8d961b1290cc61d0c85485e1ba8818a33301bc8cc5215807247ca397c7350e5e1e62909c60f0c714846078803900ed483e223920d873e109a905c44101d948261a182152321481e36887989c2b085470a52058e1a1c2c901c6230d89480623a84ca8df31be407651ff824e061a8ddc21100de46ea8fec577239138561a88e14a3f7187436251f98c4619f28fbc6c70d8947d62b984d6a2a303fc0209150a3e7446403b5151861245428f8c56709ad47be1d7884110b611328f6c7f9054d47ae39581070b191cae398872b0f3147a62f185f4a3cf1f248d751e5a07216a28f1c5b502f1478640381c6a3bf052c13b8034a3bb085489051db82821ed63f887b4a3b31b1430e862b0529475e23f84dea39b09248e651d58c9a137a8e9d055052947463e6807aa39f11fc26c512981f613d489451cda27e0bc28e5c74d107d47261a8870ca38f11d426651c58ace137a8e1c6cd06414706108812702fd46fe09690b4a2670cac89982eea0c71b2c3cc4883a0c6220a8cfc1ef0076204a8c9c03b0fda01da8b5c6cd06454546052915105dd45a63f78140904b025c18382471049459e08a8238a2c3217c2274485890a120c3ad515f80ee43b487e51298e26155c2bf512186a2111a88fc849107d44763d28794a2370cb482dc0f500860c3482d51198f9644363eb80a687df064487e43e787ce1d4c1f75101a242133286fc81b20c744a417848258656209282dc09322311f9604987e48153024c05448e780d2437a471c06922192386039905a8f5f01ac3d748df83e2440246bc33922d5233e2ad911c919307c48cf48c580e6464a45dc1f122c122e60f8911a916b154c8b348ad812645a2455c333223d229e27a906280f7019403d407780ca01da03ec06500f901e60328078853f01a414f42ef812e0bba0e3c095038d133e03584ce899b01ac26640a581260292265c06b0995134e03584d289a301ac26842a380d20a8a153c069054d0a9603482a482f3019c0bc417380ce05ca0bac06702e905de033817682e3019c0b8451d8132147228fc0990a3d029e04980a68157024c05542f1812e0bc2290c0990a41200646b88009143235c455488d91ae223243bc8d710ed213646b884c8fff235c3ff489991ae2282417c8e3105d1ece46787b28fdf233c3f7487b91be457a3d6c8df0f59218646f887a90bf218442f484790c2211a41ac8611069200e4308802912f226444b48a3918a22d2449c8c5115921e6462887891232314451474d91ce1d3242bc8e7114d164e42b85929113215c448488790ae221a434c85710d1219644988ba902b22e440a47b191c21ec240bc8e110c91eee47088168e9b23243a645939112164a00ac7bb00291ede3db80148f6b1ed400a47b38f6600523d8c7b100291eb63d68014902703e40328812a1bb01a486e50fd8246019c87e41c583de07128bec56722f9420e04f90828d3b1e9434e503780e640da8dec115208d0ade03882b68607027c18144d980e613620bfc06f02fd06160378184830f01bc0c3408f80da023a05ec09b0179060e0378182830301bc0c0501d813a40720edc09d03b5136e03984da89bb01cc26e468b8ee61a2a829c48720a5404e0389012a3770d448a251b98daa1e628dbc06f040a06bc0bf4813902601da878c20500de069c87841c5812a047c0e251b58c5200d28d9c03b226303ec89887ed8f9623843f68140a3630c4c4228833918a20ca8d7c0fb226146b60378205035a05fa8d5c6d9064146a619780ff08960d8a88ac1310851209641282f0904f445441351a78db2151226fc07309bd4696186826c90ab224c42a51a38bd22e1a440c857110146862c28544900b237c402514d812603d418680430149208600a914d1041467e08e818b02e1467604e820f2321466e0948034a3330814076503980a640e28cbc34b0e1d1f9618680f521b10a8603482a0819f1f94067519580d20f1c8865193822e159c0765191822e2e6e2b480ec81532e6c054518f86de03b28c6c37101d91fc645c87f0a317112c11347f38fe6237c3f58140a313)) (q (ReplayFast.packedGroup 6 0x1bc0368d6319de16bc6aa4d1fa7ce038c070806d1a3e391c6b193ed138e4fbc4868403088e4f544d153ef81c2034c0368189044608fc68353ed80de01b4677841507fa24344d1819327aa115c6834e47a7ce104c723524b8cfa492c33f4e4780de4f9c07180e1138e391c9f6890d0806111c4d184311ccd4fb607080d300de0624111823f1c6d391e4e393e701c2034c20b823f121a088c0ca8eee9a3f01bc07180e100e201b47aa8d1f1c8e065448684150806271c22389a308623cf29f3c06d27ca34e49f293e6a7d71d9c9f4c6e520f94f9e03780731f823eb472e84ed0b5e27a43518fc6a7cb03949f1c0e10be54f8669b819319c937c66f893e119a201bc036818b19c94f860378df100da33fa6f8cdf10322065c6f54df19be2063471753df854e1fe40bc53dd8f324f6e07280d30da216329ecc0d301ca4f5e395858ca7ab01bc0368cef078e350a9e9c07100de1dd41cf83eca7a310c485293cf889a4f3642f88f0a797074c0f253c990820ec29e3c35505c54f16483822313814f0e038806f072e0fb29e0c61b0cf94d6e07280d326b54efe3e7887109d6132c0038078a77b0cb447347af8f5e0a829ddc7550eb209829dcc39f08454ede23a84e509954ed612291d186760a82442d1d111094ece0268105011d4ec600f8027005a00cc2d2d0190b494ebe2a893ad8a3a1264433887ea757415c26c53a98aea13629d3c7010c4619da9d2c0d901ae1c3a9d1c1f7024605e29d0c06703fe1f9a9cfc48f0eb54e7606980d10902017401a539b834e060239fc333054d1cee39d87970e7d4e660fe8178a72f088c9cad2790f054e4e0c083f0a72301bc0c0802901d94e3e469889f0c65471628a91c50a314e363ba84010f214e2e3088632a7130fdc85c5387a70e224431a87430e921dfc86083b2a70f211446c83b3270b1d143bf5383840e4bea9c0c6ab21c21e729bfc52d0a951a1e30d8686a6fb0e1c44c92ada55a0ec29bdc7970a4e15229bcc6df0c22275c3555377873a053c1df53758db202ec19144b5894612d401a53738862113a901c0a1013e480a9b8c46b26df0d5438b536d9e423cbc3548f38a6d7226446053698ee61e3e3d3878ea6cf184431a92b1a56222929b2c09b013e1b5c1478324a6c712c428a5231a46201ea9b0d08f0b711a1e3438642a6bf028404e85e0a6bb1dcc3c7535b8e4616329acc6a30f1d4d5e04681bea6ab408c3cf5353851219129a8c635269f2244422534b8136027c1be934a9c1b026c04e81e89bfb184431a4cd399a606541e38dfc99a7334c0ca8e0c919b1dc4466534d8142027491f465b8cb61d6a9a5c6d306454d263b29348a1234244475534987961e043e288dca68f16342a452ed80724bb403c5345846211b29a1c09b013a079a9a0d0ed02e1097612e825f0eb54cfe04b832b0fcd488623f9220a67b157423d865109a54cee091886ea67302642ad887aa66f0ce41009126a66b091413653338ece1e7a998c113265f081c076532d82264cae10480eca65315d426e48e591ca2342993d00b1eae19447fa53258c2240d2991c63b264340c43bf531f8c2218e298ed2670d594c6e38b93198f82236298bd27920354c563078617184d494692884caa627360c0ca8d68a62306340cd8e4ea61f04540838d80a61b1aa4899530988ae081c984530b89ea13c4734530981ae111a983c207260b0d0c223454788fe151a970c04325c145a68b487d8a607454c05253018daa190a97fc0f10072029a97ec04902814bee04f834901d94be636586c0a5ef03ec03b47ed89e61fb403c52f5823a048c6b552f38eb2168a978c7b10f954bbe03b92ed8f961f5c456486f80ce21ba8acc1f7038e45640b952eb80be00d2974c62525cf1ddc3ad52e581b2035c38552e386f61b640598322904f0cac1b1882705d90bbe1958247060e0bba970c30d222f029488b8364a5bf1c4c1b352dd841604bc0c352db8ae613724c5c56d13154b6635692d788564b561758420a5a70e1c42e52d1887a4b3e1cf8420a59b02ec0f552cb8c1e18d2964c655258f215c44e52c5881a0eea961c4132099103e20792c182a60eea95fc28107714af60ad840707754aee3d38798a5731b7c3cf4a238856451a48cc91914454aa62d092a78eaa190a48cd0bf123136961a484469b3b16542d04a4f8f4a481a525c6c70f3128462bb870c93ef1e9c20a87909317121c26c491992324a9c2d049698ea2168248cc98b12d21b6448c879893af18cc4a6c899116524664c58969255227dc5088a4f012a024c3d387a513ae292c2be894d0176055448c82230b9e36946f28d9d04064ade08a823e9317262c9544a378f4a1e624c5c493027612dc51b92b7131605844a652b78126025c134831310620e1c44c83b30e9218e295ac6cf0e814ace3c6874f0c894ac642383aea55f12ac2d452ad8e9218ca955c399084d284650892a98b464a9e2ca8a22a54b16542d352a38126025c93a43c1880e0f02950c0bb253f074c0f452998ebe187429685dd25321afa94ec595253712dc2d352998db6179c3ce5297871a10c41e55295896e16a2949c1d3252314b42f14a1194222532523c4b70c9128460b0898b02aa246451185950276026404b8a1111a6210445883b10e92074c3588a470bc528468108a10a51f0bec21346af8dbe1aba946c61d0d7d291e2968a46a517) (q (ReplayFast.packedGroup 6 0x335466c855f280e385c6948d5f19da3474081832d0b6a23ec16993a11a1e438c122829f078e350407080d3287206d4a054e1799b2138403684e91c6e06d4a254cd980e601b46a885fd1aa53356a15807300de335466c84f51cd606542d68e03921a105c2e68a1899b301cc7238fd31fda3e04169905b223618047714cd5a85601c4037943709da13ac7a98e751f0a0b4c70b8e031e35333ea1784f7199e335427093d919b1385e2af806303fe16d447d8cdb81f60cb443d886f0f92000c03b4cd999b201c403780631c2e50ec7c48f571cf214dc2a080fb065a07fc7fe8cdb1bd1385e66c807300e201bc0318f811cda3d24a1e80fb03fe0cb429b85411fd2376c66dd33900721f540534cd989c201cc2768e370b8238442ff8e17036a3b9a66acccf09ee138407280d300e601bca0f858d26b633542768e570b5a384266ac07300e201bc7d58e5b1e663f142da86510d1a283a667c4f700e601b46678d331a6e16ac7088d3a999f333c27b84e119aa38dc0da8cd90b563844a1f4cd980e601b4a244cd589c201b49ec8d64999f13dc039806f00da33546678cd90b6a336c708c4e101ca034c2c687110b9a4fc450c4cd780e6335c70d8e1099af01cc0368cd719a9512e2ff8d02a89317fc680543f80da17fc684542f89c20394069942f287e50ae039942b288b5114276944789d63ee2a22cfab288713d47d4542fa88650baa03c06d286e501c2748d60a8871384a20c0e501a650fe397858ca87b3f7c2798ff4a877139c2768fe4a86f13b4a1b543980da34143008d5ea85f0d54039806d05b250e4453943b285e3542a1dc4ed1ac150e6a03942f286f13ac80054358492239aa19c269076a4d3c31d51098666442277bca5b06ba27926d8c0fb00e601c477b8db1007a0c3497754318072457aa17c0731c8e0b647bf84f51f0150b6472914aa85701cc0368d331a6e13a469a542986ca509e3dd8838a84b355c2728d4ca8471b4c3cc54118a7e1e629f1c1d32771446e07080d300e606d411c823f03c6112488d8ddaa7af234c42090949fa701cc0388f491fa63d1a82dcf1709ea3c52723cfef09ea3fd2708ce1109ea384a70dc4ed09d6386a707c0e501c25062126c24d04961d326fac77d1bdb1d344684cd799b213a466b48fd843206e227bc06d09ee37b447e8cd89bdb347ca0848fd89ee347c6f6940709ee347ca028ded09c20394069806d2846357a409c61b0c8913de47e9425280a13846fa84ed09ee1e0c46d88dd112e217c30582d31c1e1cac4094dfb8a3a21f440d481381f201c40378e751ea63c6c0c881f1007a091403b88130f92112487d8dfb089a386619c916c9c1f03e407280d300e201bc2c68e751ea63c6c0c881f1007a091403b88130f92112487d8dfb05b23e126fdc0711ea601bc73a832d11720a841e18e4689ef37d427688fd09ee5094a0284e11a3e039406980711bf616347a982d31e3600f412282d91f0a03ec1968e03124601dc912841107fe1f2472390fb0541380e0388f53065a01bc73a80e101a606240c88ee9047208fc0f1844920b637926fdcdf511fa347c3468a4d098e28626fac4f71a3e37b447e940509c20394069807327ae3fb247ec4f70cfe347c47e8ded8b9a173c491815512a523f60398ff4912b4a1411f467f89da03949f1900689ef13dc33f84ed1c3d21de42083b48cff13dc0398e168cf719fc3a7867a89ef5094a0284e11a3e03940698073284e38442c6935b1c3250446fa80731c221ccc70180fb28521a3452688fd112a21dc27b84930b4e165451748fd91fa01c40398dfb067601bc6f6860b11be15743768a2f1c1e14b452a5429807a01c40398dfb067601bc6f68e1100c61e0c46d88970c1606440f8915b0f921f2c92e87d71c1e029c29c8d7c9beb01cc6fa5427a80a138427693d91c355096a0284e101ca034c039941f284a508c7dc542580e6507ca0284e101ca034c2768fa9284716349ed94218e621e62a0fcfc309da3ebaa0ec4e71f39506e395872f05cd37d61698df4a83342dc2f65405a80a13d407280e10be647ba6f9c07300de38cc0c68df2a82f4e3c3c154158ebe1e72a09c52d0d7d501668f9405282317342e08a18a80b501403680731aa5503e2ec85f0a81b1b6405d854ca817115c11f5409848a4ef2a03c06d1ac9501627584e901ca038403694038be6358aa00c4471a814ffe23d851ca67707dc99d53fd90820eba9fdc60f0c654fe6134863aa2d345a405353f7a7de34ca9e9c40127a54966009800524b14fd63678642a7e70df42384df180de01b46f853f18d3e285a4dbc57d136d4fbe27584f11f354fb63e490f909951e3e3ba83fd0f1d4f9e36b8798a7cb05bc73b51ef80e601b46b184eb1fe5472e2be891ea2bb0e348f74fd380e601c403684e909ea34627e8d1cb075d3f3e9a786329e974ac49654e6fa2ba0d92723c0e100e601bc73a8fed078e19447e891212005347e9f28d1e9c6f38dc2e285cf13d138de48385c11219347e9f3841300e238dc7aa806f1cee347c67793e701c603840698e47047e3bbc0c8840112060f1c2238fd29c6f347c9f38f4b1f9e105c677806f00e639bc27680e101a608fc71b93c500e601b435193d5895614527e7c41327cd3d2e9f384131a3e16bc677819527ce391c200807301c201c47a580e312060f1c2238fce9c8f105c9f34cef80e6) (ReplayFast.packedGroup 6 0x18743648644a2571c7498c8782a21b03ec3d750838eb20fb27f5c2190c153f4e87680789eff0e6421144cf88ea133a7bdc18523fe07027a6c30723513d0e2b8834b0d761c223d7d2590f5d1cfe124873e9d930da414a4ebb8eee136a641c6e50dbe320a723c427062e41da453ce471ac2229c6b24e47a86e391a6e0c0391b8139ae31d936b0e2d39a63fc81769c7b091419c829e9c7716542ef4e338eb61214708c62700691f1e3af87c69c0711fc8f84df38f521cf228ec4770a3937b633093a89bbb0444286808e9bb3095c8414dc181e24bba6d9c56f281d363e36586290a561afa6adc03b25ed348e24085a099d708442234707849e0ada382c70501d61c1a4dbc2fb064123de372879f11d6213445083c90e921952479c60f25961b94964489b8f76206a44ac059017921ae27780450aa611d42e2886b276d20b6029850b011d1fce3b0860f271e1dfa3f5cded0efd13de32891d0853301c403784e109ee1fac6e082990fe613b401d84e709d639147348e751cf2150416c8d8f1c9e03c49ad8e7b0ca20b4c71e913922564ed23f9c06f00da33b42748ceb19e2170470847c78f8e1e72399c7bf0f0519fe87182a0898707c407f886e89830bb4416933e88c3024c04c8db2853313dc230818d0fd6370414c84c10b6a225448644c18fd60a6423084ed09ee0634275811d1b8204ec038806f00da347c49181b90432182c44d885f0982501c7a9841113ca0b647c291af0f92440c923844e8983138407280d30b1a1cac33f429991e61fac23084ed09ee063414c943b0a8237a407892148533039406984e111e6163427b8461031a1fac27384ed023a01c439982991ef63d0c8d787c922063634923942c85331fac23084ed0f06236c44b80e511e613dc0c684eb0276038403880630a8242dc2f687f3098216d42618f551bce0a6430548f38fd6118427584ed09ee04ec07280e10fe616d4a0c8ffe8fe713dc230818d0fd613ac01d84ed023a04ec037806d121a1e0c0dc88db0432225c3f9860a88c313dc230818f0fd616bc7018dc0912b105c50c446189ee04743f5806d112a118468281f111e6154c26185591abe05cc6ad87f50a6e1f5c6a580491a4614e466648f3912a01b427b813b00de11840dc88f31a0a37043f58d6503e201c40368d1d023a039407082d91a520cb407f886f0b6a17cc6774461912a37043f584f700da26dca038d5f09c6154c6a588f708c237646ee811d00da018c88580930132333429e8d5a9bbb01b44db8d5f09ee04ec07280e103fe50648f7446180da1fac4db8d5f1b8213dc08e88950aa611840388d1d01c603841e183c7280123de038806d1a3a0cb447b4dd980da040c47bc2d91a511186038806d1a3a018c23084571a5235041968103078e07f488588f307f623da6ebc7a927b926de03680e1112a03944db8ccd280613dc020811d0fd61fce3f98d8c936f01b427080e523d6359244ac4f7027616a403684f7031634140c480711a3a370409d84e101c2034c44a8d5f047e119422b8d41078e1e64038806f0da2168c4db87510eb20fc244ac53f01ca038406988950b193706a15806d00e2138407280d31b63506c2c642998082024c08e81f11a4603cc3ec87d50fee1ecc43d829902e136360ff85b502e5222e8a787828fd71fac039888b09c251149ec941e91171fac27b807300de37cc719888b26223e0427a8f7f00e615046e080f1007636343e580769b1b03c401d910c911738cc44584f70fd600ec6c6818d023a36c42a091311fa536c66c6818d00e601c46d88ddf1e9a46bc3e587d725fd36c66c6818d01f600ec27080731b623f4c8d787cb0fae029c6ec84f51bb536c629b818d01f600ec03b87c90f961f5c1698db1065a029c6eb872b2379375e03980631bba375c0ff93389b1b03ec01d807300de39b427a819b1cd601dc73887cb0fae15046c680a5061a0b4c71d4e339aaa13da707c35d08a537ce16c807309c25104723488b80e6222c7688df31d9201cc16c8ee69be713dc44587eb00e601bc719811d027637cc03891b31d75222e7078feb0fd613dc03780731cd604740cb80f9232516de3b1888b0b6d3fae7f581f100de01cc27080e501a616343958e709fd71fac27b84e101ca034c2c691591fd601cc395872f032e00ec6ef8f831a46454c8d74feb81ca034c270858d27b614e403987990e561cbc3928ff90676065c07c807300c63fac7c1925d23cd456607280d309c2163403980710e563d320a0c11d0281355609d85a88fd701cc03684f71a6635543f58d529c1f1804a024d3f812e09243d84d2381e6029a665c6d10c891fae036807300de33a40c7813b01c2008c85b87eb199634fc67b81db03be348a69fc06d00e601bc674818f023a4562693d1e10fe9348e0dc890c8fd701b4039806f19d204743f5915919ed1fae020806d00e601bc674811d00e234640a087eb0fde440c3ec924702e634fc05f841d014a349c6914d5589ee01b4039806f19d2354c2d68d550276383aa05c7510b454fc63aa85a6a2371e5c2a64d2786120c2c69382cb1a15416e98c87149ffb0f1c45c4fe98f9201da7c4c61b0c8538de46c87829c370cb441b4e1788c61e6266cc245053d335e372865299ab1b942189332999f333c69984f31f35333e27684e51a6123ee3b1878089ef13dc038806f00da50bc667942b19ae)))) (q (q (ReplayFast.packedGroup 6 0x173485591d10b2a42d459585cd15d624ec29494d30142146c46988dd108222c442f952b0de218343a4861707622d2c09d85a7097254b401a8b0d074a4b9a378c6ab0d620cdc1838453044a17ec111821d2a5a537c3788a6d11c62c345a583ff05663cd2a95c8b11082534c8e885950142146c1da94e3075e04ec586838b0b4e12e4a6f952b169554ce2ca9532aa6b4d3c98f5533913e210498f94bd0769499e2ca85df03ae534c8e88529216a2bd457b85cd15f6184449486d10142146c85592672a5a234c57e8af3113e22c41cf87770c6a18cc355875b04c6124c36d86270d1a0acc2d380350cf6013c02a82e30a9a0dc446254c1855a189c13054bd892604ec2d349478b2a177c0eb94d323a2028436985290a4a251c4a994bc928f16542ef94d323a2149429486d303ae1654050893b275e45d4a60894706421844a99493b853242d449d553384c641543ae9034a97b4ebca5e5531873e110c21049478da602844a394bcaa5f03fca04552d8862406c98b88d10bf6408c852552b8eee38caa94c59500be549e02d85a6aa4b1baca6f90e12665548e1cf87750eb55136a2683029be71b4c6f955218f7e1dfaa8fc6cf0aca536429a551d8d9e41d430d868329c2190c2b884a70a69546e2238420aa331d7ca38d47129bd545e134951588624572291c0a101d603a42918035088e0e9c2105321a6424e2aa77c35529dd499e93394deaa27537c87095108cef1a3433b544d8c425132a88c6eb0ece1e726fac38d1be9536e15994daa02f0e1c80b550f86f24dd2a86c2eb0649542e1818420aa130e7c21394cb03b553360ed94cd08490ff61cf92d1087a1dd41fe8dd907d1541e2f4879caa07131c2e395030f01541642b88d0aa0723644498652aa03183c3b09034a9ff0e343b7874ca9fb0e143a054fb8c2e1baca2850bd885642f2a7cc38308d54d3e9a783b4a9ef4f3ca4554f58eee0fb2a79c2692987530c80d514984d20e348a4878091871e9446154f19bb246baa77c21908a553b62158420a31b0e148c648c38eea1a7c46154eb85664602a74c7610efd539e1aa873aa9cb09a4a71c38d075d4e7e246939ea9c31a0ca6a867b05721ceaa6fc6170dd61aaaa6ec39f087a108aa6dc777235d1cde3d285650ae21a7c39b448f891e18b2a6cc48f0902535e34a8642a9ab186c3418644a9a716740ec85dea9a30e7c9745161a2c223c2a67c285064153360ed920ea9970e7c2228420a9931084a63c20d03b553168ba94c104fa0c82a61c38d229153068ba8035297f02e419154bda2ea0c8419180b904ea00d2a5dc48d026e415c29a54b98a6e15942d085970b2a14d2a5bc5650b1952d63b98680a967170c648545da8ba1e02a58c0a1203216842d18481029a00d2a57c1cf03d143068608782a95b14d42b2854ca95717342e88ab2a953007c25c80b90a6a160c2a654a781d2111aa52c5c11949466e05085a10b4612048cd54a38bd23232a50c1db01d214d2940c4b92501498e3af9262a93f0fe41f3549d916622649c5549b82520592a4cc2991405270614c89c0a62f10c498b5455853227ea50bc5e9142d4ebe0ec82f70b2a4ebc01a80b3097215342d3811728a9525e0758534a92b1bac653549388560f22a48c58701d95216a0683550af244aa013c027290945568aa8780a91f0864966548d86f20c9aa45c76b08621e7aa44c22901d9521e0e581e6a90b039429a545981765034a2c85650c86520e2478534a90315e438a47eb8c2e1d843f5547f891e1204321547da8ce51eea1588ea8d0f12b4343547987d651de105812f03b52eb62188baca8eb04542c6547391a61dfaa38d1e1116551be342861b28c53e263428f88a8db22c4a35c8bf0e2951a62be8714a8030dd4a0054678ece1b943ce546585ce0c5c17254638ee619daa30cbb108622e8aa2fc6df0dd63212116c22d082a11b2445c88b08a5517643b88d2a8b71bac3e354598e561532a2bcf7b037d515602d8326a8a7039c11f48e591ca1e02a28c4c70ca5513e36f87c6a89b0944324468f8d0219e434784d6a8970dd41934c839906321aa24d023283d51163448644a8831b7c869543f80be1532a1ec4af0a994f5e9eb901aa877211c84a54398d5e1b7ca1bc8a311da1e7aa17c4bb05221922a15c8d52295507e3729332a81f080c0764df386fa37caa03c6950c89501614c8978a4cf499c86554038ebe40d2a00c285064d4fce14c893aa7bb499c35753db8d2619ea9ecc22314c14efe1bb8326a75f0bcc0eb80eca7530d2c38553978ba24e5a94cc6cb2531477e14391dea46707e49194cd78ece335a9cdc0fd277d4e3e23b93aea5bf040c96f533780d24cda92ac1ff24a948be0fe922ea2a30cac8a853898d9a26da69fc0691a7d4d6ea1d943ca67f07ec0e35335807a4cd299cc0f7014d4cc61a19330a6230104052519f832e467a467c06b119d14762a8851c9b67083c6d952ff8f524fca97bc20527354bbe21890a49193019c46452c987321082946c6c9251946ce0a993888baf083c2eb49498126025c4a7892723662522939c2d705ba1cea92cc6510f5d48560e985e0a3df074c2ef8759084d47ae2bb834b01d9479e1348312a3c323543bf51d183a638ea8d9d26904d249cc45b51af873e0fa28d4c4170f29464e3cb91598b42454e3a88790a2731a8c96147e38fc600040069250a263) (ReplayFast.packedGroup 6 0x416c85555478c2e1bac96c9332aa8b1ddc159861b0d1219e2859c58f0e9642caaa1c5e9188953ae3bb94eaa79f4f3c3cf5541887a0e7c1f891af07f60602a9fc58f0b4154de98d914aaa671b9438a551f8cfa19e4a8ec57509ad53c6073821521191a1e36a8686a96304ec86254a98bd2170c3e350b3a166169a4ebc775073e10842118dd90396073c4eb54a58daa3e2625b8f88862b0d74418885d201a0c5417580a3084207ac215821908a14da63489368a0971a4482545139032144aa50d2d1087a53c2a4bc4c719ad4ff62be87670dca17a483e52b18ebe4ac29d7c16f082639729c3c35d04d24572860d0c107694ac68a5903511a61d249fe473784d24e1c09d8737124b124c2d4473784d24c8c9fc8745256119de02a80bc8a471d542d04027924a19dc5ed8925004e19dc5a240278a4602ec36889252952009ca5882f704ea0c92291c5230cee24945a28737196e4ebc65494b3172209a4a958c530ebe5174a96813b183e169c1cf94a12a26124c3f98caea75f1cdca958cb729664ebaa38c1550b514ebe3af85970a6a03a42cc87590ea2314c648952d0f02307c468953f1a47408c51145238da22494a8f84b70a4652a4a0685a1004e0284a4b82f72031148e25b86d12a5654cc6918522924b293c49252678db61ce2492d4b90cee54ac2ca91d10bbe42d4a2a85250a52534c05089251b3a12e429e8035074a4ebc57f859524ce5134a528c88a89b170c2e68c6aa4cf499ca898b5b164254b458853af8da2075c8ba93af064524962ca90b528aa1b4425b89250d06169c2a68055017a035c084870f0d2a1cea933cb53169a2bb45ad8b2f0c1e1d9c13492669a471884a6b47378da21cdc29a848d1a45275e1f891af08060602378c431228d19de52786770de22f7c4eb944d0da21bc4a38544d93ae54ac36886770de2009c83a80a10a3651343a887550eb2165c29a80eb01d2160c2b894d92032547422384211bb21a04a9b953b984610c462b551d8b2e14d42b880e90b321d643a890750a365474a9d953f884237641f891af030206bc0aa81eb2a7b14f42d4544daa5654f4a268cad0c22308c5ca8c57071a1dac13484310766217447593730bf61e82a26d51f0a460e94a26553d8da20e7ca5094b9006614d4075944d2a2632b428d953d092654dc215842105d649844598899263e09a45ca553d8142146c2d3854d03c24234a9dc42b2a6f549465955138eee189c3ad544d8da212dca2685a70a9a078421349d78cee1bc45a447bf80aa042405e4677aa561bc4a89802f006614d407580e90cee0bdca8794cc8cef1bc4a89867713ae1efaa8ccdd90841275e01985350ae2160c07480eb074a0074a9586d1004e41d4050851b2a322f5ca9b84932a762f64aa1861105d6275c930553b8c22275ca6f5537806614d42b880e901d60e9483a854d0b421d443aa953717b21a04a8e8dd92a3554de050851b2a4a10ac2d481e1211954763aa87512a89546601985350b060e9436884b7289a55042a65509873e54240948426aa271bc43df86d1004e0284a5c9513004e4a04a5854a18da2009c050839f297251640e794a12a274064a6cc0b7298f12e42a654a181424a0401a84810a9a07842d35459884e108c1a483028a4754ac3688027096e547ca6c944d28b2153429a839f016e148aa2cc6d1096e547ca6c944d0a9a14d421380b7039e415a3dfc6770de22be233bd52b0f7e1bc4a2c86770da251c6a54802729620bdca8752678b9a3bac31a46778ebe499c83a851b28e216843a887550b2e14d42b88676a8e354643af86112a6e2e3aa2cd47128b1525e3ac85992942531c21354718ebe54eaa2cc6110ebe54dc57447bf8de2525c3df8b1b28b2313a3dfc6d1292e52a4013947128b21d7ca8984ab296231c417b83a50b9a4dd4210878106aa10ac3df5513a81a159429a848d0b41516636884b728b151c628d8b412a3e54743af94711685525e368851b2a7a525c627951f29b2547429a8c510ae21baca8985f90bee400aa4bc02720ea146ca4b84b7097212042558535296231c43af85710b9a1e04a9688d3183622c4a6f8ca70c4e1ddcaa254978da241d428d953f1bb251342d087510eaa165c29a8c8d0ae217a43409513194d5136a6c9497289954fe36885a10eb2165c21385350b0654fc2a655438c4e550c2108751088e551615a8680aa8700bc1d28e3308421ddc22353c98f02169c469813b27915506213953f83c216a2a9ed533168152863ac85970b325284214553ba4ce1b44a548027014254ec17b9538aa770de436894a9004e028419082752a7340642d0553784d240d2a9ac757084154ce36884b72a3e53642a6853501d60364074944d017a006ca6646f18de254ae368928487670e1c44c83b3297a18e2a62c4930b4d499e24993209dd740c43be4b0382764252378c6f1128f1654938493b8c4209e432249258d9e075c9d794c48d071b3c30d86830c851bc62ca91d1128e1bc4581892515e209a42d090b7092604eca9a4925a3a22d42378c94723a2499c3788b1d15c6184413494028de3251c93391d11292165485a851b0de2249446987830c0618142fb85cd0ba252e485b8eeb1f7606d453349258c22165444f8841116254cc93086ab04ce09a41358337124a2b9417688292716124c24a85a70f6604ec1c883b08de347442ca90b51656)) (q (ReplayFast.packedGroup 6 0x2e5465b8c95228e09a430885e911d21e8c44f882f11621b7c98f91e70d6232e424980a30a364d52afcd573062a57e40e98bdf172a315c6118c9504d217a4af755f9884657e4ab78da4a3630e348d855f982aa04ec18a84230856575c5ef8c57159e578c611557382c20eec2028161077e41dc0e583bb081209dc14383f52ae657d62cb85a2abe71d8c3b28c10abe3170c2e88abcabc34064aeec4a50b4d572e13b8287006956763bb82b30c4a135433e555fa0ee07741dd551984c641caa7bc44706a20d3433d549d871a1dac40054698da21532870d0e10d594f9683b83bea75f040c4134e37912238da9c7d49d2bc940c6818878289830cac26053558da2152a6fac7651be9162e17586db0d590e161c2858b0e754b163be9031a06237f27e8d11f076132c69aa88bc992310c436f94f693af0e7ca8c91ae91df0e347e84409805e557a1fec0b703d50c56ab6831507fa1024aeb94a30bd627dc9628c1b191a4ebc5634409862a0ff4aeb85eb0812324460f89f70bd24b149d78aca88130c5420495d70bd60ff44778b87182209a41c68f4b213a323a477ca4f0bd20ff44eb8b6b184209a473588ee93af17a41fe89f7258a275c13493af14f5275e2f4861113ae23ac4779511213a32c24ebc38d13ae0ece2c783b293af0e343b888008e8709a4ae54409862a1024aeb85eb2aea293c1fe8bdb17ba23bc36f88ed0f8251a45e095d1258a275a204c315073210243a152c5a5ba060c01783a728b1427620993689cd744bc6fe49f793ee1d4484d49d7979a2e9c54385c527c923bead5938e8f47579487087a28e8705841dd471982760682228c7051e210c5652795d72ada0c5465583152ada575c5278c4f2ada528c5c68ca9191a0d7436f87692bc21e741cf89d711e21d0c21595dc862b293caeb8451213a4b1418a95f7213a2e4c5ee8cb5192609a430895ef1842275c215914711d251c444f84930c710c5618a91a3170e2e443b486110dbe1e74474889f250651c218ac35d213a55b473583150e321da43b58bcd11de4e3a18ad09d149e2f6c134815528e2426c2498759062939ae2f49575192209a4a3886df092639aa9c7d38f1922304436f89d708561e8a9c7c769228e1e7421586df13ae307a962cc5516ee550c62995f3176a23bea3888e904d2124c44f931e88a3293caeb845116ee2e4c8d18a7b170e2e4411185c50ed2184436f879d11d223bc44f88b1112e1aac305857d271618d4691c04b271d1146aeb8a4f2bea1144afb8acd1926088c9628bdd04d257bc61089d7085645848a3445186ba56746918c91157a1b7c38c82230ed630444eb842b0f464f342284d23ab3a0d743b495f10e322f6c5658269044657bc2298c1f10b2348c4eb47198dbe1e7447488ed11e222c43e0885f2bca1c64175857d0c0e1144215843113ae10846028759216957c61ae95f91596088cae995f118e957e61cc835d0dbe1d0c3ce871911e2181c42f8e0eab3b0d742f485f919221b7c38c88c710be5672afbc5e9192556761ae959d2bcd57d6527954318aa314caf988e9113e4b145da82691bf957ce6228c530ed21b7c3ce55e1a946306caf08caaabe315f48c255efa5de425ca7151b184d246c2af6c49328e157ae01a95e9894a1682af3c5e9157950dea1b95e58c221ab2af1c38d25a557861ae93d0abbf1bac3dc55dd8e32217c3038450abb709a49fc8313106a2292aecc5292ab5575e2ca94f183a6178c944852529e217caaeac38d26cf09a49b35185a30a1c72962c39902c24b12969d0a325a60ec218acca9172232d431d88990629574e0b092aeaba312aca3855cf8ade17b2ae6c571273e14d2a48c581292148fe0e9923eab970e347a555c98916137aae3c40d20b1571606c85f2ab871d8c5b455c1844629eaadfc133030556f621582eb25914b0620592c0ab771b7ca9b55b98a36124c2a255b791a6234445890232a8d55ce1cc9583006a55cc0718447259156d62f49466ab6701640f455b18dbe522aad7c4010f2536962138da5084556b63b38c68a5b30d7438b485790ae22f23a1c8bf117a22c4811879d0f461d0c96c55ab8dbe1dac3ce55a986ba54daad3d5332632432aad2c2ad0cf9568e12387b310520bb2aa6c2512a99535636794d4ab43179ca0a559f8d9e192aacec22308a5566e36f8714a5cf186c97355998d2a565e145864aab2b0d74a90531da63a1dfa8d8d1b1075d564e36a801f016e12eca5655918dd61ab247bc76b11ed563e1c68765079153c606d94f0ab1b15a42928544ab1715bc2f953478136028406880df268d562614c8906ab0f0274010956aab0b556c2105573aae65582ac1c09d00565162ac0c115219955fe31082790c9155b625b956caafb170c5df557b97be170c5e65579829a169aabbc6170dba1ab2ab6cd9d2ad94a9e2d08797254d55d62f48bccaae7038c18155718ba2170c542556f840e0792ab6c5a90b421b543aa87590b2e291c83b81e1295955ae2118425013e556aab4c09d013e1092ab3cacf0b8a3252ab2c5d10b861734557556381a2036c11f9342aac3556c01a955f839e5162aaec1cb0301556e1d283a7006955663b2876317ed3bde77b896eaaaf15f480a555583ca07a4083823ea95b52b42a555538aca14d2aa8c10b0b19553e1ae844caa9b0cfc181554b8a5200d2a6bc6cf29ad552636f9414a0b7) (q (ReplayFast.packedGroup 6 0x441aaccc6cf097a5662b28c5cd0ba2242ab27c62104f20aac1d08260ac9b0f9c15c86452c971d5c3a783eaac930aac13046718ce21d6ab23c7770cf9591670681552ac5590e310827d0c89590609681e8ac7f035ca29563d806a073cab55633840e36920a5c1eb03ce052cb1952e9872e4ba2b1dc3dd0eb558e60aa90b6ac6f12a49d856358dee1b02b19c09d0069588e04e809f084d3e860a880609eb73e3c7d0879b1f493c0605096229dfb17c46d98dc3842a108a6d5cdab1eb6370c1858f009b5736ac183830d1b7136ae6d583091df958c62b485f2ac5f414c33d556d83a255b2b16c42b109d58ae7858dcd061a3dcab14c20b03014ce60229338ac4f0e641dd5625841604bc0bf5623890200d2b10c11d02e5587e1f683e904220602421c843075d58763d090a51861586eac585e28e1f0d4438741c9839207941028138a52f1dac94b56198b6a4ceab0bc5290a8958567ca8fc10f363f1288fd4e3223e4a5a0e6c1cd0bbd584e0e985950be6177ab08ce5b1a6e3dcc79988b91da9085e0e58445045205f410b560f8eee58143ad560d807601e2b05c3ed02661d6ab04d60507d10e761cd839d006958161d09604ac0f084c0df5605874600d2b01c70f0e75336e0348cdaac033cd469c8f751cba22e476b55ff8bd23252afed377077e0e6c01a55fb9f7e1e6c7c955f9a03200d40a685a2abe7179ca0a55eb81761522aeccd371b823732aebc75907d130c63b38c30ab4b3e547b9844b1da91f8e03587e2ab072134475557b825604b43ad548981b203a411f422f845e5222ab9c0af03cd55b62ce85dea8f71b3417d80bb050a0c92a0ad47b2829482e21f920aaac302bc1bd8322aabf557c1dc554b8dbe41f28a4d149257155062b98516aa2f10c442754f991d2227c9c554f18b1e42c2a59d26b25914f263ac928103a64f22a50cbff155205bc625546b85564eeaa2dc29912b9513e175944ea8a3074c2f1544f8a361ac2a26c0d701aa111a9e4c759269a57642f1539388fe136a9b0c6110d554a1e2029286a64b05bc72d531b8bce4bba8a4d2d72bc944b6ae583b8a1e710c422650e18dbe4c6c8554b9189261fca52ac5790e39286e1ae951693271b74a28498f913e51aa204c35d279d0ece218916129150c561d9956d062a575c654431588120eccaeb956d2a5632ac18a8c8d0b86528ca27491b8b86264a204c315076655b420493931235102618a83b32ada263caeb8c8d0ebe170c3c088d311a222c48119547228e102465349938ba22afa4c7c315076655b4aeb891d9836313c8708c8c92370e7c1cc838b0eb22f5c60d92810eca287c50d8c8d2ab6170c25293c8862b55b41d983152bae32b2422c21b21e50ece1d983a7074a1d6418a8845131e168c2d0815502be264ca2685d10942246c48e955a9327296452a8adb006a173c2508c88931f21141d9839f131e52844c98c1f29e62e424c9c38b0eb2074c2f1936102761d7c862498f908a0ecc1cc8bdb07660e64422898f13260e9c1d2875903a6178c9b0815f2a9523be3d4837308e12116a5083b3073e1d6447794f1225a21145c385c32291211630895f3108a53e42e18c10a25b0ecc1cc875911de53c4a5083152aea55ec99248efa9420ecc1cf945b225a57cc477512da8b652841d9839f07320c5489654a1862a0ecc3ac94f1074e0e945198a2f250257aaa2dc3b327271d64a7853618b4e14f40f4440988561ddc1599181081138463128e10a3431b4425591a08813102421084231bb2072c9c950cb8c4e5692819d513006938de0e98422995f51ecaa448e58ebe23924bfce370c690ece4bf83b32ae6102418a95d726c21d7c65785c3296657c45c3861102aa21142d18c110ea20fe4a504cafa2924b44a6e8dd9039655043bb945b172232bc134860f2066432aa2dc75f258a09a48d1945b171d55761fc9262a2931d7c8a4875f29f2468ca27952b172553e613492c4a2932e448a48c1ea6c355ec5ed9575264b513ca958bdca4c71ea4a7c502da28e498c475497fa64a0ecc204875f2bae25fc8d18b91170e170c3c088d311a222c48119547218e2e3c21587770566108c1f891812ab925fe4bf826925620eca4bfd325076655ccac183152bae25fcabd8bdb2aea2f34816928121562344811951117b24ba4a899560a05b1d7c2c78751205a23ac8a3842b084237641f8878102ce4d569b088d0a05b163c46a888d2042432c2dc8a8717b2059c8165325a6aa0ecc3af95d711df23bc5bb8b6b170e43862e1952c91df09a499290e0908b09a4477858f10894d561d99573062a575c896d57b176a54b45d3484584d20e341d78845112244b431c50e1abe6307ca5991488f470d7480a860708a50ece3d183152ae61024aeb8b95196e32543088bdf04d217a49aa81cb0766308c96882eb1bb255043bb8cb30dd64384a8843b38ed218441c683b32b5654ac65c53558ed253742118c2308560e348a383b391d223ac1d988ca8f470c543d181d3192a17a4ab98bdf172a09a42f58c57196e072cafc956d26aa57ec1ff8f0d2bfa10ac21089d704a21d4414a805f0b4d57f67359146abf70c5464a85e90bd6315c204956d159e559c0c08f1d2bf610ac2108251052a4a046ec875107e157ee8a393cd21454d560e98c950bd205540ee8acf2ace4c7e1118eee8f470c54ab98423084e575c21582eb17be) (ReplayFast.packedGroup 6 0x1e3c80982e09d7f0fec11884689c870fcc85c4e1d87e6488a6f7c1030aaa43626a1c6111122228cb3d863488df0df43d4846e9a4f51b43554d0780be3c0267ec5370b4133be369928499c31dac88f4cc98ca23eba5cdc32d221928be3b590912149289617f82f30629285e101809d022a4442503c10322e127b60f081da93cb01948b149e18abe4eda4edc11100da08545cd49d5813e0d1c07649c78ab211ec265499b89f649123f6c03b0fd9117e22f879892f711d4272849892eb1aec9d449738c3a1b0249fcf33078e3e52487c0fb00f523d625590b290ab04ec952480d80e601c49ed47f18c4649ba268c5952d3109363b49091228d02ae05580e501c217cc039807100de1fc43af88552156234481184d10bd2451c6778ff31eaa39dc6f796a5067216ccb49811d03fa06340b8824d23d913463f888550156039407085f3101a0a64039807100de01b47f98f551cee358c70e87c711ca5a4c2b084d1023a07f40c6887120ba05ca42ac7f10156170c85b8a068fe302ac3f88a191a3e203685b96908fe317a468f90b7145d09060e98759084505060789430815702ac50380ab2d22347c07280e10be628bc3b485c300e23d540378e7700e63fcc2d9935501c2008c00b814102ca076c0c48eb103ee048c69390fc8283170c0378e7719de05540a08191121d05063b485c300e23d540378e7700e63fcc2d9935501c2034c777823f03ba112475881f70246071c40688e510aa0ce421d40ab81ca03842f980ab048233bc68f85950bbe000c03787f112a6050484d81dd1cee248c0c88eee8fe31da4039807100de170c7f98f551cee16cc9aa80710b2a01bc3f8909b12620e7cb5083f08fe3008c00b928902c909062ca893e8157165414c90b52d19000e3a889ed00061fc43bd8d1f0eea02acb4896890482426c85b968f027617144bd8a292bc509063f88d1f2d2242dc4f682410fe201bc0368023002e059420b81be8fe3000c3f885c32d3d1fc64a980030ea228640a0c5c52136248a001c9ed0006050407280e10be6347c055875101a6254c84d8923047e4c7a0a0c9ed000602ac07180e10bd228643ba84472d1210c47ca87891fa902ae4f280ab1a3d000e4f68003138e17a44b940ab8bd2271a001c9732d2225cc2fd875112e6179c2ef897511ea27b4001897305325a34039806d2d0a285a001c5f90eba1e0446c87c10006158c38a40038f02237442f845306c2383c2fc844f065e08044698841053201cc038806f00c6033c3f487e10fce417443a87d721c602ac00190c528ba0e341c88e3d0bd2569c9cc84d11c85000e031820110f61f243f390e3019e41743f8807100de01b40a08003000a011c01d813f29c6442c14f8ce082830804039807100de01b403d814119be340467e83c7023a478a0a0c0e101a601bc036823f047a077c0c48141199125d64b985e912f525ce51289ed0eba1d3c07280e10f02234481189730eee17cc4ba89d52a22519c3e389db13c21b6c36386bf0a5a272a4bac3c30eba1e0446e885f00e201bc0368975089e113410c83552c020f5c79e8d431172399a4bac07100de10ac1ff83e692e71d743c088d1204625d44cd92ef12e5266e3ae8a2513da1d44037806d2136090449881b9071a52c24baca2513da1d743a8806f00da25d44cd838d2136090486490c49453271c21889a2944b038451289ed01a608fc3ae829901ca03842f9807300e201b451489372c26272a514c8e50f8e0cf41118ebf1dca341c8aa85612d264432512c75101ca038447f85f32512243a510c561048a44024f6d6a72d465a6cb45807300e21f1c36d8a210cf60a6434989ec94431f1c51086e50dd628a451296a98f52292ab53d68b0b86281cb51d68b2d46170c2e68d9d095627a2b51c0e501c217ccb4d968b2d4623943a8928912625a96038806f1eaa0f1c73b56a3ad365a2c038806f293e5a8621588e491eb4a2447a569f853227a4b4ec75121695a6e2f496910bce1d4449fd289127d5a6625585a6ad2f1a9c38456958bf21c52b49c6510f8d4d5647283c726aa23eab48c5e9140d5a3e2f4890cad170a64b458d1f22725a362f489e8ad171d4407280e10be628bc2ef81d312a55a262f489a2ad0b1a84b42568780e601b4b42c5850a2d5a0e38b9319a6321dfab40c3f520b159fe859874ca5e34bc403d567d8b6a4942b3dd5e504c60bac19056798da61ea41be8738a7871ddc9e156778dae4fc43245675a4de0beca9a526f8d9a49ba410c245104238f2116c7a7045923ce3b388f2a5bf0cc496f539b83164e6ab1ac6c72c6959663469658ace702ec927559d8d265672a17c6d9285d291e36a8a46a6ff1b2c9bf531181e64c42b21c6d72c854bde09392f6a217019c8854cd3831a334a880c651220213da9cdc1f12c414cee278803f00f149460c8939b09d6417445d8011000649421bdc09526750dae1bd836b01d959c6027808eacdf131c7d5566d8c8624ec25a566b822a4512a03c6cf280d49e693c877eacd30d1499653538c364d4ab33ce0b1a6e063472d566581ce03a438555878d9e561c05d82852919598e04d80a10a95598604e80a10bc5597e9ad8d64acbb0f5c3ad565b82f60fb2b2cc3710dfe1ceab2bc7510ea604e2b2ac3710df61ceaac3c6cf0d2a0c5430e90d0a41f027404f80db01ba483cac356538eee0acca8f51078c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x36129c8c00f053d377623d8559138e13346ee8d890ca20b246b84dddaf0243946b482051bb943962d78d829bbb04340d681812c5206149c8801b1ad60f0c1a2835106960d3c6ee8d751af235cc6b88d810206092487257818aee5dd46c2577f81fa01eabbec2d71aed5dee2748d82aef30c1c1b2577787b235dabbac5ab1b055dce1e98d76a86b025ca1a4fe9854a238c87d80011fd15d9ebb69766aee319442b09123103a1334bb7c01309ed5db6081833b09d64962455c3071155276e2ac85531afe360405089daaed714dc6bd5769812e02546b98865883a35aa37ac32d00d2239c3f388370486092443283051ae61bd420e86a708365162bb3ccc72ecb0b446bb5763840207e46c285d91ad548c6000800b246145b63308d86910735a4989916c819303246bc81f91b6635aa064c56f017e03248fe870f0e221a9c35d857f110635cabb0d7551aed5d7e6ba8331020613ac92c8d712ebe0aec6bb575f9aea13ac2a981031ade00f403d87d3110e281abaec2c71aed5d6e108975902fe006c6c184e909da36046638ddd1b0d5d666bb81b1198e5d5e2768d82a49b154c2b08d811b1238542c4924caeab07b4baa8d6d035e0612baac1ef25ba35aaba9c2dd1aed5c360d88d769fc3194423a856109a5197e18382ec8cb7197c32d4d5f89fa37b26a5cd5f1a9613ac7f04d5f89c6139c6af4ec38c023b0a717c6d306f25c32383c70705d133fe76a8cff032a38ba9dbc60f0cad44f607c913c910b03f444293b682ef07c42d78176aea304748855733812e5cca976c0f125d95cdeb9b8324a2e31bdc8b8574f8022132aba6c427041a1082ba5c7570d72109aba4c263271152d631194b48be317c49a680ecae8f0444b3855ad8ed256b2ba2c6bb0a9149260e0924903715d0e15982e6ae83028404f91f6ae7f028404f809d08521d642f153538daa4d4a0a5c6d52e7d0086010809b005a0064015934d1306052c4a2573f896e598ab9ec6232435500636b9400ae6f00640159736ae77040c413573982c238329e6d3cd25dd5cde1bc8294ae6b026c04f879706495cce19a910aae630de439c52038d9a480ab97d2050d855cb62ac89e4ab5f1dd4ad7520d813e027490652858d9e4a12322c6d50c89204e36a8812a557027c04e92aaa307233c8c1933eae571b4c51b53f1896e4fc452357298ec63baa84cc7ab0be61dd484c54c781661b64192832705ee045ca6380349dd73bac9c5572786320d0c213820d01d94de62a685490926146c9bc5725a16a12ac2cb94acae4708c40aa92ccae435c7417b9584ae3f1654af4571d806a0764ab5571b894a14a4927571983a64f240f3845f08455c5e04f80a123f55c56310827d148d5c4e25b9711a81a52e4b39570f850a291ab86c28106415c2e2938544ae130d4436057078ae24722b82d2cb0caa098c14b82deae070a5c32a570183fe239ab7fcbd50afa2efab7ec45723b905d608e81748497091412583ae8547091415156fb8eca44d4a7156f98e920ebab7bc1d329b901f603e96f5a30e271ab79c2fb25a1164e2c98014a1cf439c31956f1865a0a82b77d0f910c55bb60fe9620a67703f499d52798eca49e24bdc04912f55bae3bb83f09cd739ac95c56e98d9a5b9e31186c0adcb3cdc72f83c71f314c7630b86dd2639443e101910ea4cb104c93256e386aa350ab70c8412dbf124c8594f1585ee109a686cd0d09da3c5281ac26320695b76344861b2db71b5486856d9850a5b5e36b8644acd3043411c54278aee59a26e1c20f1b850d8e032836299d30e3c1d8436380ce01ac674426d81f60cac123803d060e0d8ca13826c804b00cc0158025003a5612b6ac05d0b415b4e36f86acada3209caf256b98aee5ae2b1ac6232c695b3e2ab8a06ad9b206c3eb914cad971b5432556c9825204b42ef56c78dee494ab35c09f069659aa86dc6c921b55b1619c82a4ad871684aebc7512bad49662b09258ad8303c403d56bf8ace1372b5ec69522615aee1fc82b305c11d2e3a585baa79b4f349b951f98e1647e43865319a6321c72b5cc3510e154f869f0819d0322396a671cce3033a06447274ce399c6064c69456b7805e0592b5ac12302e538aeabd816499bb337471584ed1c4d13ee27d8e02a43b049c90e56b388f6156426656b1807201e2b57c133030d2abe2d78aaead5b084c0c256ab80be00d425493a8ad4f025c04a8d92904f091c1838826ad4b062c6bb50d9812e0cac18390d8ad473cb41e38f9090d321a43ee50a98eea100485456a194de088c58f569f8bd22a12b4dc10d040a08fab49c31d06320982b48c61b0d0a1912aaad555040a0792b14c12f2c5141c60279070ad1f043411f568b8ada121c26f5685a4be1334b3dc00d2c27004c47356019632088c53449738d9225caa22c61b2889578e0338069079952c69d982dea8db1b4c190545d8fee1ecc2c89620835706aca18c12703054f6e2ef85e30ade1204905956a9cdf03ec737807aa76f15442bf53a980be0a52816c5c320594e661ce8035028e0eea9b8c16121714dae36592baa6ab1b949658ee5113e10ac45f9370a63f1c54911d36b0c6547b615991e38eee45c63118678a2c710ac14b83e8a23f224c47651118d460b82886c375271144061448e1ca19314cc2ee50918e2e080421b8dee9fab104c79ec69f20993b96a0f912f25951e3e84e84130d32) (ReplayFast.packedGroup 6 0x153cbbd84cca1fb04bc6b58095018a153c1948d7100d2033c405866b1b12449c89180d90cda35e408d801b1afe4cfc6c285730ad235f46c0865108f645942668cc709c25d6c0bd808e8cd7046c2bb866a8ceb008c014820b01de151c076856b1b0119c6b0984d28cdb04bc215813108450ca6bbb8133026200bc15b83291afa19b433a875a865304cc098802f056e031c6c4812f1ad6031433893a3198e43f419481fb1b0a15a46c09175af3a5d7a87ec0fb2f3d0ca606393a3198e36242b0806b012a0ca47234671af4200a4011820b01da03bc0998131005e0adc0638d890ac201ac0978d6b012a031419486711c8f43fc01e97648ce300a4011820b01da07ec0f78d851ada4c3c996975e8653082c0c48184818b0ca43388d89005e03147239789056d391e062979d1aea0cbcbb94881806219ccbcc46718ce20312407c6cb24a519c6198979e8cd74cfc6c240c78cd619c2062c329004600a4017820b1ae20cec19683331b1235d46b980c501da031c181917525c9031e6b883331ae60ce46bc841d018a0cec6c4820b018e147e6c280cda3d216742fa40c79ae20ccc6b9833b1b121aec6bf86a7067235e420e8d6b019a046c99f880f1102147a062cd71067636242b88d7f0aea35f423d85771b0a008c1998d73065a35d419c8d79019a031c062811b0062006c014955b083a35ac99f8809101e220429086a71c8e35bc12287b3007a43f2bc9c2012eaa0f546bc577d8a0247c2462c5570ac215746c08d7d1afe0284462563b874604ccb1d53b185ba361a8a2c34522894bd607c819d00f13f4e36d84bf054e19ea46bc47f2761199e6b886671b0d1806871873e84175e941058fd31b020fbe27a8d828417360c7e98d81041615546c282090c1235b2105cfd31b02235c6b6820b1af20854300420b9fa636042a383ef11ae35b410592f51ad1465600f808e84175d746b88fd31b02151c10581ed06724652105cfd31b02151cbae8d71012a03146b5820b041a083c6b48d791b0a5e6c00748d79fa636042a383ef2eba35c40f691ad0406081c6638d6b1af2025419c87de8a8f03f4bd243ef8c9a235c6be83ef198e5e4c46b8d7d1fa603a426c898b0a8d0fbebbe975d1ae20ce414e8d792f5e5ec41f7577d8c9a235c6be80e92efa5eae6bd97a3a442361abbec03f2f555d4e271920091af3f4c6c088d71ad208146b692f5842618063008d8491af360c7e98d810aa65d746b885af25ea35b48d68203040e331c6b58d7901fa235a97acfd30c12360287ed77d198d3f4e6c38fd32ea6331a7e9d75d1ae201a40f68d8721fa35e41038211041a0854bd78d6d1ad235ac97a8d8501f202547e997b51afa5e8c6bb82d91c0635d46bd832d007e43fabd1c5630ab63624bd18d7eaf6b43f46bc820d1ad602541038d6d01f208546c282111ad24bd4bd78d872eba35c40f6855f0b6a363466d905d1aea1f3c8ad97b89fa7138428385011af635f401f8fd31b195e8e2438deca1fb43f46b482051ada084c6c285ff1b0543f6bd1975d1ae20f1c19c8d872f6e43f46b680f91ffa4894bda57b9859e35babdbc7fb21c65d746b883c71b0e07b470c8e3d01f65ed66b782cf1ae95ece394858caf6343b403f57af840e08446b681911ad15eaebd1975d1ae201a40f690ff012a35ac105820d2f555eb631186bb0cf15eae4418d78af534c4c66357a781f65e9287ec205040635a487e8d6a87df081c108820d1ada0fbc6b45773aee635e2267c4cf1af55e968d68cc6af47360c989819d040a35b2bd0d3a3198d5e7ebce8d74aebb5d746c343ef87de35aabcec2bf1aed5e6e2d68d82af3315d426f57978422061abcac55108ee1482bc9c5051b0d4f7e1608468a7470b146bb42a785b235da007c1fd00ce0f1c9d191272276207400782a6a747002400593dea0df1c4c0818329069a0d246b88d732ece35bc884906f2ef11fe61948341068635c46bc8249078e0a9c3fc93a2a1d743ac03d579188aa4772bc7c17f1ad1197e195865eaf0316d4bc05783af06331abc4c6631b0d5dae0ce807ea3d3085435d91e886cb1c4c1b257659aee0aec6b7570daeca35ba99ec011002605cc3fc82a09fc34cf47f096c5aed635fab04c87110e641748718173001e0a82924c06d021e03b2003cd852eea3614bac90f90106062407784cb001a001c6bb807907b20f543e68d71266e35e281bc1f3065e21ea041c0832d8a06be0d78d76810706b404192491b0102262459036810706c403785530aa2155c6be8d7f1b120284243968b20a602243bb867301065822b62c1c107b235c46638189078603042a78d8303820f741e883d51af249246c0855309ea35f403f95c90f921934b62524982f605f4b86811124915c360be806f03120f0c6c1970d198e07041ec83dd07a235c4bc48d7d09165e368f8978b8a02361ab62d0fb2d895e2606080cd0a9e13b42ac85611afe362405080ed069635cc124829f21d601fa044c54f0142154c2aa85571afa36146c4848709ae022470a57879aee0f646b852eb890a4baabc2c213030146b6ba98d869bbb091419681030aee15c46c28d7f1bba18046b64ddd8132154c035977b1bba21cc89190e3224e0a7c0ff81fb078635a48d68d6a9bbb37746c35783aef635d4081803d00f61f2487c975f1b1215dc2b88d851afe5dd44e35781830e35a24edc55f13b6)) (q (ReplayFast.packedGroup 6 0x1c8c4ba87de8ff319b46ba97a703f235a40fb809500ce031408d90f48e7f19b46ba975d1ae207e46b483c70e7d19b63338d892eba35c40fc8d6903ee025409a8d7d018a046c011802904160d1433a813701da49240898117198e35b46c081910aa635dcb0c910b1b0a0f0c1e397911af104de3338d8903f235a40fb8095026a35f403380c50a9e15c42bb856b0fd235fc6c28d8110ea04da066c6671b1207e46b481f7012a04d46be8067018a35d4bd387f90fd221d406685710aee15ac6bf8d851b0204de23d85b52ef6132a066c1f91ad2082c0e186671b1235d433681372eba35c41e38d79019a3614bd381f7018a025403387f90fc2201c08d933e819b00a401180ed0062006c9d2955b019a109a3fcc66d0cce36240e181351afa00c400d80230052082c2a7855901da35fc9d286bb0fbf556c21341379aea19b4bae8d71026a35f40fc8d69004600a4105873f1af204dc2a7855313b603b49878cc7117235b209bcd752f4e04da39fc66d2f4e5d746b88137026a35f40fc8d69004600a4105854f0aa603b46c08111261e331c7fe8d6c8cdb199c6c4975d1ae207e46b481f7018a046c1a8834b1af235cc40481c68ccf5d746b881f91ad207dc09a8d7d018a19442b0866d0e7e35d4bd38667078e48cc6bc473f8cda04d46be975d1ae219440fc8d69067e35cc87287f88cdb04d46be975d1ae219440fc8d690236008c014820b0cda03bc2a380ed1b0215a42b28d85230635fa336c1351afa1584bae8d710ca207e46b481f7012a019c06287e70fd2438c43a86670cda35d43ef84f7198e004c00284d302de43fa336c1f91ad25d746b88d77026a35f42b081f7018a025403387e721c6194416593b51add199e09a8d7d0ac207e46b481f7018a0254bae8d710ca2238a28fc1351afa07e46b4811b004600a410580ef0a8e03b46c085690aca361492a8d7e826f04d46be81f91ad202540fb811b018a439489d41359102199c8d68cc71102193439f81f91ad200c41e3851f1af202fc0ff81f702d636146b58573026a04dc20e8d73221243ec3e4866d00fd147e0fc8d690e7e0f1c6bc80c51102193490492330786082c6bb851f1aea1154223451f910221942ba80c52f4e482432691ad198e50d46b981f91ad21cfc1e38d79006210746b584d7012a147a432c0c52f4e4824440864d286a35cc0fc8d690e7e0f1c6bc8d891b0e506437a809510c950666c480310e265df46c0523386860d246ba8d732f4e50d2904d7a503f24c4c90480c10a9e00c403f84e109ad48262a7811b019607e46b487c9220605cc1058d830b5a47a6a0c8d84a3ab35e497d8d72a2e707e46b480230052082c90481171af245cc1e38d70a1fb1c4438991fd1b1115fe2a3857e910300c444084de9fa710746b9488183f235a4062811b0a9e15cc2b685671b0a35fc6c081ff0132151c4408fd310dd22060fc8d690ae65e6c6c2473f83f235a4062811b0e7e153c2b9856d0ace36146bf8d8103fe02642a3979b22751cfe01884d703f2138487e905d0f9e46b466391d51ae21cfc6ba93132f4e01fa39fc20b0e7e0d044628880a3ab46b466390fd20ba1f3c3fd90e309c203148b691d51aea030439f51d589c2031488ad11500f545b64879115800a0a7a87ec1f91ad243f40ff8d85041617ca87ec1f91ad2046c0b88fd3a35a5ea2470d23111c51cfe0fc8d6900ce031401888e106820d0c19f8d711af235cc0fe80970e7e449c2a38d812f16135a470c1f91ad2031408d8031004600a410580ed249203bc0898cc71ada06440f881712216417404a80010f9e35ac03c8135026e19b2440c8811b1120e6bae8d708e7f20748ea873e901745b46c44809901220741248329878e0a7a0fcc32903f236241a58351025e44520fcc32903f235d40978343067e44520fcc80b1afa07e46b8832901d600c415884de901707e46b891ad198e01940978d6b06520d346bc83471ae65e9c08d856124651f7ebd3865128125c32336c4e111c2361a334c7df13ca193401f97aa83f300c40fc85570ac23604bc68d7c83f35e9cbd281f900d204bc6b58095018a449c19480eb006219a46be97572ee119a626f84d70c9a147e27087de83f30ca407580d7025e35ac0998131018a00c40118029017e07ec0fc8d851af238548d6834d1b12331c6b8851f1afa1796bab9258865304cc09880310bca0ca46be851f89be19746c343679afe1934b45432986ce362401480230416179407680ef0cda35e41948d71025e35ac06286510ac2147c6b681ef1015147e07791ad261e0dcebbd9259198d0d9e0978133026243f41b3974b0eb50d9e2f286690e1a1c44105812f026219b46bc90fd0052008c07680ef1ad6031408d83e5084e111c22483731aea0d9c41c8807267e147a334c12f026204cc87e91e91afe19343348fd31af947a635d8426a1fb17943368d79026604c4387865b1b0d3f4e01480230416179407680ef0cda35e41948d71025e35ac0628559101607bc6b691ad261e5dec3d78cc690170254471968507865d6a335c3d51aed179633583291ae204bc09985470cea36046c485670ad215946be8d850bca19448d68cc701f635d46c185ab1fa6323a335c66d1af219ac6bb83d52ea919ae2a783291ae201a40978d6b012a031406787e7224e202c87191230cd6362487e856d0aca35f46c086512ede) (q (ReplayFast.packedGroup 6 0xbbc6be8073018a385228fc1352eba35c419697a7235a331c26982a71af20bbc6be8073041615542b1855b1b0236246bf83512225134e007820b0302003c1058083030d05ae1e1800f041606240b5978e899f194426942ef85de360426784d382f23622267d1ad198e04d4bae8d71065a5e9c2f242ef897e04d4bae8d71065a46b466397a704165db417784eb0aa636243d7864d1b0e133c6b9809f069603b40378d6909a6147c04c88f91afe1a847a1451f80ca21ec89389e522de1f2440e800500fe05bc14f44d383fa134c6bc44cfaeba35c48d68cc7026a0cb42a997a709d61ebc326976d1b1212fc1778249099e35e438783430d4e20a417844d383fe36148fe87210e3d133ebae8d710492025c2a991ad198e13ac09a832d2f4e0194007820b099e21ec89387c9103a01fc14f8189078e06046b444cfa35a331c27581352eba35c419697a7001e082c0fe8d69099e0a7c87d87c900fe06240c044cf83fa35a41e19760898735dcbc981ff1ad104d609a8d7488ab13acbbf437389e2221423b977f0dba1f24430852085470a8c01e90ea82ff06240bf4347869619ea1a0c55309c6471a177cd7d1ae20bbc6b783471b125db4bd242ef865a01ac2a3854f001e082cbb38d890ae215dc6bf8d85013211ecbbd82ef0fce21ec89390e30f92448c6c384cb2f020f0c88a834085df003c10581ff1ad246b4bba8cc7138e21cc43a90e30fa601fc88a818905dd0d1e1aa8ddd2f0508debce85731aea137c23f8d7b007e121c6bf8d8309ea15cc2a3807b110a1c4c6c38d89069e08da1a1c32d2f4e003c10587cd103a01fc8b6818926260bbe1e1817e854f35a40fe8882846f1f4c44387c910c215449108d7b007e221423b8a070a421c44b4b8d8883f313b42798d7d1af6159c91041c38c3a19220bccd87026a35d46bb81791ada18146c141799b060454bd387230ad6070c11b8d730f9244fc0fc8d71069e05e211bd1ad198e15ac007820b046e01fc0c48181262508de27984ed1af635f4330922083f3003c87d910921ba19341e191b71ad20f1c6bc83510e121a9c8e641c3a35a331c08a87230ad6082c04f834b2cd6466403982991ad235f46c193130b5e01fc8c389c71afe3d0c3268537099d05e610580710cc6275415e87091ae635bc35382ee826f11fc6af4135854e361a066c6cd064d032608b9144818b003c0158019005a02846bf8d870ab235f433085012755008e105854f0be5003e09a8d7d019a35ac007855f0ab236146d98d7e801f03346b581f91ad2031408d80230052082c11b8d850a3e003c09b8d890cce15dc07680c91b024c3c8ce81111ada35d466381910985032600782371b0a04dc6c4866708aa147c09a8d7d03f235a4062811b019235b40f8925110de331c9d896a48193003c09b8d890cce08dc6c284550a3e070c6b881351afa07e46b48067018a008c01491ad284e5dec6638d7522de0324439887521c61f4c8b6816b00fd032609a8d7d038635c4bbd8029004604dc6c482371b0a509c6ba91ad198e2e6c32681f91ad20314033851f001e1154333916f138e132c6bf8013019104de00782371b0a008c0668d6b026e35d48ce8d81026a35f40e18d7108aa03148d68372826f04d46be81c31ae2194411b8d85001e115428f81f91ad203140118029026e07c46b691ad24ae331cbb68d80801f147c0e18d71026a35f40fc8d69018a05e41a38d890ca2003c6bc8343069235d46b9906f2212360441188751fc105e6075851f038635c411b8d85026a35f40fc8d69023602fc2a397a71b0235d48b98345067e05e46c48d730ff6194430043478a3e070c6b881f91ad2031408d8351069635e46b981fd078e46221a0c2d5198d070e0fc8d69026a35f487291ad198e134c1a08d752f4e07e46b4834d1af207f41a38d73012e03140e144d3846e36140668d6b004600a410584d31b1215dc07681d920d5134e26993a3198e04d48ba8d7c8a3f04d46be81f921ca35a2269c2371b0a115409a8d7d03f235a401180290416360492b85691ada03b40f88111198e064487281351afa07e46b480c5023621bc3f1809909ce5b1222ac0230052082c077854701da15a46c04237907208dc6b684d31aea04d46be86711b1219440fc8d69018a35dc22a80f90cd911560ff85b5026d08de3388d8909a635d40668d6b039e08dc1a1879b1af108de2698d75022604d46be86711b1219440fc8d6903fe16d40668d6b018a008c10586750a8e147c6c083c7142e35e46bb8d7f08aa233c11b81892c1119d609a8d7d0ce2362432881f91ad207fc2da80c5026d19c62698d7503f235a40ff81351afa16d40668d6b018a046c10583450cea199c437913b0ce206241e38d6d1af2116c08981cf046d199e0668d6b0062199a338c4d31aea0d1433a81f91ad207fc09a8d7d0b6a031408d886f03225a94336c2d7198d134ebd297a703f235a40ff81351afa16d40668d6b018a00c409b86511b12134c333c097013235cc6bf85710d76076429a44d383f235a406281ff026a35f42da81c382364c4c4374137a4be59ec26940cd826a35f40fc8d6900ce031404a81f72eba35c43368d75019a5e9c32681371b0a16d42af87e910ea19c209bc73f1af200a43368d7500465e9c09b80cd0cce3624bae81f90386595c09a8d7d0062006c3fc85590aa635fc6c0924d0cfa) (ReplayFast.packedGroup 6 0x1406944923f1b86562a22cc6cd05f61b121ebc3d708b2111a269d37f094a133e01a862b060211ca261c1632a5201fa239c52d24350fbe05e80d7021641fc18143ddabc200d21ecc0d32b020454683854887a31b2c36c831486e71e5c1b3c54506a7152c1a1c10b01790bbe05b84b90a950a9e36c95ea854b1d5c3a783e8849f1b5c1429444846f1554100887a84170d4499741af825227b20bfc11d078e20820b8c1711eba0c2c7814171861a0c2477f4119868a1ca41c440cb8e0a1c342b886c48047026c01140c581f259f2011c0b72c79003e293880e800f20e46bb8007065a35d416c8d86800f001c06280ef235a331c00781af00464c3c2aa855702fe36146c48d71054e35dcb7e8d788047003c8d680cb018a04640118d7f02e2151c6be40238ab6008a065c1af001e032c0038d69018a03bc06b91ad198e082c08b8113118a36046b68d890aaa05fc0c88d851ae235dcbc88e191af106be00783c3035e35c406580071ad2031407791ad198e4c4c87741af82e235f40bf8d8122fa361a0bfc1711afa46b466385550aae36146c48673046d05c62af802380463612007c17f1ae205c40038d69018a46b4663800f032235dc6b683d3261101fe1cc83be801f06bc03f87c9227e001c6b481f71ad605c40bf8d712ed2003c6ba841d1ae65d94123865e835f05c40bf8d712ed2031407791ad198e0194723417f800e46b4663931302e2001c6b491ad198e05fc22481af0f9e093c40a8d6d03e244f20d7c0c501de46b4663807700fe00040d7424f88ae35da0bfc17f1aea05c40038d69018a46b46639769035e07dc0ff81f11ad636146b6930f00fe1f243e990fb110e093c6be976d1b1247741e190dd1fa5093e06280071ad207c46b6930f03fe36140b8824f0afe1c4c40590fc849f03140038d6903e235b498791ad07de331a03fc0c5000e35a40f88d6d261e03bc8d68cc707de01fa0d7c17f1aea001c6b480c501de03648d68cc700ca21ec89390ff19b61f2440e800500fe0a8427084c70c9a13746be417f82e25da4007c0071ad203140898d6d03e2045c6c080ef235a331c032887b0f92003a0b8c0071af2031407791ad198e5d741538d7082d705c4876915a826b093c9754083a1f60a7a007cd8309ea5daa003c00f0416061cbc381351afa003c10581870302062406280ef01b246b46638083099e3604275807f0f9217cc003408382d635d419691ad198e04d46be800f0416061c0c08083018a03bcbac87ae82d7003c105818702d619ac6bc416b818a003c1058187030206241e180ef235a331c0b58d71067248946b782cf1b0d05ae007820b2eee061a09ac00f0416061c0c0808303120f0c06280ef01b246b466381351b024c3c08b8d6d038235d41ec83d507ba0f446b88d792b920cb40f9864d1fd104d66c1800f0416061c0c080830786031407780d9235a331c27a81351aea044c6b681c1057e0f541ee83d11ae235e4ae4833903e619344704135a35a15e4007820b030203141aa81af023103161778d7d02fe03142b984c31b0903168d68cc7018a4c4c1778d7d026a5d746b8817f018a35a40fe8d79041607dc6b5809d00e607fc6c28e151b12361c0b58d810e264bec6b9832d2f4e0d0c3e8883d2ef235dc1698d6e818b05ac6c080c505de35f403981352eba35c419691ad198e003c105818703020f0c0c483430f9243ec86e829f054a35cc002864d013e5a2c8eb80ed1afe35ec1a583731b110d0e0b58d8105de35f48d68cc7026a5e9c0bc807f1af613840fcc47f09ad05fe0b58d81018a0bbc6be81352eba35c419691ad198e5e9c0bf8d7b007e13c44f2923101320d9a0bfc0c505de35f409a975d1ae20cb48d68cc72f4e019423f817f224e02646bf81f90c9a48c4270905283f30bbc6be80991afe15b4bd1417f85de35f40fc84d703f205ac6c080c505de35f409a975d1ae25e9c2ba856d1b1235fc389809909b619340bf86f51af107e68d68cc7026a5d746b884e1068505e601f84f12efd05ae0bc82ef1afa159c03991ad198e04d4bae8d712f4e082c0fc850125f635cc28f864d0bde35ec01f835310fe1f3440e807702d643721a9c4d305de35f42b3851f0c9a136423983531afe3624105807303f2140497d8d730d520314290451f86a635fc6c482ef1afa159c105807303f2140497d8d730d525d746b88249026a0cb486f41f986a635fc04c82ef1afa159c0628073026a5d746b8832d2f4e082c0fc943502fe47520fcc1352eba35c419697a706a635fc04c91ad198e03141778d7d0ace19a46c3864d03f2360a0bfc0c5026a5d746b8832d235a331cbd38065001e082c47388e3000a0f0c1e390ff02fe35a2280cd790ace082c10091e889a70bbcbc58d7c86a70bbc6be851f2eba082c1778d7d00e6444c09a835509a60d4c6bc8567018a35c419691ad198e5e9c007864d0bca13842809231054e061c33487772ec65eb483a45e585de414c6be44d385de35f42b38073235a331c09a975d1ae2082c97d8d731b0e14044c5864d0a6e44246bd90fb007e1f2448784f31b05031626980c51b01147ebc5898a89a7147c6c281352eba35c419697a7235a331c26982a71af20bbc6be80730aae15446c48d7f01423852062c2ef1afa03146c4855d1afe151ebc59052818b147c6c281352eba35c419697a7235a331c26982a71af2)))) (q (q (ReplayFast.packedGroup 6 0x382c72d8047023a1ec25f8c651276a208c43a88b51a6e0b6c7e14bef8bb241425f4c34b0d7649aa5f1c0f5222d2f6e3a890828cdb19b46a584ed09d213946a4466d8cda2f6c27984ef1aa12f6e7ed84f51a8d19b63368fdc97a74fdc7d44bc782be05347084bbb94e2088c5904bad804e49f257fc6db2a892a363d5902e94ab0d5452a49918802412a4c6d02f062921e625b9470838f2f4c3b485e9038e2f6c8e88afe8ff705bc3fd45b9870208cc23845198db2107ca5f955a89f31a4c28c42218a32475c28b41c797a617ac0e38bef0442293c5f84221a05a2eb457f41c79e862f1c5e98bbb151a17142f5857d038e2fc481088d311b2234446d889f10f2423c44b860b0b2a3674938849317c613e431981910e8e16e20e3cbc70afa1c4454685c5131a26445f485f301aa07b41048213041e59948238ee91cea3ab4801822102d2071c37386e921ed2fa65e3857d151a17142bb85730ad23fc45f4869120013d0e85f85ea8cfb082433e4bbb8bd658e457f4bad8b2a54ac5dd866317593c0e6f9846f0af23faa77fc2b504c13986b5791ff0b4512d634d84b49c8f0faca3b84229c3346046f5c3f12c52108a6eec61b148d3716372884e9b5b0acc3bb8d89a35e0e7c1ff84231b0f58a4b754d7389c635ca256c69b095936163728767115d082e2b5820a9b07172c9924d818b2e1f8caee4d7f896e1a0a6b9c60f0ca519b63368fec9ae31b5c1ba94ce8ce31ea43384cc5869a404c2104cc384d23d2a660ccc119861bac6624cc18dbe1b946604cb18ad65eca5bfc6170dd619525bec1f503e623924f2c60f28ce447c66b498f8dbe263c9c5495f8d8a1afc4adc34b0e1922be65887148cd71b94335436f812e45020cfc113047d0056ae38b5f033e2d9c1c6813b002a0dbc5ba83b1107e2104424885b115e105c53c8431071a0ec441f8849119a2de2457c43120f211342d9c29706aa0b821b7d2c3002b571c5af819f16ce0e3409d8fd1033e2d9c3488b7f0ede571c5af838d002a0f341e5829d06de10c45ba436f88561a445bf869f17061a645be8b6712b6257c3d3841308da11ac83090f1220a0dbc3729355087233947308d8b04d61c34b6080f10a9e435a00ac19f16ce1a445bf876f0d322df4307869f1706571c5af838d12b6257c45783c705361b94a0f8ee511d223ac476826b113e232c45087c10c66049423c8cd70e2a00542d98553246922be0cf8b670d222dfc3b7869916fa571c5af838d079210ac4578b750f4e104c235846d05b60b0c8828ef51a2a36bc13596c101e24c0a457cb5f071a41e2422c29720f1200e1808260833f067ca91859516f5067e0cf875521362b920cfc8c317061dd4ae38b5f080235f45be90af0f2604ec3068a7916ea256c4af869116fe067c21587670dca507c77288e911d623b4478826b04ce2104450937d0f82217c1d88cd70caa1c5c38a9085089e0e4423a8553065a21120cfc69116fe29e43ab860d0eea04ec4af83eb054a059c14b82c305921d9c37288f31ae235cc32a87170e2a09aca0f9467115e0d641b0844b086a155440189e5033d35f620087750d321e4a1a6c34d056d35ee1a68d79841a111a6bbd0a1079135d6372953683871b240e14d718c1e22fc6b888c09ae7183c47488eb1ae3227c45097048bef50b42fb85fb272921a6022849910d2029a6b7c269113e2104b7c86349adb426c20b91529ad719bc8fb4d698fc618b4844801d02c9357e3d2973087df187423986d503864dfc128805706360fba256c4ad2d9533fe3b0913699b7122c26b4cd18dbe5792060c86d0f96132c06080788fdb047c3f64cc788aa154c9f64b9b83ce01540f24ac980b6015c0f44a0781a2036c11e470fa32e1c3c21049ed872e4ba4819428fa4fe0a3c32f49db851e57f24eac12903b524ee094820303b5238624584da919f1a0436d87c6918b1b1429e8324910b1b2ca0948838f4a46a2440c6cd05f60c923f4d495195105760ae87e890e71b4c141948c90cb165cb2944b5acda24ec93f84b52b2d20e6a719097291520de37b87f090431ea4369837d0e811be637d86f8901712e42d348098d9616142a648079c3a016c72143f7872e0fdc0ab83bc8ff71e0c0d087c311b51fe602d805103791fa6146807e8fc700c400f81648fbf02842b7932a82e305c46e28dad060e36f238fc79708d519ce339871e8f5f19d4b4c47299cb238240c68d348ce71ca40ee86730f5e19a23e8c5e9191d1ca63d781290ce6076c10186688ce71c7c094867307ce0a5c3e881db04060e7c234846d07d61e5c3d4877705720dd4b268e1d0e511f4638f815f0e3e0f9c09480710cea0aac78085a08f5f0f9c3d781dd27bd1ebe1f393df0e7f080cb344729958e2b345438ac914f609a4479471f8cea168a384c4ab0a991bd6b3386f51bd6066c67246f5832a063c6684673873e19ca33ed0650be519d63a8875907d5196626386588ce719cca3b83eb07ce1d4416184690406076c09485a28ce758a41f583e70ea20b0c23481dd0b4519c61be846a8cdb352c2788d528cd7183c98f413580e204d2334d3e119fd199e36e8714875b1d2430684b7148e0eb42d34663873e140232fc6d70c91180636d89728bdf0d849de45e581fe20da2bfc3cb0b5a42922adc4930a3659ca2a3d0ab08622374869885f0db6539c226451f8d9a5ba419086db26dd) (q (ReplayFast.packedGroup 6 0x23e632680e501c61c3437288f914154b861aa857e972324dc14c92e1172227c4987852327e94b8649b81b905324c3c970958909622452987c6a10d2a27c2970c1b91ce7134407080d3047e17441118ef0947f0a64039806d13fe28fc34d9362926f24dc0554b9180e601b43508514926f47ac5c883f501c236742d085a90eb205844ea8da491fb05842d441b9a3d60ffc0dc48f980e601bca0a89370b5616b4739457f8ec24b820dcd1eb053206e42bf8417140515fe8f581b911fa23e40dc8299133e4c3c34a838d09a21d94038806d26260b8c13194e3298620fc8118849086215fc4f45313a3d606e414c899f09a20d54165931310b643ca989c1b90532267c47c930f10824b7c84a530f871a1d9414c807100da27c43bf96fb0e6e234c131895d10820de4171868d13ea4c4c9879454a6275d24b7d530fa6425b7c3f5530986f2497a970c6dd2d0523e60dc91eb11f223f6205940491f30a640dc899f0eca13444ff92e113e21dfc4688849204623643e0877b11f201c4036838d2562098c13388fd06aa0d641b082e30d4a1934984871525de1b9c94b970120f14c263b284d10efe23448118713291523f614c81b9133e1d941c684d1218604ec3bf88dd10be01bc03688fd08a54b860dc91eb053227fc4cf84d1081650149708263050a516c974c35d2a294b868f582990372267c2059405071a1d9486192df82764fc295ed323146924a6039806d27a906e6ae891eb0816105c0dc92af0276254c3b2877f11a6210484a8928a54f124c6ce525f8176495636c8326817f02fc03c49a580e601b4255851083732694037806d0372055449849a5a3d606d485b89a4a3d702ac8f581612c4d47ae92a88ff01c2034c037806d23d606fc0aa823ca2ab03e407d9154a4ab062407080d300de01b411f8668a4a324fc72d524d82c2169c3ac83baa49716bc79949fb80e601c436d86e50dbe27d4a5a89faa4930394071807300e21dcc92552478af24c6291ac281015548ce3b296829fef01cc03893269cf712c480149cb910a1d54945493780e601bc49b49c18d820c5249bcff70b6a39ea268c937138202ac0b084d1139548c61199572a44b1d648d492218602109a90cc05d2b65483e17d928f084a1d5c1cf8215224249ba904c595203947fe20891ea93471d8c3b289a2a3ef33047ec51eb80da01bc0de51e982b64bcc95e51dd843e455407d81a4a3af160c2c485f0a3ab414c94646978d2e12c4953878ca39b1b6c41c51c782de338280fc775203d46de370857b0e29433e3a890ce9a9355ec2cf8d48818b3f1c7d7855f1f5e3b647de8e5f018a34ea8d6c09d281d36fe8d68dcb020636fa8d6c0f501ee3dc28cbcfe51fea138c8004d9b812602646cd502b813a40ac8d689d4a24b04748cb4fed9fda1c4c7c04e5380d61584892449d80921272726ce53089639328d6c75b235316742cd8034a33b12349745199840e08f28cbc1fd2e653a26744895ea3131dfc46988b12d060c1c35648278ec21b74a7491872a025a0c46c88270f82040c38a51878ec24c728c1c4590ae249ba8bec3552e9145e62f48c9aa2eb1b3431582f90d8145ae17d916a9cd307642ce8138865307f41e38e69065145ce04f91eaa2df03c492c516d81aa03a42c651658c5218ac8505025a0364094a4551618d4a3f0a8add6052cb9417e82f8bf080ef00ec07c819700ed453e04b832b224d451608b858ca28355942e28aba843b3f147858fb91f560874799513fa0e245e44e3513d85f625ca89dc7590b2e1664ae59276a26f4584a0f5117aaca2b142e78c6e9cc716ac2d68e62a22b1d4c3ab8678912b152444a8544a1ff02ec36c94aca1fb0be43159648a1ef14b440750f599b61a02878d2710eaa291a877c62b04c135de6bb844ea1db026c18f4e93889e453c8a54e898e06494a740c275050600d2711d023266533d67498e811d12388c45c8cf4a1d7187434c96d8a1cb02e40b2433586720cd479050df85324f1286eca6721b7088c58b50d38d2a0a14acf50a782625e5a850c14902b200d2846d5692119082e08a820a96ff1d9c5bf498da0c626326afc69f1abd0ca619c832882ef064c0bb50978ed2541a844c761276d420e104823ea0e315649ff4cb1822e32c2837c5532ea5220e34f8882a0d7105c8254119822e0462819c1a920e1400e30e90da9ffb03c4b584ff186fa51b27f5c0392d813ab60d6969a92eb15c44ba49e18b5627821c2c6a1070900b60168eac9277077449d4fe98d9248627f0c6c72d8d3f7604996a69dfb15bc77e4fdba18e58727e9c3a32c153f463b195028d1f1dcc3474cd380ea334a7dac0f525c13d761cc955e9e8757c4ab34ead8032483a701c3a12a25354636794e08bb7176ca5d4c658bd231926a5d0531c061522383c70705cd352602d90a69a8f059402e8d9c97e307dcb5a48ad836e5d1a41dc7f7103a4e449234455861222b21a0c06703fa1f9a10ec24509ee208c43a86510ac20d047cf84551b9a087427084cd08f620ea22ac24509ee43ec3e4804308aa34dc7e196cd05b63dca10ec24509ee208c43a865106823e7c10e883b8a7a3ed210ec24509ee208c43a86511a92207441d881b06761584035847b22ca2fc469b8f732766040c96f8d4711ce087476a4d49848a13dc41188750ca2024c04c8dcd1f6a14e47dc83410a7a3e7a6a3d061035a) (ReplayFast.packedGroup 6 0x1c403686690dea058411c407180c6005c82687a70f221dcc3a8850704c616843208fd500e106862738f4081cb1a7400b40738c2e264a038c063002e1e9c0d04017802e06e4038924d015501c60dc807101ca01cc03682d90a2906e62558071a932018c07283750a0e01c420283f91c2e0a64ac4945b280a267c2e894f3037101c6a4c80e500c60e0c283835500e2247c48391cb0b9a44aa038c29901ca018c00b949906ea2574038845b245237c40b089790daa1cdc4f84071a9321744037807107ce267c038806f24a1005e0558063080a589c00b806300e201bca4f840501ca3874131845d08b64f0c8808507070601b433481a1923e24549aa8916802f141c00b8063080a034c0728375017a01cc037806d053206844918a19137652640b78e5719ca362c01c8feb0f96205c2558e550f8f11d424c41a18a0e06842e885c3121906864d1878111b61f0c498850711fe04ec031840501ca01bc036866900c601c410c845b127e0682370c5cb0ff5141e055815b0f8d0396055890300c6101449480e50a0e493437040e580c603940698dd70b1924a64d286e89207018c038806d080a0b9a47ccdef0e2922d63288fc4901b098c92f46e980c61ba420280aa8dd31ba4b1380aa8f8f47fc03146e9853202ac07080d300de01b40b0815b047219a448346e19b3a25020b4c169077d05b60b0816c8c73058497992768c2b17a47e0451794960c52268c6dd25b1133687d87c9121d0a8e04c80951c5106e636a89f082db49dc0b4c7590b4d038e140927680c70a6407280d30c7223e4071816d037227d40b4858d00c506e626891eb053218e447c80e302da06e435182d30d26245c52680630af2283c3b190210b964c6446c88db06b20d843e088970e2a0a8c2668516854701cc037806d0546354c2da8cec854701cc038806f0c2a3d247368f1702de0a8a30ac07100de49642da8e448a2f01cc038806d1ac63d5492c8ff2899b15e40dc891709a2179c111860a82db27fc3498a4882d31a443498a0280c70a6431c80e302d2018c507869313d105a6344869b13e9018e07184d123d61d8c3bf88d90f820b6414c84cd0a2e4b64031945512ba0b4c9c440638a2e038c039806d0a22124c34987630efe23643e088d3113e18e40dc829900e601c4037806d122e246451a92bd0b9618cc38b87150c2a184c08180631aa63474676855302da5022031c07300de018c01e977f25e21f240b490f9116a39b228bc4cd01c647ac3b1877f11ba217c16c863903721b6c28b880d122e282c36d80e323d60b6431c82d3101a259c9c48a448a2f038c8f587630efe237442f82d903720a64ac4945505a6282c9c4895c899b038c8f587630efe234c44f82d90c7206e414c807300e201b4374958913e2172c6fe93210a2e1b847f68475099a288443a8d1d1ea61f4c0bc4517a3d6038c16c877f11ba217c0dc95891416145a374c07300da144424993210d2628d228bc0e323d61dfc46988b105b20a644f8895d05a6579417591aa81c723e428b807100e619ec0dc84d101ca038c07080d300de01b48fc92490eee111c374892313762864218816f1cca339c731819d1cce420c71846e981c601cc038867b01ca47e43bb807100e619ec36d86e90f8e28a442747c7837201cc03685cb27aa5622374c77700e201cc33d86db09a21f1c81296888a2f18e4481863911f22924039806d053227d428a85170af224a407180e50e1a06e448b84d101c201c403793d3088e26bc218894b1fae3cec7328fcd1a821ba40c88cd322de3b740f18dd49253124c26881b9122e47ac14c89f501c60384039806f096228d44948a4d081a4f4c4c48447135e283c1c6843102de398c517492980e201b43af932304c64f1c98c4903949a06e4739891691f318e447c82990d1a1a844fa48f9a3d61a740dc80e101a608fcb4394992b12437c2e88ef08d3b103405546398c7223e48f582991a3e1a74b4648f9926e18e4494890311f124a620091ea920724dc071864d01ca1c34038806f1fee240c4948e490ca239f2494c0e301c2111c03681950b5e28a46a2490380e601bc0368d57032a39c247cc0e301c2111c32680e50e1a06e4268891f12061b942188fd88c7324dc49488f9037213444918a4312a6088c31c495380da01cc14c8a030a2e15e428a84930c1e01c44a9923505c5254e1aa837914b6488c38e46399486183c03680730532280c28b80e301a601c431c923b05c518e6521896f00da01cc14c8a030a2e145424984d104c618e4452885f1c1e161452d4937925223e40dc91eb09a201cc037806d126e28fc4918a430d420b643078a5b12a625bc77b89fa92a723e451f91eb05a60b6492f8952947f1a8c49b49fb9416338c8c2885b0af2227c9418510926f24a447c91eb053252644f8840d08020b641699405133e0e347a5826912ba497c9f9492991f224a434d8699293124a6039806d26c624a234ec69d081a000a494c8f9037247ac14c84d101c60384a4c9589081a4f4ca02899f088e10c449489ff0f4a1b3c95989e904c6471a494c64d01ca038c38889fb0e1a3f6247cc1b923d60a643b08937172228fc3bf88dd10be23e4ac489f112524b8416582851416516a970c07100da44c417192e128a924a68f582d3053243c44f848f992521a6c49b8b9111f228fa505c4d100de01b41ae8ce31c1d))) (q (ReplayFast.packedGroup 6 0xa1c13196272646053c24981b90a560dca4a9c437229623643e088f90ebe1b2c955839920e6101413196272646254c2498d8f0a561b6ca408544920f124c4c745ef8bde2cc42f7914b11b223e421b89070db22434597490791b21f044838b2d05f64b8c36687f124061b6c3808703240a1c5c505852b06aa108428c8424920f23643e088d3113e1b94965917d0e2d17be8a588d3113e23e421b85ef145e241c64345efa29623643e088d31162227c47c84370bde24c436c80bb19a631d2498c75f0dbe4c846fe87151a464d822f7c43711f224c417d86cd268e0c942f7826325622f2a517c931190a5404131910c93df5cec38a49c3927e52f2498d203126126fe5058a3e92631b3417d87f12ac224c247cc43711f22cac18a851518e123e68a58c071656234481188d90f8231fc47c8c7d0dbe5a54ad548f998fe27cc36682fb2ac223e463d87f112631c043818a0b01da072c21248f991a2408ca3385e723de31c22f7c15d05f61b6cb1692c8887354646fe4437886e2c5c5b384371662452c46e885f0862213c36d86e50dbe43cc1ae8ae5165a1fc459744379c2228bc5b387651c8a17bc62089c3137e2ec439b8b75208a10e421b88f9187e0bec9588263064923e639b914b11b21f0436f8caf11f248ca2f7cc772296234481192ef2916158c36d843111ba217c424876519aa4ae449896fb252e5484ac7826713de07fc2f7493192623f645af4e4583a61d948a588d3116239146208bb10e6e2dd4822842b0482109428d82eb05f6498461f5045a2962344811884f283e4ae436d8c3d0fe230fa722c8d12046234c458884103a600b497785e7251247bc90a875905d6146c71b8da524c2081c7228b9b0276000c84a81c692632f143f881c682bb0e640ae928f039e24c2517cb67187610c47088bc3071a31c48e885950bce239451793cd0326426c55950318db640ae13188389c2300b47e64b67960e301c6068e111746452c958873711b2098c5b387c124be40ac9b74e118ebe26841cc816124ee098c99184931c22169a815c6db0dca1b7c60487f118154086b568e5aa033426cb9c8e109fef05bc1264fedae723f360b08fcc9fd731ec63e86db21ed243636f890c9fb30d748794fd78e021c0c076456d8e024e9c2b692529247248c9294517a846145a7e6ce110b453f1649f85a29e835b246a341398272202c01a428d8b4e05a42cc8597051a09ec01a4f3b86d20ddc0764f0181ae411277bc51518ed295652a940c9dbb538c84a82630276399a740c4931ce742cc6fa4e7190be399a071c39901c5338e6718eca9ccf4b34a77925e9ccb0ab49dd4e63a062071a087c2e505c2043c0474e55ac4a55525e5cbcb2a022f12432c75510c939263aa875921e93916106956e949b0e045264003800648926a4c0031a91169600185a49c67000c8b94e31800646b2714c0032055385e00191a89c2b000c8b24e11800644ea6f8c0031d01375e00190a09bab000c8ad4bc780062f1a105c0030415146600185189b17000c8c64d6b800635aa4edc00313b50a3e001828e8fbf000c3ef4d5f800638424f6c00313d91be600186f88047000c0114d578006444a6a9c00325d5341e0018d068193000c06443dd80060f726a2c0032e4d350600197209a3f000cb074ce780065c72669c0032e312e46001927e8be3000c2f84a5b8006531a526c003231d292600196aa948b000ca9c4a43800659aa51fc0032b090dae001836a946b000c9ed4a178006285a514c003273112d600184b49433000cb1e422f800608ba507c0031e01282e001920a9407000cafc439d80060e724ffc0032bf927ee001960493eb000c9e449f180065242477c00311dd27a600195ca9377000caad49af800655aa4d2c0032335268e0018e32933f000c9c14993800645da4c4c003265925e600192fa92df000c99849678006496a4aec00324ad254e00191de9297000c70a494180064642076c00301d900d60018034927f000c80c48a9916222a2483d38b1bfa124c131890687d758a41f549378732102c95f4931853249ba494c8c31805248e8298680923f000c05d92cd281a59cc50b81e8922f0bac1aa9374922b098ca2548918db24aea419c8331122403431a82eb0c1a1b02192c6d901760c92486c7c12dc61c5a483d40d2ce6497c08b94b692071b4c6af48ff894a1fee25c83b88dd3000c94881d7251614b4363907f0b12475c37c82ff0d8502b6001929103b24a2c29686c7083a35ac3618e150b1202b42a4469d85f654d422c44d38006134c25c937e84830904a28466f8eb25142300c601083a4a42300c6cb0a5a11cc361862323f915be34c8fe8899f4a2c3aa84ce8a2b16549494507917e4b62267c52d08e610742f0448d800646a4864803488bb1004b2543b980064a440ec84ce86ff0a643ad436d874e0e640b24299800619ba0a3c1470373000c896416b815e45aa072d141222d0386175860081a70bdc05d80d30906123492740d3800658f401a841d2c8102ae00191ef25120bdc8d4407183c646fc0b2406f81f605aa036c0030d9a45ac17d84590d861d5cba680c880c7000c05d925f06da0dfc96681e9235a160c15385270ade01fc0134017824e0602001c063002e1e9c072806d00061e42036c0170dd2039403680630f4e0ee43a9935880db018c00b84130156034c28380e100de) (q (ReplayFast.packedGroup 6 0x1772010c161004210141c1928724c6081c82c83991eba41dc90481b88a8f4d8c2d041b98d1a08e4086811522e60b9a0d5c0b700c100860b0868d075200840d58d792c4e1bfcb2c82b102c6053c6af8968835706e40b083150ebe1df446988b1113e1a340d5858b0926151ca508eeb1639162e18a85a11b3a1d442c5454782c21a3418a81b90ebe08ec77883a900421c6403f8493094a39141568547161a3bac5dd4547a04a151c36d872f21bd1bce34691ea8373058434691eb2ac9008606880db047e00820b0d093077606e420292ab0732589c82c81610de506e69558fcd03721d7c3bf88d120462c4c59e86f116451c6613b8287076e3f122c5d36f0b162d120dcc1b90e320fde1fa905925560fd485c8277072e1ddc1598d2307ee46cc4f68d5f1c52516238cc1b907770e5c3bb83f505660fa41f68211227506e684987192aca0e64955875f16ce10140dc90730776168413b84a51c892d9e18a877d0ef61eac3cc9371161a2d9c5885371862a1df4468902324922d9c5a28d9d0a7649f42f392ef16411bce13b90770de6053c722971f03b50f0620292ab0372168487a85a3029e12941e0536f862a2d0298ec7592bba0e6e1cd8e4510160e724f7c6df2d051d2e4f796d283570e647e18e7903564b749f244d582de1d2c466434787324aac349840b028e416426a8346a0371b7c96c4a2988160e745144719aba61c64955931c837310143ac85990b2e06e238cc719255656741fa90b92d02053c4f443479af2406c15883468e331a4c2558d9d168a2c6c1cc92ab0b5216840b1814f0ea21d542cb893f13d20ab4130867905d61b6c38c8c1b2bca22cc45888d5117e1dfc96c95c28e33424c3b2877f11a6236c44f88b10f86162c48d87188b170e649558dfd0c22098c03f937702c6357c3ad893f055a09842c58678a6c712cc2508e451f891c6659b871914d94d6698f8d82a6270ab4989533fab064ae2998c38b1c6d4cbe09e8590a65b1b7c84b471982de2c741118b410e324a9230ccad32b622a922c8c84902de23341e6824506720a8440d87b10c3216443a6532b8dbe4092993c1c72b622ee2514ca29005e06e2149c797064109fe0b0816d0b4e0a4c13f532594a649a452053239abe45f298fc183286216642d1531d880a416413b8287127e42d297dc1bf25f65e5a0a3c40b028e589a1e0c39d0371055e143815707814c4e17b82609ccb399449f530fa61e170c60c530f968e2c4c58092a502764f5a97dc1c1024e06fa872c4ab0db242d495790bf0b2e166487294ac9ccb0bdc73249ff8ad61c2a146c161051a12cc250828113fd2f8e1968be2a243083489049698cf619e427d8968a5e7073c01a4f7f9efe4b240e58a2501d94bae05a8872a5c3075c97085e10eb2370a970c1d70bc54afe018801b147e26bc17981d501d94af63aa95791721144e3688585095646842a6968b0a2539a61d38e68a56702dca1e4d79873241649598d7920ed4ace1cc905924d610825b2cb6504d22fea8f5c5850956468485f91eaa55312dcb6552938da638bc140837920260c9c17182e108164eca93fc28524bd35ee2108d7b084d09fe13f893ea4ef0c545834a3d985228f452083050bc9496e02c85a8a4af06cc2d1524fa7660b8a926c41927660ba2924d52d163948ee3af879ea0374b2483b820d29ed1bce073844129651796218902511ca1bcc80d88dd10be40942b1931721e607d42f2523593d201fa477cd5f0cf1101e2038441141608d44775233824e5e12914c0d90711489602b805b03d5488e11781eaa42b186c9e0847f2a3d0a2614490f090431b54410520b896e3fa2902c59923f147168e285970b41480e4329653095216828ffc39f2a8d47e61458279006947ae83a850e9d6339144ed41418cd2579c6f38d631cee050475851df896251c20bec17d088a0f9a410c4b72551082eb3c8821041619c28ebc5890b0603b28e5c0d901d208f28e3cd8b05c546fe1bc9388a35b463c44a51a98942280a8cdc37905f64dd28c8c43d2ab938ae97b83e69ad335a4715518f81aa57128c6d077062a48228bec5950eb545de49f8d1ea2e7031c39d41b187d206c41f8516f85ee0c828b2c443088a03b28adc4af017252b289dc39707aa060409383ba934b43d44d24e4582c63912896d1170b4616842528dd6a22f165c49f8dd7222712e42d446258c4e1892880c5f3041e178a312c7550c4a375c2d150f5adaa168a86fc73b20720b8a864d21f037d336e2b38cdaa143161439d504da5ee168a822c39f087a51e4a6e4fd387e64dc277bc755178e168a722c14f0069384621e846c9c0742dc70194d11bad27b63bb82b307fe348c1fb89ec9a470e8cb2d4caf82be280a63dc42b27c531d60a685a492a710f41fc94da9263049c1f6448bac8e122cb2948f99fa6587a1fbc28707ed17be77b8b30887317bc47c914b11a6236444f88b10f8210e463a895312622e0439b81c698eb2e0c39b8bc892a710e42f788f912a631d439b8515178131d628a8b7a97971d64940495395ee1cdc5724439a296234c44f88f9086e0e644a98bcb0872321a5e5c953229617bc47c875f062a2cbc5b3c8d12046234c4588cd12b7a4ae24a9d14b11a6227c47c895316620e6493b8161145f098c492863a92a717bc47c875f086e254c5174b5f927e57a2517c6cb0f324aac1cc9073080a) (ReplayFast.packedGroup 6 0x124c28d872b0a890f16087828100161d7c3be88d3116238bc17583790752404c1ce83c50c2e56421e2c8d120462ce43788b1e873b1b4c19393b30e220c1411d8bbb1d6a3b2c75e8d05065a4cd407d9428851f088c591410f8ef60a3c20c810f050a002c3af877d11b2224c1e2839d161e12a4589439d8efa234c420839d097a0e345aa87eb096e42ca25ec305132e2ef44ca85e4873b0a143be88d12046236444984a9073a4c9a254c617230e1b742bf82eb0caa0d5418f829729610f160e38b11073b4b7c9eb428f821e002c3bd8285078a4d943bc828f095212f431e867f073a167c3ad428fa6ee0a3c0b18168878b4d9436b91072c86192c25e8eb0821f002c3af877d11b2224c21c810f147a2b62087c77b00161a941e2841908721d7c3be88d91126043c53e8b130ebe1df4469889f271623643e0889314da2c3a087c77d11b2224c4698841113e2b546fe938b04c62d9c5c48631098e42247d7829709b6007c08746318c622f525c4c63117d52d9e3be88d3113e4e2c468902311b21f044498a6d12d24c9a56ac1c7167618c47d1939316a6131c7d74631a986124c3188e72878b10e4005875f0efa236444983c515aa2b666148c25184e00846094ad5850210e43bd86a50ebe1df446c889311a6227c53e938b092605a40b183bb011e1684b2f859709b529f66168c33182e298e3079496878b0a049bb81830872002c3bd86a50ebe1df4469889f14fa3f0c73c8a630c224e2c24985a10b1e165c46584db078a597c1628f5694c71dec3529377030639e421c875f0efa52845ac8a6302de2b6426387f31fea2b4e2498ac389b612242d04a7d8ebe1df446c8893147b2d3451e8c5918ba00846234a3da65628f2536c6dd1ae6199a531c8d12046335464f4a5ba17e5c921cdc759073528fe01492be88731dec21c415da5560572055d35f01551156078845484ff5ce413f4a358f4e4992506c115210527b604a8d9a87bf0f7c85349db824a51720bfc06902fd0f6605883d893b3034452d49a9882e06ea473d66114691fb603292f08f6f026c6a246e389d6331a33fd36513b518660cd87ec8c2703fc81b44d3a69a134a2c8c215213115eeb9f8ce68983171cb94440786764962147d365051d0f76ab48d4080e755a451f40218eda01ca005c00b004227b21b6d4311ca909c646988b1113e18449c582659bfa086e24981b984c610b2005c0210ef610641b6800a827f309c39b8b7080175b7409f878311ba217c46c87c10372101c260813b0af6002c6148bfb135a184c09ece6701760a0c13a81e9039e0f72005c1b9027e10dc20384c10af61e0c468864d0eca530c09e800b13a22a941e68c46801719340058265071a237442f88d11092408c46c87c111a620bc10d8271079a186456a43cd808e21241c695e3265d09c69518a4084372afc5068c9b236e421496c8e0f0dc6086c0c588e70799002e53e800b171104f6a6187650af61e0c182813d154a002c623413da986098c09d87831ce22372005c04711a221241c695e311a622c409e816f0b220f34005927b276a226c138457b82761e0c46e885f11a6210444f88d10c224e2c6fe873712d2124c13183ab21661d343b195591cce2da2260c407086e04fc3c188db0f8623643e088d3108206e49eb8ce907621d243a2857b18522fec54c91b723ba1304309d01b16d913064d48bfb0f06234c458830528824384b698435098115ee3c188d310820ec43a490c104c622c444f938b09260c54216c325289e59ca203c13f085a0084203442d83720c543c188d3113e04fc9c584932e2206e209fd6dd086e00840e3878311ba217c468884911b21f04469884103721934531861318b6326451c8c2715a632fc3b1838d298605bc842813f119a0f34216842f04960a84473881b0af61eec80a82708c2700840dc843714c604ec0e3878311ba217c469889f0c9a4ac4135826304ce0eac24a86131cce0c52309c78311a22124aac94a115522ffc4ee89d926920f3409e87b7067219fa24ac4950c2618ca531c1c70f06234c420889f21824f5c1d88263184e30cc3a483150c66124ca42925e94532c741118a6c93db1a4c3bd84191f8525261118a628a5f4f6457a41b980421dec20c864d03723f0c344878311a6227c297887312922c3439b8ae092931e0c469884111a21d949eb94e312d2011c424838d2bc629b459b8949265d25a63c188d31082227c3088e81271521ce576873716991bf6492938a8a5f1bf40e3436d8d1a3f0a0dcc1b90b4616a43ac85990b2e588c29741b980421dec20c8fc30d1a1e0c4698841113e08ec76a824f02762eec37e90c127ae0ec4131874503722fec1118a9883730db49c584930b424c3c0dc8e648dfb2bec9c5858ba54e2be2297cdf109723992203cba917ca4cac5db436d80320db4b114405817221ca1fbc5d30b8e2b0a1ddc6d901664efa1a3c01f01720174a5641b98db202e402e83270a9a0d54923402180420a0403f839925564ddc0b18e651abe4c4c0b0d5e91c89055eba6951a828f452c48688d8804300843449352804300841fb83ba8043058434680210816051c955815707064a1c9318a2900660e64b138407087e516437e893b0e76385c297895d0bb9051e010840b02c21a349558399028e416496080330062007c83b83471af2039c07586ff0562076cb178e170be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c0b784a8827f04fc0058021039a0d6c3af8395072512a63508e78872b1d7c3be88d120461bc21c9c77d11b21f0457384d1167a1a84289435b9642008409f8b3b14e24c7c0b793591cf21a8416c8b591c9e0d74576421fa54a2ed209fc00b0042087c14084ab02d2058c09f9058843f439401041cd8042002c3af8b53163e2ce45a5877d11a6227c6fe86112716012c249891909c21df446985a10b52163c09d88cb072a0e4c537877d11b61f0c468908f02de1b842dd81a3043e11d43f6413f8b420a04955813f058e043e087893e827f16848e2893f058a043e17b93ba8043002c3af877d11a2408c0e680211806302460585e92a2100860e6810f00161d7c3be88d911261dec26a84190c6204fc25e835b17ee0084263891718010d6e005875f0efa2364449810f039a1dec26a84190c6204fc25e84a90f82261c2638917039a18c409f861700161d7c3be88d911261dec3e0810f09aa106425e84a9130e131c32b8fd10dde2484469884104960a7c87186ed00422dcc4dc84b706b5261e5b484d12b0e3062490cba50042131c5d789178d9e1a5488384db1f5d12a630b875f050a561c2548995183112f625e831486b73f44263877d11a2423c4698841216642ec2dd93a10f360d6ca9044bd8c2e1dec20c875f0efa234c44f8921097a245a490c49327264e2cb378c12922f22c444f8c13119b06e46fe467f84364e2a31ec493085904fe31881cd09aa043c005875f0efa23643e08bff038e04fc31e8b710cbe561c619465f8dca4b6231ec9b50c7904fe4da875f0efa236444988d31082227c09f9315184e197c975837924be098c13a83b5138618da32fca7d184d18c60e684d5021e002c3af877d11a622c444f8c2d17562ff4318865f16de19fcac38c2e8cff1df446c87c12035197e4d8863d896e1b5c142865f2cee55fc30f8cae8c6330b46128a730c6237f4308821a8c6330949c58c2c8bcb10c446645bda1624f5a26acfed021d0f36a71852f21290db648c8ad10cfe2f820e6c1cd062a043a0e6c10f0ef607341b68c3715423fb41e2c4190bc90db60e6810f00161d7c3be88d10ef613541e28fed079a106430b863d06da2a0c6c18bbe89ab21246358ab702de3fb494b81c6878b5c4c21c41cd821e002c3af877d11a6227c1e284d51fda07341bc95870b7a185c25e8921188d16f63af877d11a224643188bb8839b1dec005875f0efa043c1e284d51fda1064468908f11b2224c536838d130e1fac2c789170042131c5558c5502de16f42f385dd039a55b482981811cad245e48b8c4c930f002c3af877d11b2224c08783c509aa3fb453688d1123218c6553867f189113563af877d11a2423c4248aa92942312c63084c709aa16ec2de87470f36540a1e2c10f00161d7c3be88d3113e0f14071863106f2561c1e686170c7a261c4cac6eb1fa1261e5e78921901a37f231ec8d31082234484a94f129fd0f36ac3863d2b0e0c143af83cc8bcb0db46c143cd92321c443be88d7079a261c2f248d797a225a464b46318ef61d7c3be88d311b2224c4688849021e0f140718419060a210431888d7132a0e34a7195e304c612a449085e491af18c43bd800b021e0f1407184190c2e1d7c3be88d911261dec48b8ad9098e3f440b7865711ae5c4c3524ad98c2e2f544b48a3d096e326a48bd187122e15fa46bce5f199250c446b84da8c63002c3af877d11a6043c07188dd10be21043188edd151518c6318800b12321d7c3be88d1021e0f140719023079a4c9c5f543cd91a6210446894e3079a4252318c00b0ebe1df4469810f01c6237442f88411dba2f42260c26306420c9c80994b0878b043c3af877d11ba217c469884101c6072676e81c68263060c0c281310391043e005875f0efa2364449877b021e130420c83c50c612b5625b8ad38d2a5b2a539cb6f0e6e3092318c75f15c22bcc5848b0f16222c1c3188737098e185c58686570ca61b3c34a8cc9220e136a536cbb3177200845de4995951e0084542463d951625a4568452f84c64b7a1e2c4c1021e002c3af877d11a218f41e28af515c6530c9eb838d26ce098c09d93f116390f16005875f0efa234408784c10ef6106431e899511b214bc11d8fc31daa1a5486e83c5051f0a3c5394a3d91a6210446890b329fd14be005875f0efa23443bd84c1083218f411d8ed5145225a4297499592322bf459c8a6f0cff530c1e693d68c7b18f459744c18512130231ed08f10922c845388b531676131c21884d48983043c00584c124ee08ec5848b0f161a2c144a487f3098e2b4c77144c18c7a002c3af877d11a2408c46988b109820e64aa38b2c898318f4005875f098249243be88d3113e4e2c249877d11a2408c46988b10b421d64aa344c196722d2c5a192a7098118f63bd823b021e002c3af877d11ba217c5dd8ef11daa1a9416982d9058e0b743888eb51d963af468280fb22663b1431e8e352942113c1e38b108c7b060c0c2802f01ce0c0a318cb131612008458744bd8dd6540a1e2c7c111261b7401092d915cd0e7609d86e0821f002c3bd810f0da60de41ce82850d2a0c9c949924c873b1d7c3be88d3113e1dec1ce841904763b545dd8a290a5e18449c584931b3a0f144a48b1a878b54fc6fa439d821e0de4369800b0ebe1df446988b107520a049498e2f05d6404c1ce83c516122c3458384c124c2) (ReplayFast.packedGroup 6 0x3eba273c5e91f5912463ab8490895312a47cf44d5a7de138c69844a99a6e139c7d54495829612dc95e43c5aa0a1dfa02bd3f1029612dc36a9637295a015c2d29715017a0364085853521010ef62e985c7157d0e7644f88b1271656e49b0439b8ebe0cde36f9188827b1b4c09e416da4be4dd4a0682a704a2027c02f8481143104f61bc82b30d1a493c193400b82da04f4588816d027a305c09e816d09aa30cc5ff800b0ec6170c3be88d311b2227c3e081552ba2307c60592a50afa124c25b871d202a309c1aa8b71101a18ea0adc263062504f609e800b095205b40058337027a05b43c1800b096e056c18a81a504c62bcc5858855218106960a593f1148e05240ac8b9082b7052c25b88d310825c541ce83c51bae04ec30f8a4704c60ed4579413d827a05b400581a502da002c09e815b2bea406458689350c2225fc1cd826308160ef20d2c15b255e403a09ec13d02da0c540d2413d82da002c09e83378b9a0cdc58590bf160d0cdeae8900e827b1d7c09e421b84c64ac209ec21b0f06237442f88d31162210444f88d1060a04f45868af3125e24cc585861112fe4e2c13390bf04d6124c58390b3092a2c243a68391066e1ecc28d887f24fa41c42f385b6827b0554706813c84371e0c46988b1113e2fec308897f2716086c58243c58b1659da1cec4b702aa59cca069637254a554a0b6c39d001612a40b681c70eca1dfc469884129c6098c1c690c302764fc41cec16d078a2d341ce800b0eca1dfc469889f02b628bc03f43c5878a0e760b6839d038e0c54439439d873a24dc005439d82da1d943bf88d11092071c1c690c302765bec13185a30b5212e43ac96230739162e14885a484cb18441329320897b1b4c04f809b2e6e0c8a19bd26926c2498419b95a282db05b4849800a878b4064005416d82da12f4005416d82da002c2c587650efe234c42081890b760f142558d9d255e04ec84a8af88b771d943bf88d1204605542d48493264212ac2dd458b8b1605b42e585d10b96162c0b6932b001658e465545d1a6562d3a2e5c00b0b161d940b6877f11a621043088eeb0b96124c2d4815526562c021cac1552c460e546eb45cba12a53c46fa458b89aa05b400581890a160f149248189078a25a457c87650efe2344811931b17590f163b2877f11a2408c2dd9321078a162a2ddc6f10b9a319a285c6a123d5135600583152c8a4bac84d859904fe24fa0b6c00b02da12f636a814b096e49c4abf91168953056c94a43f7ad1614420b6c3f702da002c0ad85a90eca12a21fbc16d0eca0fdc09d85a90953124c9908b1c87ef1d943bf88d31082425457a4395874a0bdc1c9c4272e9a275213fc03306f237c4369916e843f1a24980416d8eca002c0b69011072651ca0b6c00b02da055425b93f104fe4a9413194c3176905b6005815502da0c549508c4e82db1d944b492c52642098c249816d043d0e4ea3884932c72227c9c591df189d002e0058393072a2a6c2e58c16872b0e4c1ca800b07ee2adc85f8aca872b002c2e985cb07261d943bd8c6b263e1dfc469884116763fb420c81c7212a04ec0c785a90dea142c72f439387260e5400585c3152911e6b7d826321e10e56005839308f2002c7f6839488f3170c53443c58eca1dfc4698841212a5bec4688849071a578c023877f11a622c430892692642099c465812108f21ed497e439d927e1d6408782f7052e524c2104395aae21d943bf88d31082227c84a813b0b52559437e84b112350e4e2e8800a86db4144013435ba7e2291c146c15f029a2e42138d40d141e0a9a0e6ca5524bd06e6249813b255906965868ae10e6e2bca0cbc2eb064905a61409308827f0cbc6f740219c3e35940cb8ef0801700841ad813f02d22c4409f8169001630b40dc875f0efa237442f88d3113e2a6c1118c27062a114c1aa880d259505a609f8271161a09c40e681b9027e0084005875f0efa234c44f8dfd11ba217c46c87c111622c3c0b48ae112921344229830724c2146c8d08b1282d30c143af877d11a6227c9c584931bfa012c13184e111ba217c46d87c3116223644a481690db2114c227813b06aa0cbc8d58d4305d61b749308e6f0a3606948d08a9c84e30734ae98020839b04fc0e68b0d039a1dec20c81b9027e0084270875f0efa234c44f8dfd2716012c24985a10b5216640b2804f00aa2bcc69b8dcd0e6e4554981807a839b06e409f802100161d7c3be88d3108209c40e6831484e32ea454c8c25272e10ac60d88f526621faa0e6c75f04e21df20e4c6110cfd06e609f800b0ebe1df4469889f17fa2ffc5fd93152716124c0dc88fd160906e63be88d3113e2fec6fe8263271622c45d08b650c7a2c1209fc021001607340e4836d0016008409f83150ebe591414684ab0efa06e45db839518b106e63be88d31162227c0dc436d839204fc01083151896277c554877b051a0f120e4c13f062a072409f802100161d7cb22828d09560db41c943958c2e28f21b6c77d11a622c444f836d0c2e28f44668a8917ae4a94111839c86db1df446988b1113e23441b681b99bfa18440dc439389561df446988b1113e235c30b8a3d119a2f3a0e4c13f062a04fc010875f0efa237442f88d31082591414681c8839b1a6c0e6413f804204fc1adc69b0016073625891c52d960b447e1413f804207341ad813f16322c7498f882714ca)) (q (ReplayFast.packedGroup 6 0x146c52a9525173d0e264c592db24f90e161e08a2f081a076c1698a6902d31b1c03f92ab26ee058c376829906021afc2958e4480eb076c03a816900ea0e1418a407580ea076c1c286f285631b442c28708834728a46158c5f193a17a49e6407583b61a341cc92ab145e102c1c4807505020de4369832700fe4ecc02a82e31cca031a03ac3c107320e1415881db0d1a0e2437f8157145e102c935807f0276535436d800b081a039439382e30da201d49d988ad0a92146c1df8b2514ea068ca458b14877f28a458683b318bd0e261e083850016076c3468a2f255610341c4828106f21b4c71783270e760bcc29c91d725c22d22181c0e706065d321c4c3c107320e1415892ab145e1c64517840b081a0e240ed868d0cf60f041c2800b07324aac03f937702c60cec93e8d9d1b8615cc6c590de8677039411d8437136217acaff80d51eaa3fec8048eef1e3a39dc047833b0132157446f8d628713076c346962e870b076c9558a2f2c6a1bdc41b830107120e14268807f077e28bc0ed86f7071218e4268c68d059642821dfc1630dfa02f44044389945e076c34686f71fc258bcb1a8301057601fc955937702c60efc50785a085130bdc4da41db85120f04517840d03b60e243dd84d1136a0bdc140807f2556151a4dac28107320f040ab83692355268eb9d871689a3002c268831516b9134600589a31fda2d5c5ad8b1515e256c483d84d09347002c7f68b24932b124c9fd46658bce1b6c4e544c387320f0414082fb27120da40ab414f878228bc2058399086e4aac0a7807f254a39a425089e8829f16542618399255628bc206814f0cc90aa615481568fff0e64955814f02c626c414c974d060218f649f863c886f58946d2821108450e261c48281073210dc03f92ab0a8e076a21bc62726250e265178389076e26520d1c8e911d622c43ff9361086e068a1c4c7bb062a0e22477d27d13610e260ed87bb0d260f041cc82b1255601fc0a781632d3a357c8be838911dd0ac61588dd902ad265695781da8f7728bc20683c1130d1bf62508e448ccb0a6431ec7790eb514ee0758a7d2a1510de61a816f19490e26b3289b085430efc0b041db945e102c20683c103b60e241688fed073201fc02788ad011e03546d292091292513406c87ab0d4a418caf4800b19820a8453684d9200a3fe42748436871328bc20683c10f562634517840d07821eac20581db0d4a0e6429d807f0502418c00590772c4a0e2229dc3990d4a1eac4ca8a3d20c60e2611d870519823bcc6b38e7d032229d2150c00b0c79076e1e08a2f081a102c15082d10f560e6403f804f011e03546d2898d025203540ed8799231e367429d927c85433fb415083888a874aac722923487130e649558a2f081a0f043d587990e3240bc831807f26ee058c6af85430b3e129429d8e45055a098417e82e3136a0e244d8918f0bb9150e51792ab0e3201fc1cc937707822aac15686fc854328bc20683c108160b6416982c71fda19343d583a904764aac1cc807f132a1e649bb906302c6002c6af80e50dfa124c2cf84a50a8614fc4d1865b1c8a199413082a105d61d346448c8b1902338c9c78713131d1bf62d08d9d0ea226c407496651c910a8634d88550c620914150881b0f761bf402191a48dfb1bf46664ae780a6023a56cc053207253f40474ad1840a39822a3c1630a8d1ace31586b29557058c5224aa9a2a6168a553d60728ad2a76b1891ac9537153454cd4b70a951ace14c86b3013e1bb254ac1d30b3614cc2f14a7d81d6529a248c60f0ca64b1c31a4273a23e507a137c75909210016137800504e529ce34894629293035c06c870c8d671c1414c86b90d6603744a44a71868a0e22537d19714de3f8c2748fde94df13bc2728fee94db1a948fb4547927e151a534c00b16912996ba086f90dd929562f48ca2947b418c0054a2fac4e4aac5179058886f10dc6218431181d28be13b828716be39124efc0eb2451270e34f911c936b039c06a83889363076c6d24995ac4a470421149878f56418a26fc4df0a2124de314893692ff07fc75349218bd624824b4ce2b08d1252631486ed20ae1c3249bc52b243524ce0f1854a925f586c2ef4921abfe3f0248dc46703cd245e14c80ca91fb1b2c06548f58a5647ea46bc6cb268e0a62466ce591f260f1c79846fd8dfa37922e9c5d32cbd1d063638740915f344469583071a49209e41388af09e613bc6b048af9a9a13d47f148739cea4c2c67648559a523e142758f80904f3f9480084f11ac90a869da82a1065a3e2a1dfc7590b2e39141df47eda9ba10f43f5d62907cd1f0e365854a8dfb13d42758dda8b7716ec37e420b84164bfa377c6ef1a29173e8b080e58b9e03923dad45f1905173eab285ce8f073ccc0ca8e408953333c254474d88722aea37ecfab288e34da377cf2d09d63cc2065c0cb0d811bb636086c301420a62370cef11aca064473c469b9a1e3c6c2758f1684174d2c105430b9dea36bc1858f208cff19fc68d84e91a3119fe27684f51e8d18c668e8f4909d63d4a0d0c1a10c6118f6660870520150c5e18b954c8c63346c68b84e31a3106860d084f109d63cfa0d0c1a11e8d174e9ad94248ba31b7c45744d597a61354a0e8d348b9f173c2e08ac48b973efc7d986a91ec516ee2dd8d3509d234ca2ddc4ed288516de12296cd2de1162e69d8fbd09d6) (q (ReplayFast.packedGroup 6 0x1c740ec90470216134a1bec07506f91c9e17d87b7155624dc39348ffabea165440583b88e4f0e9c6f845198a4e1b0a1bec37d0016146447f893506fa002cb7d82630e4e1ede17d9389110224dc04d80b9137601cc53e87b68e4f1cdc3b2877f11ba217c468884920461c9c57149358eca1dfc46e885f11a2408c57a8b0121e6522c66a835d0db62bf43f88ade91ff2bcc1be873700162c14570893505f6452c958893711ba098c42f8b0e8e4f249c5778cd5141d146647f837d001627a457c875f0a3210ac393952106aa4e2413196fb16151c9e47f89e906fa002c28c842b2a8650b228cc2fb126e59d493684250e4e1462587c88114aa02e44dd49e986fa23fc28f800a8ccb522c33292ee93970bec0ab48ff86fa002c4e58ae911fe002a3fdc7fb0dd1272e39b8af911ff4d342ca86e925222b6425c81d90531239e18080728e97179c4e5471d8b2a23fc83f451fa69a02b21bec0750ebe147c99084932296234c3a588d90db22434308884111a20df45808b13071a59fa1bec6d906fa350c36d8df30e5659e228fc0750a3e071c3a5862f162254ac5ac871d087242fc5a2471d8db2452c46c87c111a621044f4857d16a61c741aa8b450b2a5bec84a826302760eec300832110164a94afa857b083a239a19bd52b066d1d2e224851f2a5601d48a588d90f82234c458889f066e2bb457786111bfa1b7c3a595ba866f452c469889f0ebe1cdc0e38b010c220cdc6fe47bb8db61fc2056c52d08b21a743aa80ac8f430bec936918325c6282a28fc0750f42147c57c87372df6098c8868ae88a3f1e84a95914b11b21f043dd8c2115f24ac41318b090a3e2c3a584d14b11a2408c46c87c12a6617e4a3347bb95c21cdc57c47a1a2962344811875f0a5a2c2493e85e70f421eeca0a4b099612188c5784b098a5a54ac365914b11a2408c469889f0ebe150c3aa860d0c5218ac94585e70f4210ac31984930f86169c02a857a95e3165456cc88525161b6caf94aab85f61fc4381815694db17a459a4a69a596388c44e4627874a189a52ad26d217a4e22517c6231a3d283eb7d838d2a2e4a5c879843125de41e437381ff2a5e49e24f4d14b11b21f04449860f0fe654cc2718cd693b71b947e8480387061a34b5d46278c56200a13fc02b04fd1806313860090770f1c41d49b5a8f65c4a37dc6270df526c62cb95e88d2f433c34b49238eb238a2477c7592319019e03389da91bf383491148c5803e456a456c07523a505fe023817e8c030e9498944cf88925a82069c09f01a501c602a8070891b4d7c24640ad815a1804267483b867220ea28cc09d0a311ede08487b6906f3d0485b480985d6479a28fc2fb0a3d1ffe6e185f28fd71b3417d926f2e9a3f5c06547bb88561b6cb3a47818e9e348c5c84771816a3e8239ec39f1bd51c66298927c8e1f0aac40146ff87fe3f0a146c755051a169a12fc39f087a4b446ec825e8dfb0bdc8bb46fb87423bfa379c5f32c6215dc39e46b98bd63f047d58fb91a6e13ac63246a1842638ea31ec301140518e62e6957c8abb14b422c454785f623122a1c52d110a257c4a4856b112914ee12296cd09ed144e3d5879889a3060495b86688817121420544c393e2153221bc6231245103629380ec8817415491e43f78276015a1fac7550d7d0efe618876f0ee2328a02bd29d00ad0ede75b8e3f032234421cec2fb07250e16292927c86e3131c55d433b89761922181cad905c50aa6314831485435504110428981a2023a143c4c709210a06a568055068602f42a280d9290509de306928284bf1fac21141618df21b020a0c5eb028101d69558075050e09dc49f81610b4501d603a905883b73b948b188f283ab0a5c0d1c60f0ca905a62bb895e82c71c542bc839c829f0fdc2a2407587ea01d209cc7a3168d01fe1aa926680eb04e4071813905120a0403f92ab1c8a01d41cc81db145e10340b1814f2341058e09c8289050201fc9558e45094a0f04517840d0986002c0ed86d300ea4a4c3959617169104e67f68138829f1de49cf413980ea0f0409c814f07321c3c074853b0ae215dc01788ee829f04e41cc81db145e102c20683c10df6055c35c814f02c603940b44163878228bc20681db02721bec1cc81570d8e1aec180807520261e6439387210e4a058c2a28895050e1294a26857b1691053e1e0839902ae0c0403a92ab145e10340a7807f050e18f20b4c3c103b61b1c03a875f0f02234481188d3105e04e41cc86fb02ae1aec180901305d61b6c3cc87270e421c940b185450a9222541318287094a028ca26857b16360c4ca458ae082c70b8c40c85488273076c09c816300ea144a0a7c075078228bc206814f0ffd04e6517840d078204e42058399086e05a41db82772bea150c7348a6882d328bc20683c10272076c0b4816300ea0e64955840b03460754171837102ae097c019802f003a0a843bc917c8543002c4d880e90a6a0cea0ead0130551068e662853b0606471a0b4c2d124e622b403f413983b61b1c0b183c1145e102c1cc8437255605a41db8277050e0b2c39d85a5127e14dc35f86c30c520a6417f813903aa475a0b4c16903b5058e517840d0782102c0ed80750d421a5416c82d302d20e14395859500fe058c005839925561b443bc80e503461d6c1508d9d0c1a097c249863308422274215944d204602f444a8fdb1b56) (ReplayFast.packedGroup 6 0x1af40fb87c300aa0d9a0fbc5eb078612e4137811b024e04a433481f72bce34e47ba8f0d00de39721d1c56b0e190e0e1d1908a86672bbc042422f86ea49fa030c0610b490776b668cd8810b0ccc0ee83f9010a0b041c14085810a0fe43f640858666077421e82ab010a08bc1fc84690e7e5372259c0851f8a0aac203c4a10b45077619983f903ba1ddc1598b230d260ba41ba82e509660a520eec33303ba0fe41c1c4a121690dbe69c8ed71e6a3f247d680f9080d077626181dd05560ccc1fc94dd087a0facb14874f06de0fe41ba825f087a53741c1910f1c221e5c31080e903ae19cc4af4621870629344ea853116a9130e19983f9087a0fac3a8969889431d4447c436f82be08ba0eec43d07f211a40ee95d7209a0f9a110ce5b1a6e0f0c37a8e0b1ab604749a041dd87f211a4261833309420fe41b78675055e1c7c23486210f5e08840ee94dc844341948b382208f5f0fe41b787ae8c430af42d1944b03c641944b344a187f211a425084c384065372250c3f908d20dbc33a82ab0b464414157871f0c4205340af80350942130a310c2af20ca259c11c81150e110dbe1fc8469040a060409992f72d310cce85780e507f2254c8c89160849301a4124427d84fa2ffc2d0424984920ccc1b7427d8dae188413e864897ff1d54a17893e97fb080c0cf4bcb8bd22f2a5fbd68b2d7e4e4c2a248a991521ab25e5c76917952f4e8eb85489797544488f94fa8fd714a43f54bbd8d12186c9014aef936243c490292709067187444243eb873e0fac21147eb8b36585cb1885dc8c531ddc577455b931e156c693437790664b62139c6250b2a548a0b0c27316fd02be1cf83790da645ac936928f05f602bc222862902c105ae1cf926d251e110c31487eb06ee05aa314c629039e0a646f880b511012c163bb82e9056626c45b3893f006a2c142d14bb383be0c8a5aac16924f90e861d08b549743057c90c85a68cfb1654350883721ea463c33e808f0cd12e7e1d082ab20aa0974877428784d20a1a5c8c77511f31d543ac88f88d4358a43508b20926b165449a4b898dbe53e43cf4b71a502280a5b4c9b1140612e40af85a889671a4c159877700360214259961f05ca1d64a934b058746049c5824b67803643d43ac961e96cb0e7c9364a3d8eee0acc51e4b5fa0a6352c2a54b59a25e4fea538c94914e128fe8b28a3e84ff09fc01a4b5584ea43f259ecdf1021d2cee945888508e64a448c7820f1c652c8e3499742964316544974b15a13644b413a82f728d52c4e0439238835712e40d54b118d964a2c2968168960b0acca7a4af38b862cd2577d4f5024e587a419c6db1065137e06c858709bd1c3e1cf870e948716547014a3d8d1a45c2397c6c702c1162639785488b0b5bbc3e34583813e026c19145238172169228bc2f70049058e36f816286ff03ac1a884d70d0109be49f803506fe12946c7852b265209ba18dc937094a14ac18d854a88bf10f48d74441813e43b2174c02f07420aacb0f422fa3522912114c73505d1054622f85170b1216141b5800b0d960df43bd802d02a21e6439280e521361d54114415186d601d422f85170ef6054420c872b1f85054622f851702a21c94903415186fa0dac005845f0a2e00b42c4858302a214dc291822882a31b2c35f86c3144a08bc0a28151053108a622082290819283e36594d912fe239a28bc37d06d6002c4bf86cb29b2117c28b9655122d25fe36584a50a56151228bc36b0016117c1be86cb29b2145c01687211b1e280c31e862b25f1245e01689bb0c7a055a48ac0b7287d196e14a825123b115c60e7842682d305a435f44658a5600d2231c1cf0dd9117e1b5877b0f5628f2220c151028a2b7a20dcd3b1b82373a1b5c07501890be62c390cc85eb094416f4145839e05140f242538d96149c2b58544818b54ac1be841b0db202ec8a588d3113e0314115823304a6124c25584a509724d1c17c9063245a4dd492f82f504c603b431b937b0a4e18342b586be85f3227c9c5837d08361b6405d82f903d248b49ba925f04a24bca17cc13b08bd094e1be80c5046608ac20d86d92ce65034b3185651aae0dac9ba82f5297103161be841b2296234c44f80bb2e464d0c96683fd03ce04ec0a696250882124c25584a50b3e4e2c01a902f08be0a6417c917526ea4b8c192921b0ae232c48208463011e094c6d9865b09ae031222fc6d90176071c48a887688830df420d92cd029a0ff49a196732e2214ac01a82f915dd106ea95837d083618bc18a83d1131a117c232956908821d54314928111cd11061e8845f2ad248b41198231045610345218a0f12ea14ac2108bcb00e5106e1be83fd2686106c18a89b111cd0ff60af83fc88370df49a1842b08360c5422086231486421c20e92f90ef31b6c427441b86fa4d0c3bd8779062a0f44a95843f08360ff40f2841d039e245a20dc14d02be0a6447e8301083607ee49f837e83ef07dc4bf8e2483ef07dc0fd8e5c95df0dd49ba4ae18222433256fcd8f25f20c0401a4a439fae10320a8c15107f9283e365921b0602290c809854527520b7c170882d141d27a63ab96230c5618a40118a19205227a2507c54b0a8a14349d949e98c5618a43ab86cb0842008c35e854a881b1b2c97c86bf144a10324cac9950b41000e0e992891736000a473c8e71431134e0ec81590686134a49ad28b2522)))) (q (q (ReplayFast.packedGroup 6 0x56dc3bf4389856a56b4634860f11861dd42008c6d071223b436c890c87130e7c37592b92a8e10ac45991af11425c0a1acc2b518d2183ca018c6f11861dd420081db18d901fe15a95ad18d2183c03f8c6f0e6e2de41c49035237d01fe1ac8c3707121b1c46187a50d3e300c218864516f209a441c807f22b919168df903112050e261ac8c37056a31a463686e50a0e2de4322835507121c5c5b288bd08565122283cd6f0a0d191615a8c690dca4e2413188391dca300c2158b6486b30ad4634835918de1e9c20996a918da4d54131826916f25bcc1c4938886b30ea406287372de62de215ac6f7056a427461b42b58dee0ad44c88c02856b1a2c636864518ce0ad436d864d13d6279c1ac870b80ea2efa1acd48b11e2217c475884d11d221042188839071a425494b844d089e099c135907920da07c49cd811d06b21fd499e87b08def191434582b50db631bc21c82b30eee213c2158d888d17191463382b50db61bdc635868b18de1d7c339884f0efe10ac46988b12bca1a6e17592ce8d175cac3228c67056a1b6c5bc8075177e09a43458c03107230dc1b5909d18dd1a2e5bc8075177e19146338737132231ba322cbbd049e2de46bf8c6d0d1631bc84e8c3718061a2430d864506ba01d45df82632a291a2e60180751bba2efc33cc2632df50ad6345867918da3f8482982b51aa214dc34142b5856a31bc63381510cf231b451e868a8cf30ad46378075177e19e45bc869b0e6e319a34dd54500ea2efc601838d0d36234c42083af04c6377234dc2b5229631ba33cc68b0d9a093c38882b518de1a2c21c8777056610da15ac68b056a319c3b9862300ea2efc348909d14e619e461b90530566494c7f08c030d9a31b450d8b788d1701d45df868b18de1a6c3858c672a8a5bec601470b98d61844a01469b8d1631bc6358075177e098c6ee8c6704d22de43af914b11b24c8436c869b0d1a2434636469b98de377463384930ce60acc3bb867b222a414c66d91a68d1731ac03a8bbf0c9a427461b869b18ce18443458c6d0dbe1c2c135899118060e343b584312b621a3ca1b88e92212210445888cb103642549b0847d024234fa385d09d186e1a4403a8bbf107256bc601469ba13a30dc3b9869118d601d45df861b049e551433c8b7918060a5c1c6843120f21a3c4258c6d1082538c131826929aa319a347c76b267e0f2215ad1d528dd04d68358134847f1a6c68684f509d2342a09ac6910e82165c2cc87590eaa1d44a44823b0f1a16a4345879703d2072c11f819f01ae045409a87510f1a1e5c2cb8755255e53645b4951f056a245a09ac70b062a1a3c09a83268e835914503428980320a2239fc2fb29991bd6328856127791ae603580990ab2449a350c32d19b119f63a096028ceb4ac473146218422005a2e7c5cf0ce61b4431087550cea598c5e385a68ceb173c33986210eaa426c25584930b9e19cc310860d1dee5944a0b46218d1a188425584a52ca519ce1b5800a8c431a3415985a10eb2165443291a12b9a45fa2e7ca3d02a115760c981951a11150e413922b0ba5148e36387388a3b094403a829489a3129425c8a02899f2d64a3344c38d9615742a143e1a51e1d5c22c438985f61b341b4837501961d5c0ab43718c3a44f417d942f126e01cc4dd835113950dbe1349212855350ec45240f581ea453a137d09b0ea21e4a0fbc8610a39077688190f90b6a157cba78d8c838b52244a494530e1905064138cdb0ba5046e0f58bfd03d10396b19842280ef137426d80d9232900de58280612aca1dec01b8f33023612847e1833301ca01da08dcfc307864ecc16d82d51b9a3dcc785832d03b903962e784a11e6616849c986631f5617ac35c8fc10e4622d43e840778ef6173c38895651e6601a47e1823b1daa2df403b87e309b63eac07293b32e8e0b6c16a8dcd1f7236fc7b9962b0126154c70d40e5aaca1dec11d8ed51452173c3f184db2aca08ec76a875f0786168487a849305520594775874f024e04a45dd8ad92c22050408d87be80ef3f0c705807727660b6c16a8dcd1ee658ac0208be280ef382c76a83c31a6e01dc3e49103100a232472d9629038a3a92030c03700c203941cf862881cb412c0fb4061806e0ccc137836f01ca018449084a10cc50dbe01b877505d21dd45b38b6905531f8c0b289fb126109be13781f781ca07da137cb910b450886632836e823755943698fc328421ae201bc0370ef60acc2e782ab16d255947e182bd1e160b0c7b982c91a6e0acc1578333078608ec76a8b7d04421f8c26d826f0d42351c33e8e5b023601ba137c5eb0d721c8c8eb84452c29088676a8f731a6e382c110962907c23a94ad2919e80c3039403087e309b63eaa0fbd0b7124100de01b88c30666039449082b3055603941c48fab16d20186072823b1daa2c9459f822306e2133a01bc0370566173cad782b30b9e1dd415582c3057a497c030925500aa24fc0b293890705018615e82c9055607dc291806083ef0aac25c8fc4806f0acc2e795af057a0b2415581f7127e00dc0d5c15f035500de19982ab127e00dc2ca85eb0b320acc352877505920f0c25c911300aa464c2a683eb2a1245b454c84d107c2107407795e71a7239748af8ea683ef0acc3529523055607dc1548b7083ef0acc35287752a460af416182c905560ccc11d8d810c5a24d436585a32a12) (q (ReplayFast.packedGroup 6 0x3adc766826d1d8d0e061c0840d1a0613a4682440d89d613b477443819dc2340427a8ee2859b19fc31842c19f7e34f42758fb085730ae416d82c1059a3c3c79b8a211f950ae669e86511a760b0c68a4231862a05f636582b902fa0e7cb118953232201d496882ff087a0ccc11889e90d7e0e8c50742b987f210f41c0871f08d205f41fc839f2c46254c8c892d105fe5bcc20686bf057225742a48107092110361d1894909210e06206838102fa0e7cb1192d105fe5bcc2338dc312821246365889488cf0fe4a6e843d1f8e0b0c1f3849128ed1036206846720c512460be83f912a6464415c84c2881b179c1c0817d07f2254c8c892d105fe5bcc21e846d0f2e0ae435f83a311290ae63aa874f0bba41120bec3f923224b44a6e843d089225d42488db30572130423385230b26130420683f9073e588ca6e843d02f9164e1618fcb0f363e62291c3c31f2e3f247868ed703e60cf421d8851103a336479a82c31f8d1306a6e839f2c460fe403a92d105fe10f4260440d873e588c03a843d0a4653740e5839f2c464b448c889750d7a0e0420642b989224b4418096f329ba0ae40e78d070b26119c16792251fd214722c9c2b9073e588c03a843d0a473afc19942b9a9ba0e7cb1183f900ea4b4417f843d057213062348333046a149c71842b987f20e7cb1194dd087a0ae40bec7ed07ce05f4a3b85311499124696886b70f31116611980ec88a7057c49f44518f52148a207c4c126a90dbe13185b2832f08544bc41538c3a291a001cb3102a6322c0018c4107820dbc0cb843886df2cc42f782e5936a0c52001c2e500050d6625d81c32b250b962158b31086230349f18c7680070b94598815319162804427942d1d26179c10c8359190e000c63b435982a6322c36d84490d4e517caa2800a85cb054c6458b31087201d40cb42b58c3a50bc05682fb24de116447a807313765c1c94787a12e9a2aac80e8a2e82a7054c55c82e51882088c1ac4257864a0bdc5b441539662054c4fb8c4082a7095c03f914711e2217c474884106de303459882b518fe054c5e494e51dba2e0a0a9cb311402054c98e840e86df01fc59891b31792095c15a8c7f1402451c474889f28e241ac58a8493190a0dbc5c1435984ae1244227425784ae30342188c4105cb1e9c4c68b3084af10ac200877507d60e7c3ba8a01080646bc210825722590ad66be8c0d056a0d541ac8c4100ea2f2417283898bd201fa172c431071a0e241e495ef052e098c34c82e0856b30341ac807517920e343b58c41086254549e7844d04c61b6c42e884d252e41e40b38297056a1b5c89e96910f690ad615a8ab907121a6417282e116265b9215ac2b508a242bc62084530856428c248c8592046451c03f4453831211441c4877507d511466068451086231041acc7a716620d643cc4451871a3fdc03f43c98ed60f24ac190a487970e3421892d28713100403f8389181a01d45e48417157205bc34c841318824a5c67087c504c623c489887b529150e26342881300ea2f24606826329c620fc424838d00fe105c84e8ab90bca31021acd3e70d920c5215ac0751791065e3af877f11a60ad40cb8c84856b1d7c3bf88d318fe2f2439b8b8314020ad431180bb0416098c43b813b16ca460c8b5896f25990ad63af877f11a622c444f8c7f17921cdc5c18265190d065e63f8bc90e6e2e0c458864d0c1e0ad43da8c8728061ab41318196856b31fc3078bc90e6e2e0c44f820b04c633fc43b8637071604ec249926d0886247a105c0bb110101fe385820b186e01fc6339285056a082c61b87a700fe46e463342b598da31bc15a8b0918d10bb630e970e84170ad4634820b0dca1bac6368c6b00fe319c14ec6952415082e15a95ad00fe319c105883918060a7463682ed18de0d6421593cf06ba2de48758401050a11421acc20b1072300c14e8c6d073e0d649368b7925b222fc41792d520190d66105883918060a7463682ed18de1dd403f8c67056a1c1420089d7050a3c42176c39f056a31a48a5884f11b210ac3e092d916f210845b282eb230e31aa14ec20b056a56b403f8c67053a31bc3bf88d310820ed409d9294853b082c41c892884170ad4ad6807f18ce098c105829d0f3e4f3c47488b105da31b4a0396bd0c1a1ab463542ed86aa0ad4634835d2aee2de463586d7136d0a7610582b52b5a31a4215843118060a741768c6d06ba2de49dc8b6518d655dc45188ed164e1e740e98c6485db098c03f8ad518cd0a762188c030856082c03f8c67053a2de45b28c6b05da31b4ac38b2685db0ad463495ad2aee22dc451885f11da114c2fd879c853b0a742188c030856098c03f8c67060a0bb4636835922620c5459343598d3254dc63742ed873e5af4a038dd90e9e3862105c2b52b5a01fc63382eb04164f3c14ec42b08624b3c601420b85d6098c1aa830716f21b5c19041258826082a03fc07f18d604945bc8269053a5754601429d873e0d62092c07f18d6164c61b838918d6300c3398c6f146a10ac092420b8d3e082a092c38d060a0ad463486eb2b5a183c4f589e70f3e50dca9288e911d6232c426847d07960f24092829b053a0bb441491230f66271c13584908b2701fc63582b518d21bacad6860f13d6279c1c48c0308620e3441c948b2a4a099c13588e91082232c84a812108fa164a1c4c2b52b5a31a41cf838918de) (ReplayFast.packedGroup 6 0x3cd487c904709961e948a0412d9e5616846ce87510eb204b425081831c82063c0fc81791a2907e62708f33007e4bd43e487cb2206205c24c8011117616b42f58f34831f3ccc028974719b63cb42548aae827f04fc97b8e4100a23ccc85f903d1e6a16b455e413f80a204fc29b8f33031e167c2ee8ab10b822af20c7ca0d0f5246f209fd7470f2e04fca0d9474827f1594499906480a307e475c80511a2a3ccc3c1819b25ee37e2028c0511e62062409f8df92e8e05e62868f36827f0144798818920723552038d2af276501460bc80711e5a01ac02881f91d7206240778239047607b41018209040e11247458f351e5202541b28819242e0c1409f8f2482f301440fc8eb903c637e40bc805103f23ae40f18df907ca39040c78f32828701ac077882d05aa3cac77a8475009241bc436881721d21ec424e826702850f960288189276607e475c820503c6026c259818480e301440fc8eb903120d949d984ff00ea01c42d4436580a207e475c81791bf2078c0c480ef07ca081411c405186ca01441f2c7831a2901460288f2b031203bc029922686cb06240fc8eb9040a0614250904c82f3130c68a40519b5e03dc0c480ef00a2138427184f11e5a345479b82d5011e0b6c77a801f1e4a0c348a68ded0fb63ce441e833106c901466d780511a2a05e43e587d7267101466d78505003e014477a8f37008a0f9416d8f25229a1f643ee8867110e5b3c79c8ded0f8e3cb2282cdaf031203bc0478f3707cb1414799886b1e5907e60fc83e51bf2066479943e583120f9468a80ef009e023c255812703121884b6181828987066c79943099e62182479941f99e66064c720410b89fa3cda077cf3301de36bc08385611d7103be2ad8d151e66035426185b31e56034406c81f901ae164c75c89891e4a156c68a8f33021603bc7988ffd25da1f243e98305061a0c2443088871dea3c84894926b1e721a9c35d97951e5d16ce06880d903f2035c2c98eb913123c942ad8d15021616cc9768305061a0c2477a8f2100be14743208f368b67156c68a8f3301aa130e0c487830336130a2c9cf330ac303bc3048f308ab73ccc0778f31021a148e3048eb883f303bc798812f9e6a17f4799410b81de3cc406c84e11e6613bc2748f2b03f23cb2077c10b022236bc68a8523242204bc79c81111a2a03bc07a8f3287bf107474540f589e613b47958f37026e3cb2077c7cb0fae044468a810b1b5e00e408a8eb9022e3c9407780f503e607bc79483df1d1503d63e587d70a4604bc79c81111a2a042c6d781171e4a03d4976914d060a0c2477a8be91e4103d679780f50ab63cb207acf330f9243e43e6812f1e72044468a8065021636bc04981151d72045c79280d50ab2271cb59861301ea16ac3268f291e423cd49d291fd0d6a1c94379455b825e3ce4088811705ce1c8c33089488a47044468a81151d720f960ce8f32825f3ccc0778111021636bc08a8eb9025e3cac68a803909e6446497a43df814a0c240e0c41d1e4104be08b8f250662044468a8065021636bc01c8093022a3ae407784fb1e5a158479984ed25ea1f243e5861310f61f5c79481ef03e23a2c720812f229a3bd2097c111022a04bc0e09628825f04bc088811501aa03447bd83df07ca354c24282551a91130e00b8df88983184405d93790af2156a25dc2632d7912463b784310dca4f3a246c6df2d2a5522191c1d305f60c8a233c4670c0e180c4454467a25618148c241d183a2167494844578a2a0c52228c2132c61104636f925f26ea098c1758cd1286e405c45943efa9a60fbc30e8473060212ec246440d84c64ba21e7c28521e10ede16c82c304390ad6a3d82b4869f2ffc938434d8b2a26c487a83dc860f0c1c5ab4323a41e47ba183c3070a2a32ca183c31514a202ec65982bf83a616544fa971b084e0bdc5b842b785ee0c0418a42af85e60c8a153c6d913e24acc138426d93e20a9a12cd2b911da1f04a1b8e6b134617420aec9cb24da0d440ae41ab8e0a0d3c80980ca80ef138403b939309b65afc018818310e5058603a8161057e0b1415d82c7052e09641e983cf055e0aac13680750ebe1dfc46c889316fe071c15b81a30dca1b6c03a86cb1b1e06ac3f984932cc62c0439d842323ae075c57c41ab805a06ac50c42b7a2622f5c71b8afa84db01d45ec8e3715f909663af877f11a2212414b901304b22eac5dc9079071635ea12cc00b2262404c3af877f11a22124811829704b21b1c0a88bb71752522c83c86db07161b043158cc484b305445db8ba919aa2f920b0c2bb058e0fe40b0836b255209620c6c01d2d6d058603a8413069a2d8c0b083f908222a448098449057e0b1415d82c7115e063415b826c831b404c5b18171152211248828307031a09b2183cdf71c020c1c702426d881a114413683b71c9511461db8e50881b38fc1dbd62508490d361fc9013057e0aec8d54161882601d41fc9013057e0aec14b842b069a05845b1434d88220fe41a6802f2286115c20980751522404c22482bf058a0aec16383b7115e119c15bc40d032222ba0b0cbed23863fc40e3816117e509661fc901308260afc16282bb058e0a5c03a8be117ce2ea4a958be5056e096422844679c9609b47284451a9da23da15bc36b17c2404c2248297056e0d3c8a588d911262dfc0e3845117ca1b947c68d671eda09b478f440d9a12))) (q (ReplayFast.packedGroup 6 0x1448248d1500763ccc05484ed1b5e03042a0881712f63caa02cc0491d723cb401c8f330b563cd402c8f31216e40f202ccf2d1e6601c40248eb900b2412468a84ed02f23cbc02880391bf200ec07e812d00f101660788d151e5a3ccc2d58f350232012475c8071040a03e4b188daf1e62016405f8f2a82333cb479985ab1e6a03c468a8f2d1e6613b408c8071026600e46fc803b00923ae410281791e5e3cb423d806b0132014407c8daf0136077cb188e8b1e62047c07e80bf00f23cac3e484830f5a090c01a41198072168a07cc0491d7201c41029631002103c60248eb900e2081401c81ad080e0612038cf2d1c82492c0bc8f2f1e5a01c43fa887d20e101c60bc8f2f1e5a390423d855900e200e46fc811d00d602640288d8d17e25bb479a8e8b1e523cdc16a8ef5008e03c4290887f0f66091c0e040f181de02744a58179083a4db2038ce411e5a05e479780391bf2014468a803b01e203e403889c681f3345479680f589da3cca078ce4124963cb205fc1791e5e0144052d33b03ee1f22038c87110ea41743e980bf2c41019690485a680933ccc2ff81791e5e3cd402485590aa23cb4798818313363caa024cf35009201940f18f3080cb03c479c8f33009203d468a807109c2029479481f31e6a08640bc8f2f013200e407781831e5640e40dd8213248a38cc7968f21066a01ac3f38f37107a0b5416d8ef51e9a3c92024c0f11e72029479481f31e663cd40bc8f2f013200e46fc80ef0092345401d80f925ea01943e587cf066a1f5c40a8e330232083c6d786091d163cc430c85411e5501260788f39014a3ca4038804903ba0cbc079c1ed1e49012679a806b1e5a0c240248f2a80e33cd410c8039020203cc07f8f311b5e3c9404d80c9042606ec03841dd81e23ce40528f291e6607cc0bc8f2f013221ec408912710ce014409186091e4a3cc4658850903f23caa08cc1f3007237e402880112622048c11383051e4a112408c40f1814a3ca40f98f331e6a05e47978099007237e402886db067a060c795830b1b5e0104079801101e201944cd8f2d00d611ec729925d057220440918f2480cb019419540f183063cac7998f3509c203c468a84ed03b903c61858daf002200e46fc80f303063cac0528f29067a07cc79a81791e5e02644cd8f2d00d61f8479b87d705aa03c4988432ba1ae4bd2185c1831e563ccc30485411e610c2627f9244809305e47978477007237e402493ac83f305e47978477007237e40248498814b029407bc0390b51029679a8309014a345479b821501de15a44bc8f2102f20b5416d8ef51e4a03dc79c872306a227fcb9e91fc81ef091c0bc8f2f007237e435491510a8236ba052c3091e66029427684fb1e59029607c80391bf200ec79a821501de0c242b489791e423ccc97a87cb0fae15046d780a508aa0c2c07b8f2483db0b6c79b41e39e66138427784e91e5607769228f2c834f44042f5418f89c6154c6c685b50ffa21d49004183807224920bcc1791b5e00e4a9e418181de08140d6808f003606020bcc039002214dc2d44173adea01e2078cef5061a3c9479b80391bf2010402882db1a2a03c48f940f7859e3cda008cf3701ee00e46fc8173023a39040088f3101de20b40d685231e6503de68a80391bf23cc407b804100a247ca0b9cf3101ee00e46fc804100a245a2008cf311e5600442778f3280233cc47958051007237e499c87d90fde03dc97e801110d104fe3d2868d26b9048e07f918a808b16b40b9403982463cb409f847f00723cc479980450bfa05ce8fa8f34827f00e47988f3302463cb46ce817282473ccc01c8f3109d2011403f85af1c824bdc29140459e6600e479884e109563cac6ce81731e5a14440918045027e36ba091c5af024606a4720413f8956367479980391e6204fc79681738c1217f475c8f350ae6413a09fc4ab1e6600e479884bf0a2218242fe8eb91e6a06cc10481e32cd1011683780450b09048e2d585af1e6a48cc720403980723cb4021c9b12efa3cda01cc9b11e66014401c8eb900863cac6ce84e508ea17fc0c18f350b0217b40f68215041e084c1f38e8b1c82048c2d781730fea1ff440b8889092e05442ea404380723ae479980430bfe114479a40a989da05e2021c5371e5e15642a084611b5e00e40358f3301de39042d7813f1e6e010c276882d1a29010e75c8e4103e203cc02881bf05aa0b6c77a8f250086453418687d90faa02a43fb861306562fc479483df1e4104fe2d7913e807300e4a08813e82f35bd47fe413f9e6601447958d9d207a24ec97b8f351d1639042d6905f13c100e601c81551e6626c409f8f2b0b4236740c184e1031e140c0ee81a720d205e475c41dd9a2a00fc79980511c822f6c0df903d12763cd474585ad17e21fd43fe881711120d9424f418f9e6626c409f8f2b007236740c1858109c216840aa80511e5a11d40c78e4117b616bc0fc8f3503ba218c447849706cb0df42ea41f9a07a4d5a0c7c1a71d7217fc8338f34830747c479684e500fe16bc2d58e411e6a084c81d413f9e6600e42a084ab0a6e3cbc09f81b31d723ccc0778f370e62411c0bcc5ff1e6904fe6d7805101de34540c18f2d09da3ff4096c7c910c241c201cc0ef027e3ae4799812d2072150425585371a2a36bc797803902f23cb40c1c5671b6105e607784ed08f6156497a85ff0f92) (q (ReplayFast.packedGroup 6 0x179c8e84229842630ec11483c3087232040018243107e408cad5936b18f9090e1098c3b07822f0c84a8239827642dc5a04229842630ec1e1843919021e9c4c64213842610e46408c07165601d45e1838d086201fc12685e91fee059c9e68ab3043205544d44227882e09ba109c449073e27cc6388b2b27c6074c8e88595247e26342c892810a52109c12e8a02841f0dd46b882850f1d081634891ec83ff183c37288e911d623b444f88a10f824fec66b84e30e29078e3b786e503c5075645081d483f312dc2b741f78db601120f6c7730d0a485432341e3886210220eec77f11a6236441787c101c3403407092d8838308c41b541bb8f4e4d120dcd52b034a1a920d3c37523560bdc220912c830b0dd422094dd25a210f41fc82f70e3e11a4a25810703be080c8968238830707340dc8e6683034fec44f88bf113a408c372941f0cd6519c66a909082f3098c13484ad195902a6027836c80e301d4002c071151e02a454180050afa05e454587730d222a14b4f876901e641f40e386db0d96188c2b68a731b1e135a0bcc76701522a0c0388a8f0afa5a7c9f441738dca298c0b0c8570e29001654880051512240457740a9a17e2a1a038ca6100b22a44ac38005151101663d2898c800b1dec054800501521dec33980711516071c3088059151e500c131880280b3016453b80a9038e1b640a340598ef60c1402c40a9920229840548a8682874dfc2ca92a500fa4a42002c005152101c60e38611152219cca7488d311a222c481186eb00e101e617592d080b32a4402c8a8106d601e41fc825e80f32a4402c8137150101665488079229623448118a77150e1d7c02780a500b2565209bc17d06d504c65059165001504be30b88a90ca5047e3b393ce809f01d4027839f269a04c42ca86e9254a047c3688bad025e007402a94590bb2152a027c075240e04c495287a90f4a04bc02a8159009e54a4a3484190e6208a2097d34d02621654374811f08ae1b44097836682670bf4a984131823e4d3425285950ff612e44dd84570da201d45d6812f1b862a72097c027269a14b4292852917de49044dd8422825b282c210411f825e4d34096811f026602ec05c81310bae069a099c3790da24d34097812d017204c408f8133235656340ec84a51be104ce097934d025a02e409881d925c21b4417b82f3006a475c25296168263178c3ac8f151c2d04be368879906f204bc29480a10da237c4193829301720bdc01a412f823e14a4292802f003649042bd411fa6be047ca69935f0bba166c09680b904fd04b697086d10a92162415791d6823f02b403a80268233074c36f8cd126c20bac28d810b8cde109a07ec6df0db2130207cc201087503dea1895bf026103d6b6d84b702960a32079c57d2a9503c6179843f084903be36a94dd087a075c07783dd094e1faa077c6d5052202e4a2540c5936a115a060c17d038d02960528b01133202a45ee40bf8ef61eac4c640a98b2a0744578928105310296580914b11a622c444f875f038e0b945f282650629022636f905a80fb015409481e102c901e6224800580160f0c0e38a810ebe452c46988d911a2227c45888930f82408c0028079151237f4308807d15161bac5bf93332a22194ca6f8e3d0abe11ec6fd407d838e001453b914b11a6227c540800b116223643e088d1204601e45448dfd0c220e6c547800b0eee452c4698a81116223643e088d12046001403c8a890b9e298203cca77120201e4545877705663774aa2861b04f21b6c96c923b151e10ac34194db073e354cb1d83f080f3071ca8894df0bce146c93e8a86800b452c468902311a622c444f800b038e0e7c03c80051bfa2a241279547151501e630886171512093c54540058016452c468902311a622c40e380050db601c2002c263060a002c1cf914b11b2224c46988b10786071c5408079085610cc21082eb00fa2a2c3758b7f2bca336444d800480fb1ddc159873c80f3452c46890230ebe071c95c884f151e1bac1bc8a8b0eee1a34159873b05c6022433d4071a4761ab4215869a80b310ac03c8a7f08622a0402c8755110a01c45424079873e01e4548859525222b64b14874f0c46592c0b083f080f32a1403c8755252258a422e4079910a01c636d909680b31b2c0be92bb1522031494c8a8880a31d841e28654803300ac04f801901420a5436686c48093098c7a5404588624f3a021c4fd272500e6a72884110b657bc2fd9372802300e4008818302163caa01cc011008a135c24480430072169a022c0431e5600ec68a801102f23cbc0288567014a3cc2021c01108fe13ec26b8f310ae604ba01dcf371e66004407b84ff08fe012475c80ef00a6023c0d68e41008a00e46fc811d02f23cbc01d8f310aa20264028813705aa0b6c79c8ef51e4a0cc4081871310de4c340ff81fd1e423cd47948573133d00ee021801180923ae401c8071002200ec0d691e480773cb468a80f5007237e401d805902f23cbc796805100f9004600880491d7201c427081810ddd0046798801101fa040c0798d148023012475c807100a200e46fc81791e5e016479689c710ea1f4cb068d15035a01e40088daf03be3a2c08f8f310132050c79b407980b201c479680491d7205e479780391bf2014403c8f3120923454377803b01fa05ca03cc05900923ae403881791e5e3cb423d80391bf2) (ReplayFast.packedGroup 6 0x1a8c07986e509261e443ae822108561e7c474889f1b0a4fec2be821284431e9c23541bf8f4e4da49c987910ea21e548578aa725f6515c0df846901d245b496e90410bbe0b0c2dd822086cb1e9c8ac40f38f4e1e443a885a10f4e1e5434f91391122124c079832b0f4e1e543c8875d0e9e1d449b490af0d320d9464b8cbd042617a42be954b19762c44653436586ca4fe49c58b9916222e3a1b2c8a5108e4d3c134909516dd03ce03a836526d217a43d387910eba1d4485a8bc526d6293c0e380f317d50d969b4835380ea2f4219ec5c11f810cd62e290211f810cae09d87a715510c763bb8436863701d4052430b8b9a084a0ddc07503750c263af92a726410c0e18185cd0b862bcc85f807e86071dec2e685c300fe574485f8f428503360414042fd94be088c57142cb80be22b2085c1d302150ae66fe81c6805300bc014912c84b348242d14073839e24dc14c86cb00e64484360420f9ade216c45f87a280c31dec85495af08021a6403041ff8d0a03d20f6c075083104863b291e0808b07fca0f403b8076000c0908ab7008a0a7410940458076000c0228abb0f4a04845258ab6808b00ec022807104c6000c0908ab70e6e46fc53c404580ea4ac4002403b80e200ec55d8711008a084c8a588dd10be1cdc53c874d2562098c01d8abb02422adc09b839f14aa2a82022c121156e1874022813f84c6291a022c62f00762aecb7d803c807700ec02290af152501161e1803b0f4e048455b8413213a2ad40228a790d9a083c1ba840f0425011601d909d156a0f04002838d02422adc66182130d924aea01dcaa1007610c403a80051212241409f8213270e011455a8cd50c1e23a4475949d2dc20602022caa100ea001401d8431027e084c9c38a79008a0d540908ab70fe240c49c4404582422adc3b58491008a1eec55a413f82422adc875869914f204f62069130807704f453c8075000a2a4c1cf877502422adc01e840104d2076c55a86230d2200ea09eca930e22048455b890b02d6299a092c61b03d9048603a800504b22a8409e81250d3218bc4848905007a10c41c6813f00061b7cad88c910d1e20e4474835d048a098c4208a792dae42543068047024104fe09f81250c5e01d4002803d04b22a8409e86990f4a1b3c15c86db0dd61ce455a82cb29a90ae6367876b071a20e4a45804504c623ac1aa8ad3109a2114181413f824a18bc03a8005007a0964550813d0d320ae4001813f215a2ad43a786eb2056332a15cc38d08621b7c648868f06de20e212cc13d024a1a649614125827a1a9c10982b905fa112484e8125146a2ad43da800308561d9c12c42fd8426184403a8005027a24244828aa105fa09ac133830900060484549840106161d9c8258ab48617299c09e8905121201d400282130c222a8417e826b04ce0c240018121152610043ba830b08560faa185c075000a084c550830900061b7c15c93cf06aa1042090c6df2b620e343b588e9108222c446590950d5611f409091da86130bf41318aa10572084c09e88c306f2240c54986db08621daca1b82eb28d90bf655082b900ea001409e82fd0006230c48191cd15250bf609e8aa100ea001436f88391526100448580368573084c03a8005027a29e413482b9154200e454988c300061b7c28342b980ea00141098269027a1e9c209909d156a0ae49aa800285733f5409ec13d00e10abe1318184827b299c15780032b0e1a9c55d82132296184433994030e6e23641318a790da60de409e8d430dd62ad2157cabb2296236446887c120461232152d2a108ad048e0f98122825b588c09642958d0e2ef213ec4b104f909ce9a6827284bf05f412f42918db20c6a146c62b0e1d09feba0872e8297052c577424f8ebe0efa125c2750c0106ee0528bf2801f1c04007411f813e18f207dd20d0df9026e3638a6481071b342a3407b8c461aca026d2ab1efd012e20a81ba807f1d942189520807b084c25b801280771ddc159848a8027084c12783a90daa09fc30f80130d2a561c56995990152434c01d831d0a9500ee1b986d506a64ad2009c2130486093c13f861b0daa35f400187b50e0a020c325811f00260b241638d3d1f4a3c4407d804b00f61f2c40b849b08ea11dc7d8898b1f6d004e109861b002600f416e803b1e221a84b668dd101364ecc0268780807b344c6a78d210d42012c40d8817093611d423b8d5913163572009c0fb00263d1477c804b00f61f2c40b849b08ea11dc7a7898b1ea1004e196803d1e2600fc009890e807b00f426686a0823f084c30d860d04960fe41ff82d905ba3df47828d2d00961c5c45f88c1118e22c446a88a110be452c5028c4319120c1c08f8abb0d56335c21a8433210a5cb2125c74f1ef20b0c152845f0856213c08fcc43023e0c1a041c61b049e1c143da8d7d050a18fc0418fcb05963e32041c7050f6a000c7e583f905a20aec146914b1fce359c7ac88d3007e243c19688410f92092c041428d98860d745c2427f84261b54a6b86490c861a2416782d3057a0b543da8705002234f47bc8fa5007e243c19680138f921f2c87d8817053e004c24d425d927e0ed409d929a849f5c5c57742438426208434a86990d12000c6078b091811084e109804f18e1084e638800300fe1da41098c810efe234481194a9265a56d47f542138452301c10990af187508a66388b2b0452))))) (q (q (q (ReplayFast.packedGroup 6 0x274430e8121106204fc18941df80b6002c04881df06e227420efc15100b502be02d81df03d212ec4e881510382256449c8091015d07a64ee824111a622c4934826c83bf077c4ee81e904db274417289388483452c02d41e99bfa253493441df9272016c0ef89d10382256419189cc83bf561c49c41d98126025c8d8405b80b6250c120893903b2249c0498097217e24f4027895124ea20d4463955683b3076402d894283b307a42ca82bf03be0e9c0ec8dc3125d077e15f81df205e293c12080910132025c4d882f304da0aa41ee85d9083a5ae42c88f6b067e1b9448c42bf83be293ca6985dd0a520bcc04882bf0eba1d9c48c833f84da26ec99142f380b6254215fc5dd29a6016c4a7852903be293c04c8097287210ac1ee826d81721b6452d95290972276454d41e9812202b20efc05b12a906be3dd891880b7016c04881af12e228c405d82be835f0c1402d83150a2a28c202dc24100b606bc03a833f05e6269c4c081df071a105c4888ff71411016e0d7833f05e6016c4b089a72096270c48c81e31455077e21889a6835f016c18a81df06020e7c3ba8091035e280c01881fa835f07a40d7925a83d306bc0ef8a2500b60c5404c809303d607a42008dc90d6e285ca6c41af867e09b420080950132024c7508dc9039606ba136c05b062a077c18080910d7a114ca9141df867e10041cf84270132024c04b8f611b6a3bf40ef8f67012e02647b080931b6a14e4136433f80b60c54048839a85e7016c18a851513990a9e049809714a649d44ee426d9d863d8a0daceb31d221944754419f8ca23662036c09101da0f0c04a80971fba3a544b3810502120f541e98cf480b70efc05d8a4f00da067cae7805a833f293c03683d1012a024c04b80d501d2072c6c982fb0a6a120452d833480b702ec1df8a4f00da0f4404a8093012e016c6c98d9f236a07a417d82f312ea0d1c6d080d3033e111c3cd8d96833f025404995231b2a520c0da948880b702ec049809700b610749ba8dbb260a0f7c0cf8da30bfe36e202dc517039e02ec1df8a4f00da26d41e8805b01ae03ac512804d064a4dd46838ec9068a0cd4b3a88c480b7073c05d83bf149e01b41e88091054e016ca068271122a0174029832524be22044ba811b20ea105c049906b0b761ed46e8405b8122073c1538a4f00da26341e885370aca355c570891f067e497c9ba916b00b6107c87f94830bb64e7ca9187730f0a1e1c383406d87a2024404c8093012e15246db89ed00da0bcc0e5841d13fe09b46e98de3207e1e6c6f043df8126025c2018db4877f02ec0e981e71c760824590439980ea25da120c241009628c2120c04b0732295c4aa83152dee26f43b5824119de2972120c1d3012a026404980970e221b7ca1c842b0176090421289751b410e6628a8954866f0bec366869d07c24484361415d873205720e0c07503820efc09b833683830efc18281c0878b12340e343bf877e1cdc8a588d911ba1f0442f807515ea2be43d1804f16010efe03a802d060a0c541cd87372aea50b421583bf08460e7c0a843bf860a1cdc0168315073655d4a16842b0ef6072c0a886cb0f32283c96787ab077328948eb439b8b2a2a540e98501174226ea1b9d7472072169a1b7c05d07710d9604f80a101ba037cb97433581760cd219fc1170db22a6219aca9928190cae8ab8326855300d44dd8f14846b02842324019ae2e00620dfc6e10aba06fa116cf6f1f22112c76842298a2e0c52110c5a900a63f120dfccf1033a38e2025c413009503ce4539393104d01de2e9872b0cd9012e3d387950d3e01d4110804b037e42bc0798ba527fa44e45d1404ba27206fc03b8005044203cc3d387950f221d743a986e5009625f403f822908561084236822d08d60bac19f96ff046a0d54076871b117e22f445890232aee1e745e681c70bce1c62114c0450d322f3a025c1bf00ee00143d3879505521a6411482210f4e06fc07986e50f221d743a8804b08561e7c474889f1329012e0258af6855308849fe80f280ef088489c807703120aa40b790af031217a419a42a981e61e9c3c8875300fe0114215898d084611ac887846c80ef44e40c481bf01e60cac3d393690f2a42bc34c8bcf042605bc03b422180ea0d9415481bf01e60cac9b490af175e00140b7822100ef131c2e480771cda50c47094365837e47a44fb8b00855306fc03a8bd4837f06fc1b24221a272000a0dfc7a70f2a1a7c11081bf01e61e9c3ca87910e9e1d449b486a30d324e4c1098c9b098e0aa48bc8bcb1fe632fc58885ea8553170464d4221892606fc19590af04423cf4448943316e508861c680f30c1e124c1958fcf076106fe079832b06ca124c11081bf05524fea0dfc221037e0d9438883a90f4e1e541b785e70d461a6411494a30f4e4da43ca86a327261e443a885dd0a6e16ec41685b9106d0dbe1b787a70f2a1a644c68b3686df03cca3388eb1142223411086e506ca1c443d387950f221d749b486a30d324e4c1148659098e0a5c66b87470b7e5a8c7d891fd1f5906fe0df822186ca124c07987a70f2a42bc35186990442133c1b6c5f90cd5088601e93fd182506fe3d387950f221d4435181bf05b611c483085a2837f1e9c3ca86990d460d941109369272603cc3728711037e0d542498711245a14fc38b88bf0b76227c9fd822884431e9c1b287950d32) (ReplayFast.packedGroup 6 0x187436490030c8600f46f682d5057a0682009c6c92e2e0f0c018848728fe120425a82d305aa135400940f98d4e098c00488eb07861d7c3bf88d310820ebc1c782f11056214c91d80f9282900261c388d500110006000975083b3000437a41d1800254ba0dcc001068105fe000817e836b000411b40678002019a0d7c0012811069e000910a833f000499b419180021ec2067c001019d063e0009126830300043f3415b8002238a0a9c5772481053625c893e827f1c141d1856b0a6e3a2208cd12d205e0bdc13a829281df5b9c18340c3ab822dda060c76d050d02f6134935129c502be5ee8b930e6e32aa04cc77f11a621041fb83b4812f3ddc6588fbc812b0d6424a8a468127044c4c9407d80ea021202dc349013e267c864405580aa2ab4a958a7500fa2b5c02d8add15b6024607e831480fb016c1728a7480b7016c53a406f8d9601ba02dc6cb00b62b3c037c52d217e07442ca82ef11ae2cea036c0010301016e02a96a9155901565678a75128e2b5c0278add158a1da402a851515b5015608c88a311da56c495c8c7b153d003626284c900fd000602d800111a6452a004d385075d0006120807500120004417807d0126025c4ab9275132e255c02d81c11256561c4c24009800202bc03e844900ea24ac1918980800303041d480af0126025c3658001001212e425b865b0a3a14f46de82d31b690026420800104c635541da40078d96149c12986be800302bc06080010972070c004852d105e024c04b8006801312e4057882f0126025c3e18055254a001e50e91e712c100064d880911082031406088d9112603bc0008091015e001c1808fc48003024405780c5000e0c0401a893f071a00240618095013204ec0a68129024e0ed4948806d220a0d0c05e88190f7e435406c80011d0e0a8c67c8e9d032201ba000c127025202bc0068001012a1aec35e853d148e55ec0a987770bea5a2c48c818f036a056c09f8eaf1c5a3aac67d85b50dc5056e3a2874902b6195a0c7c07d012a0f6c1f18e831d3e112c74c415b801202540da8e211d1a33cc7478e7f0322063a09fc65119ee3a1471388b91d3501b604880af060200d40948dd700fa112402d877b012a024c4f68d950d761af40f68da122ee55ec48c83db2d16067c6c84007871a1d240578091000e056c0368fdd02520a6401a8a47027e054a0adc0af0122025404c80971d2e486c094829880db02bc04885270a7a070c0a9813f006a053409480bd21aa10a406b806c82a7056c02d4007871a1d2402d809127e2001c0a9853d0b4a04fc0adc1511355054e04c80971df60eac6ff40078126025c6d483ab000d04fe02d80af012200bc313862b0df62b7c14b89190db60142077c8d1204621040578091076204ec9f887bd0eaa166449f8adf0db60a3403e805b02a2522c4d540c58eb20e2c1d8813b2bea202c4dd40c180fa237442f8841015e024417d8937161e02bc03e805b05f61b3413183b5075e04ec1c5928f24da5d34215844f089a08641aa92cd22d648242d3853d0ef21b0a057c0af00b603140609268818b03bc0628a5281df1c4402d807d08921dec04980972296234c4179275151a25aa057c05b00fa11240058091015e28e48a588d3105e21041cf80ef14a60a9c4b58075038e5c5450a8bff04fa4b9c1d689fd13b62462077c0af018b013c51340af80b602bc060d42b116502be0ec805b00fa112400580af12321ddc0608a410c360e7c8be8a2a818302bc48c8d7f009e2872057c099012e185c358407d80b601f43bf875f00b501f605788d3116201f4060952b00b6290409b9324818301d446988b1108220bc0609285132e0f344dc40c182fa464452980c112da03bc51540c18132024c04b86b10626185c1318ddd123101f605780c111a603140a9805b06d601f451c8091015a287203ec0c511a6054c388809100ea01f415a81c680fb01f406288d302a6234c420815b027e26ca0adc71101220ad209fc13f29c501f6062807511a2408c3ab861b1232507c215842328020a140d3807d27e1054e4588099012e1aba062c8d31162026404b86af00b60dac4698841105e024c04b80c5136628e44b58075038e42542978312818b016c1b5815312ca2584468902300b620cc36d80c52b420fba0a9c15300ea056a0a9c05b06d6234c4178093012e0c4c13181af11a620bc04b80930626098c02d836b108202440a989ab212a04ec47f41af82a628720adc05b06d6234c4178093012e26140ad81528183016c46988b1015e06bc93481b90e6e01d406041b9815e234c44f81af116249a40dc81df00b605f40e382af2561077e04880950132024c40383f3072e3874721827b04c64b2c31a89190c1a1ddc3ad81df1d4237240f0892283bf1ddcabd919d006906e602d813712d506be46981af03be06bc0be81b912d605f40778a26830b0a140c241b991a605f4968882f00b61dec0498097060a3764188831306aa098c1fc8953095a0b840dc825e83bf22c402d8097230e49ec57f8918835f05f40ec8a38815f0e6405789e3035e256402d8093012e1cdc4e881df11a620bc18982631bba24648c3815313b9076602d8099012e4f748a541af83b202bc4f1805b0132025c0ef88d311a222c481186af13ba2d94215884f283e06ba0efc05b0efe1d8c4e441d98732267402d800b0126025c0ef895903b2)) (q (ReplayFast.packedGroup 6 0x12c00a807f181230f437888f110be015c596843100da428c6b6803a80db005403f85e900ae30243d38c3d08621bc447488eb11e22104426885f00ea2f1484a929721464f3409d8167007600f610c89a8802b00f400a816300ae01d45d18775118607a4200800304264aec5d881db085646bc14b81d4807b00540b18057078601d495d827d28c22ec40ed8002802b00f405e816300ae01b495d827d16ea000c21886e5226e20e410c8263002a2b949e58b7a80db00f405e827d019e000c0b1805725760e341e189b504263d2c07e826300da1edc4fc40cf82c6015c00192bb268e2c5c2188491226e0d5486d8119007501b61c68f4b00da098c24983bb066900f605e816300ae4aec13e8003007a2dd458b83bf187100f6372803d03aa01a40ed8435086605847a592cb071e227444f829f204622fc87194670e2a033c38b416182c210cc21a80690c1e1b943b3826b04ce38f440d8823103a21d40c783610e2e22fc46088bd113e228481193fb19ae519c23a9201032216c41c8880082c3183c372876704822794329855502c109062a9855f27d5076e89b86071b09075630786e50ece195444988a111da2304b4a9466817b02f413e80030dca0754120816300ae4aec0ea827d000602f45fa839f00ae1dd401e840104d2076a120c507007907560b18057257601d45d88767017a09f400186e506ba4f3c2158ba3073e090402b877500061b943b392d9080223040ea83e884fb058c51b8056817b02f40a5821300ea058c02b874325762ec205ec07500ae052c10981e300061e9430780bd04fa1bac52581c684fb015c0f18003110600ec11183b284871d3c868416380ea058c3cb898d15ed058e12186d902c609f45ba82690d961b4461f80030dbe4d9c6fe838b0e8a22640f6427d80ae09f4527800284fb1b6413e83d115c909f628386d90dbe1b2c18a8b2e84f71b9428342438daa084a0b1c04b00af058c02b83c3007a01d40b18241842607a625b8d9d1781015e1208163042607a400583c104861d943bf88d311b2234442087c12046015cac3800308f20f1202bcaf71606015a0b1c1e90482452c46e885f11b21f044698841113e01d413d800304fa1b6418181630cea071c1318b2f0176060ca258c3e84fb452c468902311b21f040e0848d170109ee0f481c1048209ec18a8ae484f707a4120914b11a601d403f83030ec619d4131827b26122cba13dc8b1113e09940278b2884db1b7c0f6424183d2052c1208987026e084a03ed72300f9094e2ca88ff1b020dbc0a142418296084c0f48151029607a4120825303d201d41098af72562098c8df8ae484a707a40a5824103d2084c3638137073e1454016824f088a110c8eb897f29b2047ca878b7a849f108c2108a0f03960ee2120c1c1042508f666a8132846f291c25b828b04f231d48fc41ed916623ac8a441e9966607a400181ed042608dc0488c8883db07b464482378a2a31e20f6c6a705c907a60278c7883c30b3c1db41df85160cea04fc09f0142486a04ec3a5244101ce04e81cf05321b243248073094e0c0420e8a18818f0e7c063873c836b1b5452381a527e212dc14041af809e3bf401341a19e02472c718823d01ca1114211412382461a6464b40398246325c0d080388247048c183914b11a6227c01c81af06f22ce492f80bb04c637f48b58c9e835f328403a8bd1033e312409183072562098c01c846706aa497c59c4123967206bc091901f0f4a3284854807f0afa00e4509816b28e2241c64f41af824601d43178a130303100485480368267522c977856308620e3442f88470f8a113422794e320f203fc0fa81ae824730540a88307033e312403a8bd1007204cc0918c9f2b625cac6504133833e312401c88e911e2210442f8edd1671048e0cf8c490cca323a01cc353033e312401c8ca11716048c1078c968073048c64b813300ea2f445c58269118630540cf8039189104ce0918c9717160c1c03a873717a1048e5c58123036a2b045c581df033e312403a8bd1030204cc60a41df80ea2f440cf8c491186060460a4123860e048c1a941b590f22ce20cfc04b060e067c64b81b5182a093c1a99135079906d60cf8c97060e06845c5812317a23f4c59c41a1936a2ce20cfc30703822e2c0a883f906ea05f48c8843d193e328438f814683030e340c083af07625394131813b27e2325a0c0c2231082216c9b94133967226c41828a1316d200744c68797062a047c099862b0195048e1828a13167211e460a835b062a004cac38ca081f3100c69140cf820615540c040518dca183c1e1914b00a251f46ba9501109e236435088930f82207466b95330aa6040c0cf40a783e60cbc0918815019d010615994eb1b0d004e131800910622304070801305d60c3c189835706be03e4131800911d61d7c3bf88d310820ebc1da8749071e010405340f982fa0a2c13c82630012230438a86db2a8a4a3411a80a3001223043af877f11a621041da813b2a6652bc58f40a782fa1d7c3bf88d91126028c36483c30af21c4c05387d90faa207414f86552e8a55144e9923b036a5052009c263001220c44608737078625cc8fd86db0e2e1c541ab835f0af2004c3af877f11a621041d783b5071e03e41898041014e1f6440e829f034219047b482bb1e4503e613180091062230407089730db61c5c1ab80f88343) (q (ReplayFast.packedGroup 6 0x561c5ee800f1cf60172041c00700920174364861d03be5c5c8a588d310820254031c26304f2097202ec049045e0c52018c2630129003e00180750c7215f4ad396dd17b1001e024800719721b44a958a332b0e32b4018919b172a01d45ef8269001e0e7c12784450886475c4bf94d91406047c31596350d8209fc18386db192a02c406082b10005003e5ef800f18ad00c602480071972058c5198315006243fc026805f00ba018a026c0bb0da226ec50180e3035e16241954031862a00cc018801f04e21cd49ba80d32bd1003e611953b071a57bc2fd8842800f003c656800705ca0122011c39f22ca108421182ff039603b2003c049001e32b4011861d000e28cc10f861d0daa1c444af852b046d008e00784b71959003e007889f0122013424986330c761834131802301062e52026c04d0122058c3cb80490e22028c5ca80bb281a45ac08b8a98814703bc007404d8122058c3cb8049001e21044178711146612ac17c8171025a03245ca8167014602dc3d58a330092282c473804d126e20245ef4167809228cc0b180c9172a1e5c0b882f90a961eac11886bb1416308c96494e517bd032605d940d22d603243d581cb123504b602481630f2e0244255817105f21c445198167172a04b4b3a4167812201240b18797095605c417c800f10821c4418281670f5608c40268c2317be05e4a7141718b025c2a0b3c1630f2e012425582f90e2228cc096ca0b0f5502460248091196d03be03a8d6f17bd008e13480ee801f22fc3888a330092058c3cb8167001e008c05180b7017614f45ca8315025a24dc90d89bb0ae201ea096c49305d6576c077c07517bd008e007802302c61e5c024871114664de42a48cb7036a4dec07782ff01da076c3d540ef82c61e5c024800f00464de465b937b0a9206d44408b950a5618bc3888a3301de4b6438b8c5706aa076c09689bf02e203b43ab84af0d4a1c0c36041b582c61e5c388804901ae06d415b862b074a530406541b58f56421c11981cf273a07aa011c4930af214dcacd87150cd632dc36d880f060d003e0b18797009228cc0e68b95062a06d415b82ff03aa1b6c3728d8f060e003c40780230af214e480a8c5703b6355cac09087039e0ff401a41db8456521a011c1630f2e28cc024911b219a008c8b2842b1416308c03a8c57270e2f7a0eac1630f2e28cc024871525b215e462b911b219a151405b852b0a4e282c47341b582c61e5c5198049126e03bc38a92d90af2315c88d90cd0a8a02dc29389be81df1b6c37280ee82cf058c3cb8049117e059c00e801b003e245491280b71592017c2bc83d9039652b42a587151aae1b6c3728a2501dd059e0b18797009223a445f862f1466059c5ca83150a3a24dc47389bb0856109ca0f81cf060e1bb436d879f25b21dac62b89531845059e0b187971466012405d80fd196e0bec8b5893706aa26ec38b928f0db6118a0b1c98d009105862c7849321cd00f60b3803c827b44b4017801d13620e5417b82a92e9a096209cc14b183502669c482fb0f6e532c79d404980ea2be40678049118604e404c8b0b14d60e342188ff7166904e606788830091026604c8b1a819f026458d8b49019e04e40b1914b11a2408c5a081c115d22d945118b348273012414e80cf8132002c8a588d12046234c458839f0bee2d1421591ff02724ee2024c0cf01322c6c5858b4700922d24005806d0eca478442e82ed1fb22ba2024c0cf161601d457c809916362d1c4a28049168a10c464895b10dbe0d541ae88f110722ba442f82630db2428c1908a6b05ee44b2024c0cf168e01d457c8b0b071a026458d8945086204f45a0938715d21c9c3db8049168504f604c8b1b00ea2be48758699027a2ba2067c39f019e2d243ba81b502c2391a0dac0cf168e10ac0da8b4501322c6c2f58b3514da4cb4478885f089e05843028fc0836b10ac04c8b1b168e06d4574835d089a21648119147166906d622284430856026458d8945073e4a3c39f901d003600c451781db168505862008b48827301045a140cf81321dec3d580cf00ea2be45a08737205e2ba2067c0990ef61eac9f38ae92296237442f88d90f82026409c8b1a8133012c5a4914b11b6225c04c81610d4e0c0c536942d282a10ac36d8f03019d05860ea81612bee5aa48bd4161813205840258b492296236c44b942d282a10ac36d81b50ce211bc6f983fb043215e4af8860a836b07545a3409983d201d40da809915f106d60258b4900ea07fc574804b036a2d220ffcb6103822f5a0f4c17d02c106d639b8b408133012c5a4875f00ea026413181b483ab05840be804b1692452c4689023166a4cb45a2416182c2058c03a8b0b08f22be20b1c37d168105860258b488233052c64640cf968a1b7c5a3407f8c5600bc18083a5013a11cca64406d80da0f0c1be8b1c80db0f0c1be876500161dfc46890230cca2d0202bcbfb00162db41ae875f135a548498c842b0af2283a00ac4ef0007000c00a8057073e31cc59685950a01015e001899100ad00ee2008fc88007015c036909d00762c5c0368057000607fc109400380762fd43b5816300ae28dc00180cf187e184436f807f0bd24e0428d923f1871033e01d89c5073630e201dc119019e00ec11183892799046608c8b07077e301208cc9a1160e0c541cd8c04819f01b48358056817b088c9e6406d80ae) (ReplayFast.packedGroup 6 0x1a442008013000615f404b8fca802742a40034005800a012418a8075001e004c5ee800516c20d743b581f7001e004c5ee8007000a2d840f18bd908921b2c0248d8f2dce047c05b928102be04d41fe4005801e01d40028041074a0e9c024800f002601d45ee84310ed60f0c224803d01fa071c11a83368083012405d800f002601d45ee83c3089203f40e389cb06d245aa01ec075050602043b887b709262e240e340318dbe071a009c013031200c2009c00f002601c2018c00f00ea001600295750179004e4418006801f001c009800f1ada0122009c013007a1dac1c6800f009200c402080628063001c3d2804d002600f4218838d001e01249e895ef07920d541318269052e105c5c982e100621a445c7404d807a003c024804d02aa018ca4793cc80c7001c83587d0809b004c01e876b071a003c02480418c1e426c0b09470807b001c01e88c3000e00f48548007001e00f40208403000617ac64995f706790106007803d0026001c201804928e209bc2f58493215241ac001804106da00c2020c00702461f4419e403d8026003c003803d1106308201ec007007a41ac60e403d809200c42f48c10806357b426740138092003ca388013096e0132009c431071a01240078155000e004c64694a3049a00f49e64013809221e4007c0630062003c0098223000e0e343b58431008235dc7fb8263052e323434b812480c700c40078007294a0132018c013044600c4134804100b2018c1078c2080c718bc1d48049000e112402ec4012152558c01b400f80620ea4009800f044609a403180410c5e001c02c805d145a0602031c031041e003e009800f071a10c47fb8118801f003c09c405d8062308413d8c1c80b3001c02c8048809b003c60d4041871a10c442140318bd6112402480312ac6004c1118041009a30441c684310796210c09d82630176046c92f404d8092088c22485c50bd23bbcb1f8b69074a0bdc0ab404188920ea4024956300c2001a018c3a90892001c4b180c323464f340308b6a8027004c02480310d4e0c52018cacb000e00c40fc8ac68063004c53d8007149e083c56640139226001c02480bb2e56004c565916b11020d54131951502d62a5a009c00700925cac56689b501fa2b1a007c007001e052c4618caa801f0024003800f2152329c64693fd0005003e4c880068013002407a804880131a64003c0490012001c00780132b0e247400381510027004c01886a7010500c600980410106001c00480490382003c5bb839f241a00c42fb404180920024906839f2b0e32a402480092b0e001c646902d006310ac12740138092004c0188008807f0e845b4403180ea12f4369919b073e06bcb3982ef094a0132009c9b5009100260248031136a00fc01880070012452c46988b1113e012403a81c7002607245eb403f809200c400380092296234c458889f0ebe00fc65a8265195500fe003875f001e012401880090016452c46e885f11b21f044698841113e235401f804119524ac413181828083001c8a5804900621d7c468902311b21f04add959b25720d542bc842b02d900fe6278c530dbe0e7c0f640318012020a009c2b917ad00260038075002600240578009145a01240b58009002632ac0a880068013001c01881510092003c0038031007e1cdc0048b77139e05aa004c007006200fc39b914b11a2408c46e823d00122dac0288b8f073e0174427842b008101766d6842b00ba50b2020c041084501763cd85f6801300c4003803f2296237442f88d90f82234c420889f0012060c024403f800e452c468902300ea003c5da803f00ba2e9ca8b8cd50db6024202ec03f00ea260c0b58048807f003c03a8bb5000e452c46e885f11b21f043af8b6106ba197caca90f317b210ac6d68ba68063004c50f80070092452c46888dd204600c40b5805c8063001c8a588dd10be23643e0800f189e2e341ae954f1c1e56a432f901521e610ac21984350f361b6c3738ca70202306ca6d91ed0c46056c3bb82b3073e0b6479386811b86409a004c263000e004c007803100124ac46274009800e004c02496fb2562287c60d914b0012234c418885d10820ebc1c5816b171a403496b954e8063098c003801300ea003c5eb8bb5130654045ec86230d9600c48a588d9007e09d4141829122ed00fe3e08bd706ee2d82018c00702a2306cb7d8bd6802701d40078007009226d40188c55176a2ddc039826300265bec5fc40318092025400380312296234c420807517ba1b2430e81df2e2e018a018c07304c6001c01f80310ebe077400386c90c3a077cb8b8049136a2dac8a588d310820ebc3a48295170e2e3c6e289db0856000c47384a3200501ce04a8048806301244da807516c2452c46988d9105e1f0401880e0807f0f0c00386c90c3a077c0248075001e10c401f8bdd02422174475844f29164bbc10c86db251a028c13181c300e614f40f340a38bfe530a01fc007007e001c2188dc5009226d403a835d16c22e3c33c8ddc81231fc45ec405d8092306c0078c4f02ba33540998bd6801f003c003805d143e48340a8405d80ba2da4024405d801e01d4003805d0496254c156836b18362f5c04186790c4d0176007800700ba020c17b802525a210ac1b587e9109d020e18a804880bb00cc00e8007009204dc4738ca708563714a958caa801f001c02480750106)))) (q (q (ReplayFast.packedGroup 6 0x1692020c20b006100fe26d90531fc100ee36c961707ba1494098401b800a01d48a588d3113e006c03781c680370544018920d015a054400d803106f200ec01f920d0db20beca9894cb22d653340598a3f0df2146200dc03f00ea24b401d803f02a2452c469889f00620bec1cf95312996109c0568393126e1cfc80e801b145e23f430694c50c6500fe0a88031241a00fa01dc15100621b6431783750b0601f403a80312a56029436c803b028e071a01dc15100ea54ac05283f900a200ec2158afd0566188caeb8ad9000900ee8a588d12046213c86386db007500c6036836b232201b41b5895300da0dac8a588d3008200c445895df00f25792020c03100da010409b8b9c808300c4036836b0c5e01cc022895300810116036803106d6452c46c87c100e6011402b871512a61ee2022c06d00620dac8a588d3113e1124317864d2596011402040838bba0012039c13700d901c685b800480af15f402b403180da0dac8a588d31ade01c4039807502fa00c2039d14b11a635bc18d4071a296234c6b7877b037601b403a836b229623643e087170e2a040c4698d6f1162227c224817d038e5b4415c406d80da01c4002934d07364d3403a825280e30c540e08aed062a07041848ae880df4a9c9c5406d80da01bc0e08ae880df0134036837d0c5e1dec9a6804f14860ffc181916080db05547068151062a0a941cf85eb042e02fc36395f5049e110c8eb94d91406047c017862b1ad6026c29380b111bd019e0268008800f0134003403b8e96001200fccad16a232740338c5f00ea2f9c01d801f228e17a461588e9279a210410c909502764f2a033c4570db202ec669406396d20bdc13a8324803f32b400f844503a62c8201dc42b086230ac00fd3e31959004e03180130db21e643d5843d069a0012009c01f007642bc03a8013168100ee00f90af0eea48342ca82730cc628a411d80670dbe00ea033c59525ca031c0a9838522c900ee2008eda803f1dd4906839f0dbe1c1401d859522fa0e0c00f806724fa123c9cf852504aa0f744ec916480cf1dd42ca839f22fa1b64382804d17ee01d4001920d1b8658c43ff958d090a18b412d8401006e0fb416081a90b4500eea5185eb0075018e03180050b2a198c5a74063a41a0d3c17b964e80bb19b4288800280b707bc0e8405983e207bc66e400f800a003c0278c4c801f01640078b1880b3052c62387111632001407e806f1895015e001804da17e001201ecb4f13de2d32011c4ab009a598c01180570606016404683ff28e2367495781490dfe16844d8803d225a52b434987510eaa1d641558677029e46046f8858100b6098202cc0570a1612ac026966300b242a4289405780ae12aca38806280af12ac03a81430009008e02b84ab00ba0134b31817105f2008a02ec05700ea12ac031814300b9018e255804d2cc602341ff92af1c2a056489685a1136200f415583a12bae2f6c33b83670e12149c8dd805b0d8101768548b4880b301d4199405789560134b3190a900ea0e7c02c879900ba0ccc02b80bb05621eaa02bc07509560134b31839f00b2017419990a90f32360402b87aa80bb12aca388d9d0279016685490bf062a2d2202bc0a92341013685f804d21521e5c4c68b48809b1e5c02681c10daa42fc4c68b40809b1b643cb90bf131a2ba2024c19f265a32f2022d14b11b21f048c386670afe091c9d7404197322e740288b96807b12ac045858709f2137a00fc01d003e18b2005cb5f0ace5542004c14b000f0544003800300ea00245fd8bb700da1d941c685cd218a04ec15280048013002c03a8431007a0e3402094ab21564c5c9eb934911a223740c58008808301d4005803d03120c2c85588d111ba00268118849001100f6218902d179d002e0038075007a000c5d48c130b8e23ec468902311a621044d6800b228e10ac5868057018a093c614403d800e00f40368b0c807b001c0058323000900269eb94c3008e0e343b295e310be4c5c812843111ca4d2409990f320f2158c19881f50c9e0a6c07f818f00ce37d2003c303007a165400480070b7a0dac586403d86d62d04004c009001f115c0024009800a1b641ba858300120dac67780030b9a2d3c2be8089015a2d32004c6d90176334c002400786d60f045d487650006001c5f280090efa23643e0857d0112569c38a81c717c21b6c87b8bd68013171c5e7400787820dac67796a9062a2bea002c009000e00f4002800f000601642be8c54800f00f4002800700b23152003c007007a0014627800f000601046288c45008a2a8c2e486910bd6550c8034045807a0014627804118a241ac0034041807a003c001800502e6311201ec04b000d004e835805c801f001c89c80130bd600140248c4517f217a40078aa30b8a05bc07b8e76801f001c02486a3044d001603a800f000a052c5eb400580ea00140078ba7000e230c5ee803d0db61b9436f8bd9040a071a01ec00f000a2e9c003803d13222f6201ec00f000a2e9c00388c317ba00f41ae8b6106aa01240208297101a23ca020c00f000a2e9c00388c317ba00f41aa840100820114534800304c64442020c0070eea010201ec00f000a2e9c00388c317ba10043ba803d17b21d9c3728717118222f4450902303464ccc14b8041885646ba01ec00711862f741598691007a1b6c36f91e3038d00f600388c317ba) (q (ReplayFast.packedGroup 6 0x79c0f28b9b143226ec01a842700e601140938145032e08540338021020a1af4abd83d70cd10146009831500c608ac22c4049809201440334063ac8a013c0328067013a2e840288a028027004c0314005809e0012009d02f0f4a004a031c04d0db24d1c031409999ca396c0428e56812f3bb477380891a1102566e58f71061a3c22048d44d14fa1632046c0650105009e02d80268007138c001408b89d2000a044c4eb00050216276800280ff13c4001407d89e6000a03cc4e5000501de27a800280df131c001406d8b82000a002c5e10009019e2f1800480b714b400240598a62001202ac1d7000901462998004809f074c00240498b360012022c59d000900fe22d930680371dd407c4009913209b2003c007128e033a003c04d0006033c003804f003601d401f8009254e15f44c7403f8b2a4d3428f929111fe1c742698252807b143c5378002807703cc0014013807601d4009403b809e466c0674031874e15c2009c013009e033a009c14b0da612f405d804f0bd6009cb39858906561342004c03100262a34004401fa3a20012003c007003d008600380548037001c5ae4013800e32dc0038b5b0012004c05a815f253d004e003800914b2004c085945105ee385a009c00903a603c405592310fbe46d2004c007062a2d6a003c00700262b5400d80090076001a009c01b0296098c004914b11a608e4420801b001201d41da8afa800f052c033914b11b21f0402680070036004c0048b1d15d62d3c1ae92d90ebe197c01e86db00da2d2a009c04d00260a14010800300360ef40048007145208ec76a82d31de10086033801304ea48348964013a05e019c01082b32e6a004c25c84a513f600241dd83cf009a000c36c800700ea006c01f8045077a0124028859f02ca487409496eb085648dc02d83270a82016202dc00700360d5416c8733037e2a9202cc2b32dd61934171865d22ca08fc16688550702153c02c81d080a3019cb9a801309720084159810f0b45012625086290b45011601f806700420accb9a8013097212944fd8009060a06241ff912d0c4a0b7cb4983032bb100fe033802105661ddc3269735002612e425289fb00120eec026808f03620ffc312837f29ea0044521965328ee487c0d6830305b63a942a78ed51e16016c7b94021802612e41dd9735079e019c02686d90ef62fdc010808f07fe44b415583030dfe458439587210439008602686d900ce2fdc00183050ef600841ff803f00de16ea010c04d0db200245fb84b900060c14003801b0ef60ef401086a50e5628a411d83808043000c004800700ea03cc7e18d650a8208ec6f48dc1004248740df403f80ce0134001818907fe162c2a0841a80270eecb9a83cf00ce004c1d0803f009a000c3bd85a10b5244b43a88759127e59c40a084050d4900fe033801307425cd402686d90566188c4d885a1225a594c8bb84a101720b64193401380265cd436c85a11b3a16a41a38e6480271b643bd83cf009a00240338bf700261a94181800300ea36742d4805100ed004e0048067009a0c0c00180751b3a174c37f8044801300fc18a8049007e052c0268009003600c400940498296006c01f8049094a12e451d8079172e280c13a825680f300fc182831480e755b4002403f809212940a5804d0012006c01f87510e9e3aec18580731676027c388909b0036052ca5185eb009a0c2c0048075006e401c163807c80e71d3c02680090eee1d443bd814b013e129425c91611baa239a01fc04d001201cc3ac804909721d5404f859903f60aac2ca84a500f21c4401f807d809a052c00d830b000617aca5190071f823fcc7aa82d305b20b7478e8f871ac60cb47da84eb1bce15047ff407980e601340a5801b061600243ac804909721d5404f859903f60aac25285950d9601e418e94a32a3a233a03cc073009a052c00d830b0b2a1dec35285eb2946401a039c04d0012001c5cf964516d101b615986cb063901962ca8004809336740024007800e01244da8231001239ec18a4049800e01d40268009241a0fe40c2817d087a4b44a6e825f1bb206941f38279062e05eca3b8a4912d24a92003d52b00ea01241ba800700ce483421e8ebf0109001e0038049003605f40098b4c8093006c0328067229605f44a9839f11a623444589023169a551c02440658462019a02bc0ff014d01062a180028077013c5a04031809e001200dc15100624834020801b2296234c44f86d92562098c02b803b064e46ac05c82f7127e168436c8327017246ac92f8493094a18cc9fd860d00d900ee02b801b02a24ac41318031241a01048a588dd10be234c44f835504ae00ec24984a5097218cc9fd860d00ca01b607d8b5280cb0e7c90692d1084e1084ba6842b2412113468f8c6080771b643cc839f241a1dec03280b901660c64213974d00da48242a285a700760e4a032c54b2972153202bc1512296234c45886110062006c9588263113e4e2c249842d0db21e641cf920d00821dec02b80650a9602e403682f7148901be39586a480db0e7c96895312e9a475c3d540658db2146c29c950d24c1015e01886d90a8a153428d80b90166498401d82eb0726109cba6806480a340cc02283ff0dfe16841648bda808b360436c93b32959010600d821b02a2452c469889f006204dc020920d073e02b403f888101320e7405c918304ee) (ReplayFast.packedGroup 6 0x6006802b0142008401f8037036600043cb940b0129000601580a10116008401f82c9002200dc0d981ad031203b400091c912b600c40128f5f1cae48bc7034001805602840458021007e0b2400882d505b600dc0d981ad010204340c48007014a009419c8000806302840534001804a395c7d88e071ede0f1c0fe85570001001e4cf800700620c843768314807f00fc69b807f01123e7c8e78faa807f005403b808b1a62473c6994037805602840138075015a00b401b803f008f0324023403f805a00ce00e8b68805f45b4b18858d0aca020a015c0db01821e5c0548753005600bc3a8802108461084101901328ca495c068402f819203c44cf803f01ca2ecc07e402b81521d3c060879701b600bc01580c901e2267c4e08006805700ac054875301b6009c01080ed0842108c80992dd040600cc1708079012500ce3fc851c805f00ac054874f0ea203043cb80db004203b407981ab24ae0b9a015c0c7004203e406d80ed01c202a43a98707021a011c71884228003040c0004027813e03043cb8243015100967c8808b1f29007e76a808b1da10076019802b003a015a002c00500ea01c401280d901aa17cc00f4025810e0632002c0050d9601440028301003a00ac0178299004a035c06540058092007403a800501aa00bc013804b0452059403840498192009e01380b501460aac02482de80a3014405b402781b2042405b807501aa035c01580ef0e5a17cc0138bd281df045c06c8033004a136405b80d500560b6479d800d01e6078403b808b1a6502de01280330082036406a803b0a6e17cc046404b80e6515a012c0d90066135c0254005822a043401980d909ae0174025803b00a2044c08380ef017a02dc01282ab05d2001416f4025821a044c064802520260bd2077c03301b2135c06180ff131a030c06b80ad00e602543a980ee81ff012c08681132026094416f8073131a02b2025c0b300b2432a003c04b2331001600380048123012c04840fd8096068207dc04b2d4103e6025963e81ef012c3a0406180c2001207ac04b05f9039602580e481e7012c53840f1809629f2077c04b02ad03b64e1800481d7012c5dd40e7809628a2071c04b23950386025904281bb012c14740dbab5e0012069c04b1d590346025968e819f012cb00402d809600b2064c04b2899031e0259488818b012c6d240c3a71a0012060c795000902fe3c68004817b1e2c00240bb8f12001205cc787000902de3c28004816b1dd400240b38ee60012058c7a50009003e025800e815b012c11d40ab8096318a054c793000902563c8800480f3012c4ef4073882e001202bc8e70451011e0259242801b0014055800c802f1e5c5af400d800a412c0528fb901523ea404280791a6a3ef47ce82db1ee2003416482d50a7a00447848fb3002e011c35080951f260d441a48fbf1ec6172c32888aa808f3ea47dc80851a6a02a47de82c905aa3c2403c8f9d0a7a3ecc00b80e708f60044122802905b63dc41e180471da6061c07f80111cb223340f8835103b23efa023c011048a01ac0d681b31cb22334704811d06a2011c0c88fbf103613da00bc04b1f72021469a80a9015a0f0c00b81ad00e6233200bc04b015a0f0c2ac8fb91f7a021469a82db1ee2004419680171da603fc02b8e59119a16bc1bd8447041a3a8a02bc04b0ab201ac00b8ceb00ae3e4a056cfb91f7a021469a82db1ee2004405486a1103e41740568ed302ee3964057c1a900e102b600b81ad0366396470485af02e9025623d832d012a03fc76981ad036639640bf8e08812b438c40e85590d7206e40f98e59035a3b4a006c0051f723ef40428d350d3e3ef416d8dbf1b963dc403580a905aa3c2404a82c900220cb412285b72d9a336427b800d1f7e1c1435380ad06960d447b18f93049210bc41240ad80960f0c008832d0e1a284453e8fbb1f26233410081ad0fca112c76940a9800a3ee401080a71f52021403c8d351f7a3e749d98ae705b6372c4e182c905aa25247b880111e1214ec7df40a7814a00868258004802f005c05480a700421ca2053c0a71da6005c69a92f71c12066c7dc40a7802e029c69a40a98156001200bc00500ea02a476981891f72064c0cc8e591c12005ca1880db00c102ae3518fbc8153012c00281892d1e081c1048fbb1386412c0e295fa814f06747dc409b81d2036407585690135013e922804e814b4e4c56140a388020012050c6a30009027e34c8004813b40e40888a988097012c002409b9aae023203ed6710b4d01ee7c4800480e7081c22340639a5e3e54042807d1f224e4c7c7405f845a01e4ad240598d220012028c69f0009013e829808c8093019482a404581ce427a00dc04900ce011401a4019a0a6002c2a24007ab5e0064348800680331e5c80f4007ab5e190415e801b00be1dd400387550eae01ec2054007880656bc32082bd0036001c00c805f00ea1dd428e82cb0cb61bb4b8395d68033001c03a80192b5e0af400d82751be2341c6c7813f0a91001e02f8007094a4d1c4fd4007ab5e0af400d84030eea1d6c242918107da588c1088df111dd00160028006804339647dc8195032634d48308ed2802701dc699400587a2013c00980a101a2036c06e80df0be20012009c79900260c54028802100b20014033857707e901465128427084a1d5cb84402180260c54024809d00a2))) (q (ReplayFast.packedGroup 5 0xca007c073000100360518000800f1e5c03d4001809a000407680c3000e00343cb934700ea0184896800501361632000c001000e0034076800f22da58c40368614800303b4000800701220032000c007001a000408880ed00621632000c007001a0004076801122da012a008c01100264c7c00095a5000e003401096bf045a021402f80270cd200542d78e4d19bd005601c866b157d0046003800d022e004416d80ed000e00540064011800e003408b80ed002200560548751005d00461aa8007001a03b416191450a9e0004003800d01da45b47bd866900425afc1b1801300c6026400881fd10760ce40c782252309004e003800d01da02440098021014a0054617801d18310056003800d01da45b4b18843100290076036806f1f5500560008f951d9e17fc7cb401381da00840558007001a45b4052800f2c6201bc2734007800e02847e18007014200043048ed8800f000401080132726007c30480010042004c9c9801f0202001c2bc80ed1f5601ac2a980371f860b6c02982d505923dcc785821d002209144a4808f031200a400a91c912b63e54ad28f6503e6436200ac0e90aee03c40c38fc11f2a396c2da83288027001c01080131f3e000c7d584dd25b615d407896148027001c010801501163e6c26e80f10039001e01080b50046004c003801501163e6c1cf88e0800f004c01080231f3e000c003401381b6008401180130592004403480b50056348c04082d505b603b40618797078615e40008043003e0404012855301163dcc785821d065a1a84382881d2d9a0d9414c818f1b9a07d429e81691f810096080806907863dbc783832d0d422074b668dc70a7a3e9c2a8818f03e202bc72b4013804a00dc02180131f5500ae011802100ea018406f8289007d0096012801500ee34c2012cf9f00fe34da00ec08b1f3615d42b98f5a80030094000802b014200740618797018e038c84d94710092003401b82c901a62f6a024c75501be15ac2b286bf05de053415585990b2e2cf418a40378116022469b401d80022b4400e8037018e05540714037837a031a00ec00101e200ac05080df20c2088400e80e2804b012401580a1004a00dc03b801500420294000854f01b23e6c6998ae720c20b6c1648189035a381c2d18f6f00222f6c72b811d02060cb407881a703fa3e42024c02b0142009401b80770042029400083c301e22b4472b8d3305925a8a01bc0010063026c0064025805602840108007814a3eaa000c02b014203b4a3a8037031200ac0508021001a00fc0d681b305b60b5416480011ee6382c08184dd1cb6003401080ed043a3eac8e4895b0aa63e5492891251ec9) (q (ReplayFast.packedGroup 4 0x19400580010046168a000c04d0016000c00a8000800701941b940018016013400993b3001a13740038009000a000406780fb0eda01bc78c8ddf1f060c3407a80cd063e508c07582eb01ba1b7409740018016013400993b3001a13740088009000a3bb47738ecd1d6e369c0018edf15ce000406b8ec10cfa14ec3868ef2801b0134005806501b2003c573807c80170134005808d00ca33f4004803a80170024005809b00760024150400b801601542f9400b800a1e640328067008a490421286b7205e4232004c02d00ea01c40078007031a016404f801f00ca43d46b4949b00b6006a003c98d000b01340588797001e001c9d98009013a0012004c00f000e4ecc00b4005800e003c9d98289001a008401e8ae700a60324002893f0f2e26c42a489a5135d001e0058019009e002c00c84b9092602c43cb93471362009c003800f0022008400e809721962da401a8fc5019e039c06e812b2af61da430686230c660024075401981621e5c00c805c801700340138021003a02c43cb916d00164d1c8658b69004a16843ac920901890096058916d2c620092013c021016200ec8b6963113620104012c537011900061628000804706dc0004021817a000200fc0bb0001007605c8000802b0b5c000401385a20002008c0010146003c02380ad01ee) (ReplayFast.packedGroup 0 0x50012000405980be8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37439 : (runProg 6 (evenMask 217) (s37439,get4 s37439 0) p37439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h63 h64 h84 h93 h94 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R (R Z7844 u52 52) u108 108),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z4504,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1429 84),Z5440,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u48 Z2463 48),(R Z7116 u52 52),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u84 Z181 84),Z3670,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z901 84),Z4786,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1692 65),Z5696,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7295,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z3988,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1067 93),(R Z4949 u14 14),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1850,Z6786,Z1850,Z1850⟩,⟨Z2863,(R Z7518 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R Z541 u107 107),(R Z4283 u45 45),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1225 84),Z5254,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z2057 102),Z6896,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7714 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3505,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u48 Z776 48),(R Z4630 u45 45),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5485 u45 45),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z7175,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z940 u20 20),Z4826,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z1740 106),(R Z5808 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u84 Z2711 84),(R Z7356 u28 28),(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u1 Z396 1),Z4039,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1124 u94 94),(R Z4987 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1897 u45 45),Z6817,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2909,(R Z7568 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R Z569 u28 28),Z4324,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1276 121),Z5314,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6931,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7745 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z810 u112 112),Z4683,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u93 Z1582 93),Z5595,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2602,(R Z7217 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z306 7),Z3828,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1002 84),(R Z4871 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1767,Z5864,Z1767,Z1767⟩,⟨(R Z2767 u125 125),(R Z7421 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4090 u14 14) u45 45),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u71 Z1161 71),(R (R Z5030 u14 14) u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1963 102),(R Z6852 u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2930,Z7607,Z2930,Z2930⟩⟩,⟨⟨(R Z598 u108 108),Z4422,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5355 u45 45),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u48 Z2247 48),Z6985,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3335,(R (R Z7763 u28 28) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨Z859,(R Z4735 u14 14),Z859,Z859⟩,⟨Z1649,Z5643,Z1649,Z1649⟩,⟨Z2645,(R Z7256 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z327 71),Z3868,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1018 84),(R Z4922 u14 14),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1818,Z6751,Z1818,Z1818⟩,⟨Z2828,Z7469,Z2828,Z2828⟩⟩,⟨⟨(R u106 Z485 106),(R Z4223 u45 45),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1202,(R Z5200 u45 45),Z1202,Z1202⟩,⟨(R u7 Z1996 7),(R Z6876 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7646 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z683,Z4458,Z683,Z683⟩,⟨Z1384,Z5403,Z1384,Z1384⟩,⟨(R (R Z2345 u110 110) u125 125),Z7024,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3384,(R Z7808 u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,(R Z7850 u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R (R Z4591 u45 45) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1433,Z5449,Z1433,Z1433⟩,⟨(R u48 Z2472 48),(R Z7132 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z185,Z3706,Z185,Z185⟩,⟨(R u84 Z905 84),Z4793,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1700 65),Z5703,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2696 84),Z7320,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z363 71),Z4003,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1079,(R (R Z4957 u14 14) u107 107),Z1079,Z1079⟩,⟨Z1857,(R Z6791 u52 52),Z1857,Z1857⟩,⟨Z2874,(R Z7526 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z546,Z4294,Z546,Z546⟩,⟨Z1232,(R Z5279 u107 107),Z1232,Z1232⟩,⟨(R u102 Z2072 102),Z6900,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3106,(R (R Z7728 u52 52) u108 108),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,(R Z4638 u45 45),Z785,Z785⟩,⟨(R (R u93 Z1499 93) u125 125),Z5496,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2550 121),Z7182,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3786,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z944 84),Z4834,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u106 Z1746 106),(R Z5824 u45 45),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2735,Z7380,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),(R Z4058 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,(R (R Z4994 u14 14) u45 45),Z1129,Z1129⟩,⟨(R u102 Z1902 102),(R Z6835 u108 108),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2914,(R Z7588 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z574,Z4345,Z574,Z574⟩,⟨Z1288,Z5321,Z1288,Z1288⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6947,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3305 126),(R Z7749 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z823 1),Z4698,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,(R Z5620 u107 107),Z1606,Z1606⟩,⟨(R Z2611 u122 122),(R Z7225 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z3833,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1006 84),(R Z4878 u45 45),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1782,Z6714,Z1782,Z1782⟩,⟨(R u126 Z2803 126),Z7437,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4099 u14 14),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u71 Z1169 71),(R (R Z5034 u14 14) u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6858,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2946 57),(R Z7614 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z626,(R Z4435 u107 107),Z626,Z626⟩,⟨(R Z1363 u28 28),Z5360,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2251,(R Z6995 u28 28),Z2251,Z2251⟩,⟨Z3351,(R Z7767 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R (R Z4742 u14 14) u107 107),Z882,Z882⟩,⟨(R Z1653 u94 94),(R Z5675 u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2651,(R Z7268 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),Z3882,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1022 84),(R (R Z4929 u14 14) u45 45),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1823,Z6757,Z1823,Z1823⟩,⟨(R u63 Z2834 63),(R Z7479 u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z497,Z4235,Z497,Z497⟩,⟨(R u84 Z1209 84),(R Z5213 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2012 71),Z6884,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7650 u28 28) u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4478 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1389,Z5408,Z1389,Z1389⟩,⟨(R u63 (R u48 Z2407 48) 63),(R (R Z7032 u52 52) u108 108),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3390,(R Z7819 u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4603 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1437 84),(R (R Z5473 u45 45) u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2512 57),Z7153,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z194,Z3732,Z194,Z194⟩,⟨Z909,Z4797,Z909,Z909⟩,⟨Z1706,(R (R Z5792 u45 45) u107 107),Z1706,Z1706⟩,⟨(R u84 Z2701 84),Z7329,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4019 u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4962 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1866 u108 108),(R Z6804 u52 52),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2878,(R Z7530 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z551,Z4299,Z551,Z551⟩,⟨(R u57 Z1245 57),(R Z5288 u45 45),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2097 57),Z6919,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7734 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,(R Z4643 u45 45),Z796,Z796⟩,⟨(R u63 Z1560 63),Z5501,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2570,Z7193,Z2570,Z2570⟩⟩,⟨⟨(R u102 Z288 102),Z3803,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z950 84),(R Z4841 u45 45),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u106 Z1752 106),(R Z5829 u45 45),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7392 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4062 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),(R Z4999 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1911,(R Z6840 u28 28),Z1911,Z1911⟩,⟨Z2921,(R Z7592 u28 28),Z2921,Z2921⟩⟩,⟨⟨Z580,Z4352,Z580,Z580⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5340,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2200,Z6964,Z2200,Z2200⟩,⟨Z3319,(R Z7753 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5627 u45 45),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,(R Z7246 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z3858,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1010 84),Z4889,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1790,(R Z6738 u28 28),Z1790,Z1790⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7446 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z477,(R Z4111 u14 14),Z477,Z477⟩,⟨(R u71 Z1175 71),(R Z5045 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z6864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7622,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z632,Z4447,Z632,Z632⟩,⟨Z1370,(R Z5385 u107 107),Z1370,Z1370⟩,⟨(R u48 Z2261 48),(R Z7000 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3357,(R Z7787 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),(R Z4747 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1658 u94 94),(R Z5681 u45 45),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2657,(R Z7276 u52 52),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),Z3886,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1049 u29 29),(R Z4935 u14 14),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1831,(R Z6762 u52 52),Z1831,Z1831⟩,⟨(R u63 Z2839 63),(R (R Z7484 u52 52) u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z514,Z4247,Z514,Z514⟩,⟨(R u84 Z1215 84),Z5218,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R Z7692 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4490,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1393,Z5413,Z1393,Z1393⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7072 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3417,Z7826,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R Z4614 u107 107),Z758,Z758⟩,⟨Z1443,(R Z5478 u107 107),Z1443,Z1443⟩,⟨(R u57 Z2524 57),Z7157,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z928,Z4807,Z928,Z928⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5803 u107 107),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u84 Z2707 84),(R Z7343 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z386,Z4031,Z386,Z386⟩,⟨Z1105,(R (R Z4982 u14 14) u107 107),Z1105,Z1105⟩,⟨(R Z1870 u108 108),Z6811,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7550 u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z559,Z4304,Z559,Z559⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5303,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6925,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R (R Z7739 u28 28) u52 52),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z806 u112 112),Z4679,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u63 Z1572 63),(R Z5590 u45 45),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7200 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z292 102),Z3823,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z997 84),Z4846,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5835 u45 45),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2758,(R Z7413 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z436,(R Z4071 u14 14),Z436,Z436⟩,⟨(R u7 Z1146 7),(R (R Z5024 u14 14) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1954 102),(R Z6845 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2926,(R Z7596 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R Z594 u108 108),Z4359,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5347,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2212,(R Z6978 u108 108),Z2212,Z2212⟩,⟨Z3326,(R (R Z7759 u28 28) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z4716,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1639,Z5638,Z1639,Z1639⟩,⟨(R Z2638 u52 52),(R Z7252 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3862,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1014 84),Z4894,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1814,(R Z6744 u108 108),Z1814,Z1814⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7451 u28 28) u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u106 Z481 106),Z4203,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1191,(R Z5051 u14 14),Z1191,Z1191⟩,⟨(R u7 Z1990 7),Z6868,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z7632 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4453,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1375,(R Z5392 u45 45),Z1375,Z1375⟩,⟨Z2336,Z7017,Z2336,Z2336⟩,⟨Z3375,(R Z7796 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z163,Z3656,Z163,Z163⟩,⟨(R u84 Z894 84),Z4772,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1668 1),(R Z5685 u45 45),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,(R (R Z7288 u52 52) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z339 7),Z3927,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1056,(R (R Z4944 u14 14) u45 45),Z1056,Z1056⟩,⟨(R Z1844 u52 52),Z6773,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2854,Z7500,Z2854,Z2854⟩⟩,⟨⟨Z519,Z4266,Z519,Z519⟩,⟨(R u84 Z1221 84),(R Z5249 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7696 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4497,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1425 84),(R Z5435 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u48 (R u46 Z2456 46) 48),(R Z7097 u28 28),(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,⟨Z3427,(R Z7832 u52 52),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R Z7845 u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4506,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1430,(R Z5445 u107 107),Z1430,Z1430⟩,⟨(R u48 (R u46 Z2465 46) 48),Z7121,(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩⟩,⟨⟨Z182,Z3690,Z182,Z182⟩,⟨(R u84 Z902 84),Z4787,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1694 65),Z5698,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2693,(R Z7297 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z344 7),Z3990,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1072,(R Z4950 u14 14),Z1072,Z1072⟩,⟨Z1851,Z6788,Z1851,Z1851⟩,⟨Z2864,(R Z7520 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R Z543 u107 107),(R Z4284 u45 45),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1226 84),Z5255,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2059 102),(R Z6897 u108 108),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7716 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z777 48),(R Z4631 u45 45),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5486 u45 45),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z7176,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z247,Z3780,Z247,Z247⟩,⟨(R Z941 u20 20),(R Z4830 u45 45),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1741,(R Z5809 u107 107),Z1741,Z1741⟩,⟨(R u84 Z2712 84),(R Z7357 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1126 u94 94),(R Z4988 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z1898 102),Z6822,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2910,(R Z7576 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R Z570 u28 28),(R Z4334 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 Z1277 121),Z5315,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6934,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7746 u28 28) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,Z4686,Z811,Z811⟩,⟨(R u93 Z1590 93),Z5596,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2607 u122 122),Z7220,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z308 7),Z3829,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1003 84),(R Z4872 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1770,Z5866,Z1770,Z1770⟩,⟨(R Z2769 u125 125),(R Z7424 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4091 u14 14) u45 45),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u71 Z1163 71),(R (R Z5031 u14 14) u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1969 102),Z6853,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2939 57),(R Z7608 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4423,Z599,Z599⟩,⟨Z1341,Z5357,Z1341,Z1341⟩,⟨(R u48 Z2248 48),(R Z6988 u108 108),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3337,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z864,(R Z4736 u14 14),Z864,Z864⟩,⟨Z1650,Z5644,Z1650,Z1650⟩,⟨Z2646,Z7258,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z328 71),Z3875,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1019 84),(R Z4924 u14 14),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1819,Z6753,Z1819,Z1819⟩,⟨Z2829,(R Z7470 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u106 Z486 106),(R Z4224 u45 45),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1203 u20 20),Z5206,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6878 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R Z7647 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z689,Z4459,Z689,Z689⟩,⟨Z1385,Z5404,Z1385,Z1385⟩,⟨(R (R Z2346 u110 110) u125 125),Z7026,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3385,(R Z7810 u52 52),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R (R Z7851 u52 52) u108 108),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4598 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1434 84),Z5450,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R u48 Z2479 48) u64 64),(R (R Z7133 u28 28) u108 108),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨(R u84 Z186 84),Z3716,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z906 84),Z4794,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1701 65),Z5705,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2697,(R Z7322 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z364 71),Z4004,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1082,(R (R Z4958 u14 14) u45 45),Z1082,Z1082⟩,⟨Z1860,Z6799,Z1860,Z1860⟩,⟨(R Z2875 u127 127),(R (R Z7527 u28 28) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z547,Z4295,Z547,Z547⟩,⟨Z1235,(R Z5280 u107 107),Z1235,Z1235⟩,⟨Z2075,(R Z6907 u28 28),Z2075,Z2075⟩,⟨Z3115,(R Z7729 u108 108),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3522,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z787,(R Z4639 u45 45),Z787,Z787⟩,⟨Z1553,Z5497,Z1553,Z1553⟩,⟨(R u121 Z2551 121),(R Z7184 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3787,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u84 Z945 84),Z4835,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5825 u45 45),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7382,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4059 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R Z4996 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1903 102),(R Z6837 u52 52),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2916,(R Z7589 u28 28),Z2916,Z2916⟩⟩,⟨⟨Z575,Z4347,Z575,Z575⟩,⟨Z1296,Z5322,Z1296,Z1296⟩,⟨Z2194,(R Z6955 u108 108),Z2194,Z2194⟩,⟨(R (R Z3315 u112 112) u127 127),(R (R Z7750 u28 28) u108 108),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z825 1),Z4699,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1614,(R Z5621 u107 107),Z1614,Z1614⟩,⟨(R Z2612 u122 122),(R Z7236 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3835,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1007 84),(R Z4879 u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1787,Z6724,Z1787,Z1787⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7440 u108 108),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z472,(R Z4102 u14 14),Z472,Z472⟩,⟨(R u71 Z1171 71),(R Z5042 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6859 u108 108),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2947 57),Z7615,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4438 u45 45),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1364 u28 28),Z5361,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2252,(R Z6996 u28 28),Z2252,Z2252⟩,⟨Z3352,(R (R Z7768 u28 28) u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,(R (R Z4743 u14 14) u45 45),Z884,Z884⟩,⟨(R Z1654 u94 94),(R Z5676 u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2652,Z7273,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z3883,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R Z4931 u14 14),Z1023,Z1023⟩,⟨Z1825,Z6759,Z1825,Z1825⟩,⟨(R u63 Z2836 63),Z7480,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z499,Z4239,Z499,Z499⟩,⟨Z1210,(R Z5214 u45 45),Z1210,Z1210⟩,⟨(R u71 Z2013 71),Z6885,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7677,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4479 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1390,Z5409,Z1390,Z1390⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7043 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3412,(R Z7821 u52 52),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z4604 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1438 84),(R Z5475 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2515 57),(R Z7154 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3756,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z910,Z4801,Z910,Z910⟩,⟨Z1712,(R (R Z5793 u45 45) u107 107),Z1712,Z1712⟩,⟨(R u84 Z2702 84),Z7332,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4020 u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4963 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1867,Z6805,Z1867,Z1867⟩,⟨Z2888,Z7545,Z2888,Z2888⟩⟩,⟨⟨Z553,Z4300,Z553,Z553⟩,⟨(R u57 Z1250 57),(R Z5289 u45 45),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6920,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7736 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z798,(R Z4644 u45 45),Z798,Z798⟩,⟨(R u63 Z1562 63),Z5503,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7195,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z289 102),Z3805,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z952 84),Z4843,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z1753 106),(R Z5830 u45 45),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2746,Z7396,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z428 65),(R Z4063 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),(R Z5000 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1914,(R Z6841 u28 28),Z1914,Z1914⟩,⟨Z2923,(R (R Z7593 u28 28) u108 108),Z2923,Z2923⟩⟩,⟨⟨Z583,Z4355,Z583,Z583⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5343 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2204,Z6965,Z2204,Z2204⟩,⟨Z3321,(R Z7754 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),Z4711,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5628 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z7248 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z3859,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1011 84),Z4890,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1791,Z6739,Z1791,Z1791⟩,⟨(R u126 Z2813 126),(R Z7448 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z478,(R Z4114 u14 14),Z478,Z478⟩,⟨Z1177,(R Z5047 u14 14),Z1177,Z1177⟩,⟨(R u7 Z1984 7),(R Z6865 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7623 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4449,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1372,(R Z5386 u107 107),Z1372,Z1372⟩,⟨Z2262,Z7003,Z2262,Z2262⟩,⟨Z3359,(R Z7791 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z890 u20 20),(R Z4748 u14 14),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1659,(R Z5682 u45 45),Z1659,Z1659⟩,⟨Z2658,Z7277,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),Z3895,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1051 93),(R Z4937 u14 14),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1833,Z6766,Z1833,Z1833⟩,⟨(R u63 Z2840 63),(R Z7488 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z515,Z4254,Z515,Z515⟩,⟨Z1217,Z5219,Z1217,Z1217⟩,⟨(R u71 Z2021 71),Z6889,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R (R Z7693 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4492,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1421,Z5415,Z1421,Z1421⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7075,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3422,(R Z7827 u108 108),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,(R Z4626 u45 45),Z764,Z764⟩,⟨(R u93 Z1484 93),(R Z5482 u45 45),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2535 121),(R Z7163 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3764,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z932,Z4809,Z932,Z932⟩,⟨(R Z1735 u38 38),(R Z5804 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u84 Z2708 84),Z7346,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z387,Z4034,Z387,Z387⟩,⟨Z1108,(R (R Z4983 u14 14) u45 45),Z1108,Z1108⟩,⟨Z1871,Z6813,Z1871,Z1871⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7557 u108 108),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z561,Z4318,Z561,Z561⟩,⟨(R u121 Z1270 121),Z5304,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6926,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3231 63),(R Z7741 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z807 u112 112),Z4680,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R Z1574 u29 29),Z5592,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7208,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z293 102),Z3824,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z998 84),Z4847,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1757 102),Z5853,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2761,Z7416,Z2761,Z2761⟩⟩,⟨⟨Z440,(R Z4074 u14 14),Z440,Z440⟩,⟨(R u7 Z1148 7),(R (R Z5025 u14 14) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1956 102),(R (R Z6846 u28 28) u52 52),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2927,(R Z7601 u108 108),Z2927,Z2927⟩⟩,⟨⟨(R Z595 u108 108),Z4362,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5348,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2213,Z6979,Z2213,Z2213⟩,⟨Z3327,(R Z7760 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),Z4722,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1640,Z5639,Z1640,Z1640⟩,⟨Z2640,(R (R Z7253 u28 28) u108 108),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z324 71),Z3863,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1015 84),Z4899,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1815 u107 107),(R Z6746 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,(R Z7452 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u106 Z482 106),Z4205,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1196,(R Z5052 u14 14),Z1196,Z1196⟩,⟨(R u7 Z1992 7),(R Z6870 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7639 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z647,Z4454,Z647,Z647⟩,⟨Z1376,(R Z5393 u45 45),Z1376,Z1376⟩,⟨Z2339,(R Z7018 u108 108),Z2339,Z2339⟩,⟨Z3378,Z7798,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3661,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z895,(R Z4776 u45 45),Z895,Z895⟩,⟨(R u1 Z1672 1),Z5693,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,(R Z7289 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z340 7),(R Z3939 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1058 93),(R Z4946 u14 14),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1845,Z6778,Z1845,Z1845⟩,⟨Z2855,Z7506,Z2855,Z2855⟩⟩,⟨⟨Z522,(R Z4278 u107 107),Z522,Z522⟩,⟨Z1222,(R Z5250 u45 45),Z1222,Z1222⟩,⟨Z2036,Z6893,Z2036,Z2036⟩,⟨Z3071,(R Z7708 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),Z4498,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1426,Z5437,Z1426,Z1426⟩,⟨(R u48 (R u46 Z2458 46) 48),Z7100,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,⟨Z3428,(R Z7837 u108 108),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R Z7848 u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z4507,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1431 84),(R Z5446 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u48 (R u46 Z2467 46) 48),(R Z7126 u52 52),(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩⟩,⟨⟨(R u84 Z183 84),Z3691,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z903 84),(R Z4790 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1695 65),Z5699,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2694,Z7300,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z361 71),Z4001,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,(R Z4953 u14 14),Z1076,Z1076⟩,⟨Z1854,(R Z6789 u108 108),Z1854,Z1854⟩,⟨(R Z2872 u127 127),Z7521,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z544 u107 107),Z4291,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1227 84),Z5256,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u102 Z2068 102),Z6898,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3102,(R Z7723 u108 108),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z778 48),(R Z4634 u45 45),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5494,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7178 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3783,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z942 u20 20),Z4832,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5812 u107 107),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2713,(R (R Z7358 u28 28) u108 108),Z2713,Z2713⟩⟩,⟨⟨(R u1 Z402 1),(R Z4053 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1127 u94 94),(R Z4989 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z1899 102),(R Z6827 u52 52),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2912,(R Z7578 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R Z572 u28 28),(R Z4338 u45 45),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5318 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6942 u108 108),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u126 Z3301 126),(R Z7747 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),Z4694,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1591 93),(R (R Z5617 u45 45) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2608 u122 122),(R Z7223 u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z3830,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1004 84),(R Z4874 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1771,Z5869,Z1771,Z1771⟩,⟨(R Z2770 u125 125),(R Z7430 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z467,(R (R Z4092 u14 14) u45 45),Z467,Z467⟩,⟨(R u71 Z1165 71),(R (R Z5032 u14 14) u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6854 u52 52),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2941 57),Z7611,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4424,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1355,Z5358,Z1355,Z1355⟩,⟨(R u48 Z2249 48),(R Z6990 u52 52),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3339,(R (R Z7765 u28 28) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3633,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z869,(R Z4738 u14 14),Z869,Z869⟩,⟨Z1651,(R (R Z5672 u45 45) u107 107),Z1651,Z1651⟩,⟨Z2647,(R Z7261 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z329 71),Z3880,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1020 84),(R Z4925 u14 14),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1820,(R Z6754 u28 28),Z1820,Z1820⟩,⟨(R u63 Z2830 63),Z7471,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z487,Z4231,Z487,Z487⟩,⟨(R Z1205 u20 20),Z5209,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z6879 u52 52) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R (R Z7648 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4462,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1386,Z5405,Z1386,Z1386⟩,⟨(R Z2347 u125 125),(R Z7027 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R (R Z7813 u52 52) u108 108),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3447,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R Z4599 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1435 84),Z5451,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2507,(R Z7141 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u84 Z187 84),Z3719,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z907,Z4795,Z907,Z907⟩,⟨(R u65 Z1703 65),(R (R Z5790 u45 45) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2699 84),Z7324,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4014 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1088,(R Z4960 u14 14),Z1088,Z1088⟩,⟨Z1863,Z6801,Z1863,Z1863⟩,⟨(R Z2876 u127 127),(R Z7528 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z548,Z4297,Z548,Z548⟩,⟨(R u57 Z1239 57),(R Z5286 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u112 112),Z6910,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7732 u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z790,(R Z4640 u45 45),Z790,Z790⟩,⟨Z1558,Z5499,Z1558,Z1558⟩,⟨Z2556,Z7187,Z2556,Z2556⟩⟩,⟨⟨(R u102 Z286 102),Z3789,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z947 84),Z4836,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1750 102),(R Z5826 u45 45),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7388 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4060 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R Z4997 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1905 102),Z6838,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2917,(R Z7590 u28 28),Z2917,Z2917⟩⟩,⟨⟨Z577,Z4348,Z577,Z577⟩,⟨(R (R Z1309 u28 28) u30 30),Z5323,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2196,(R Z6957 u52 52),Z2196,Z2196⟩,⟨Z3317,(R Z7751 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z827 1),Z4702,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5622 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7238 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z3837,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),(R Z4880 u45 45),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,(R Z6727 u108 108),Z1788,Z1788⟩,⟨(R u126 Z2807 126),(R Z7442 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4103 u14 14),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u71 Z1172 71),(R Z5043 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6861 u52 52),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7616 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z629,(R Z4439 u45 45),Z629,Z629⟩,⟨(R Z1365 u28 28),(R (R Z5382 u45 45) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2259 48),(R (R Z6997 u28 28) u108 108),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3353,(R Z7778 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z885 u20 20),(R Z4745 u14 14),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1655 u94 94),(R Z5677 u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2655,(R Z7274 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),Z3884,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1044 u29 29),(R Z4933 u14 14),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1827,(R Z6760 u108 108),Z1827,Z1827⟩,⟨Z2837,(R Z7481 u52 52),Z2837,Z2837⟩⟩,⟨⟨Z500,Z4243,Z500,Z500⟩,⟨Z1212,Z5216,Z1212,Z1212⟩,⟨(R u71 Z2016 71),Z6886,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R Z7687 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,(R Z4482 u45 45),Z705,Z705⟩,⟨Z1391,Z5410,Z1391,Z1391⟩,⟨(R (R Z2449 u107 107) u112 112),Z7046,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3413,(R Z7823 u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4607 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1439,(R Z5476 u107 107),Z1439,Z1439⟩,⟨(R u57 Z2516 57),Z7155,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z915,(R Z4804 u107 107),Z915,Z915⟩,⟨Z1715,(R (R Z5794 u45 45) u107 107),Z1715,Z1715⟩,⟨(R u84 Z2705 84),(R Z7333 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z369 71),Z4026,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4964 u14 14),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1868 u108 108),(R Z6808 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7547,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z555,Z4301,Z555,Z555⟩,⟨(R u57 Z1251 57),(R Z5290 u45 45),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6922 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7737 u28 28) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z801,Z4674,Z801,Z801⟩,⟨(R u63 Z1563 63),Z5504,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7198 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3806,Z290,Z290⟩,⟨Z958,Z4844,Z958,Z958⟩,⟨Z1754,(R Z5832 u45 45),Z1754,Z1754⟩,⟨Z2749,(R Z7407 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z430 65),(R Z4064 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1923,(R Z6843 u28 28),Z1923,Z1923⟩,⟨Z2924,(R Z7594 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z584,Z4356,Z584,Z584⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5344 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z6972 u28 28),Z2207,Z2207⟩,⟨Z3323,(R (R Z7755 u28 28) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),Z4714,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1637,(R Z5629 u45 45),Z1637,Z1637⟩,⟨(R Z2635 u52 52),(R Z7249 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3860,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1012 84),Z4891,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1794,Z6741,Z1794,Z1794⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7449 u28 28) u108 108),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4115 u14 14),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1182,(R Z5048 u14 14),Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z6866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7627 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u93 Z637 93),Z4450,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1373,(R Z5387 u107 107),Z1373,Z1373⟩,⟨(R Z2266 u42 42),(R Z7005 u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3372,(R (R Z7792 u52 52) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R u84 Z891 84),(R Z4749 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1663 1),(R Z5683 u45 45),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z7283 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z337 7),(R Z3899 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1053,(R Z4939 u14 14),Z1053,Z1053⟩,⟨Z1836,Z6767,Z1836,Z1836⟩,⟨Z2848,(R Z7491 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z517,Z4262,Z517,Z517⟩,⟨(R u84 Z1219 84),Z5235,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2022 71),Z6890,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R Z7694 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4494,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1422 84),Z5431,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7088,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3424,(R (R Z7828 u52 52) u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z768 48),(R Z4627 u45 45),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u93 Z1487 93),(R Z5483 u45 45),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2538 121),(R Z7167 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z935,Z4810,Z935,Z935⟩,⟨(R Z1736 u42 42),(R Z5805 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2709,Z7347,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z389 1),Z4036,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,(R Z4985 u14 14),Z1114,Z1114⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6814 u108 108),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7561 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z564,Z4319,Z564,Z564⟩,⟨(R u121 Z1271 121),Z5307,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),(R Z6928 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7743 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z808 u112 112),Z4681,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u93 Z1580 93),Z5593,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2589,(R Z7211 u108 108),Z2589,Z2589⟩⟩,⟨⟨Z294,Z3826,Z294,Z294⟩,⟨(R u84 Z1000 84),(R (R Z4868 u45 45) u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u106 Z1758 106),Z5854,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2764,(R Z7419 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z443,(R Z4075 u14 14),Z443,Z443⟩,⟨(R u7 Z1149 7),(R (R Z5026 u14 14) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1957 102),(R Z6847 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2928,Z7602,Z2928,Z2928⟩⟩,⟨⟨(R Z596 u108 108),Z4363,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1338 u122 122),Z5349,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2214,(R Z6980 u52 52),Z2214,Z2214⟩,⟨Z3331,(R (R Z7761 u28 28) u52 52),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z4723,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1641,Z5640,Z1641,Z1641⟩,⟨Z2642,(R Z7254 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z325 71),Z3864,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1016 84),Z4901,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1816 u107 107),Z6748,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2826,(R Z7457 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z483,Z4206,Z483,Z483⟩,⟨Z1197,(R Z5054 u14 14),Z1197,Z1197⟩,⟨(R u7 Z1993 7),Z6873,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z7641 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z679,Z4455,Z679,Z679⟩,⟨Z1377,(R Z5394 u45 45),Z1377,Z1377⟩,⟨(R (R Z2342 u110 110) u125 125),Z7019,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3380,(R Z7799 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3663,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z897,Z4778,Z897,Z897⟩,⟨(R u1 Z1677 1),Z5694,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2663,(R Z7292 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z341 7),Z3967,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1060 93),(R Z4947 u14 14),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1847,Z6780,Z1847,Z1847⟩,⟨Z2857,(R Z7508 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z525,(R Z4280 u107 107),Z525,Z525⟩,⟨Z1223,Z5252,Z1223,Z1223⟩,⟨(R u48 Z2047 48),Z6894,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7711,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4499,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1427,Z5438,Z1427,Z1427⟩,⟨(R u48 Z2459 48),(R Z7103 u108 108),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3430,(R (R Z7838 u52 52) u108 108),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,(R (R Z7849 u52 52) u108 108),(R u1 Z7 1)⟩,⟨(R u71 Z739 71),(R (R Z4590 u45 45) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1432,Z5448,Z1432,Z1432⟩,⟨(R u48 (R u46 Z2469 46) 48),(R Z7130 u28 28),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩⟩,⟨⟨(R u84 Z184 84),Z3696,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z904 84),(R Z4791 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1698 65),Z5702,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2695,Z7301,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,(R Z4954 u14 14),Z1077,Z1077⟩,⟨Z1856,Z6790,Z1856,Z1856⟩,⟨(R Z2873 u127 127),(R Z7524 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z545 u107 107),Z4293,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1228,(R (R Z5277 u45 45) u107 107),Z1228,Z1228⟩,⟨(R u102 Z2069 102),(R Z6899 u52 52),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3104,(R Z7727 u108 108),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z779 u14 14),(R Z4635 u45 45),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5495,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z7181,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3784,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z943,Z4833,Z943,Z943⟩,⟨(R u102 Z1744 102),(R Z5823 u45 45),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2719,(R Z7359 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),(R Z4055 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u94 94),(R (R Z4993 u14 14) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z1900 102),Z6832,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2913,Z7585,Z2913,Z2913⟩⟩,⟨⟨Z573,(R Z4339 u45 45),Z573,Z573⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5319 u45 45),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6944 u52 52),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),(R Z7748 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),Z4695,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u127 127),(R Z5619 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2610 u122 122),Z7224,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z312 7),Z3832,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1005 84),(R Z4877 u45 45),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1773,Z6713,Z1773,Z1773⟩,⟨(R u126 Z2800 126),(R Z7432 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z469,(R Z4098 u14 14),Z469,Z469⟩,⟨(R u71 Z1167 71),(R (R Z5033 u14 14) u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6856,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2945 57),Z7613,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4434 u107 107),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1358,Z5359,Z1358,Z1358⟩,⟨Z2250,(R Z6994 u28 28),Z2250,Z2250⟩,⟨Z3341,(R (R Z7766 u28 28) u52 52),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,(R Z4739 u14 14),Z873,Z873⟩,⟨Z1652,(R Z5674 u107 107),Z1652,Z1652⟩,⟨Z2649,Z7262,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),Z3881,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1021 84),(R (R Z4928 u14 14) u107 107),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1822,Z6755,Z1822,Z1822⟩,⟨(R u63 Z2833 63),(R Z7472 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z493,Z4234,Z493,Z493⟩,⟨(R Z1207 u20 20),Z5210,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2010 71),(R Z6883 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7649 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4477 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1388,Z5406,Z1388,Z1388⟩,⟨Z2401,(R Z7031 u108 108),Z2401,Z2401⟩,⟨Z3388,(R Z7817 u52 52),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z4602 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1436,Z5452,Z1436,Z1436⟩,⟨(R u57 Z2509 57),Z7152,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z189,Z3725,Z189,Z189⟩,⟨Z908,Z4796,Z908,Z908⟩,⟨(R u65 Z1704 65),(R (R Z5791 u45 45) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,Z7327,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z366 71),(R Z4018 u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4961 u14 14),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1865 u108 108),(R Z6802 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2877 u127 127),(R (R Z7529 u28 28) u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z550,Z4298,Z550,Z550⟩,⟨(R u57 Z1244 57),(R Z5287 u45 45),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R Z6913 u108 108),Z2083,Z2083⟩,⟨(R Z3119 u122 122),(R Z7733 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,(R Z4642 u45 45),Z795,Z795⟩,⟨Z1559,Z5500,Z1559,Z1559⟩,⟨Z2560,(R Z7192 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z287,Z3792,Z287,Z287⟩,⟨(R u84 Z948 84),(R Z4840 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1751 102),(R Z5828 u45 45),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7391,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4061 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R Z4998 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1908,(R Z6839 u28 28),Z1908,Z1908⟩,⟨Z2920,(R Z7591 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z578,Z4350,Z578,Z578⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5324,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2198,(R Z6961 u28 28),Z2198,Z2198⟩,⟨Z3318,(R (R Z7752 u28 28) u52 52),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),Z4703,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5626 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2626,(R Z7244 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z317 7),Z3854,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1009 84),(R Z4881 u45 45),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1789,Z6731,Z1789,Z1789⟩,⟨(R u126 Z2809 126),(R Z7444 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4107 u14 14),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u71 Z1174 71),(R Z5044 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,Z6862,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7617,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4440 u45 45),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1369,(R Z5384 u107 107),Z1369,Z1369⟩,⟨(R u48 Z2260 48),(R (R Z6999 u28 28) u52 52),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3355,Z7779,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z886 u20 20),(R Z4746 u14 14),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1656 u94 94),(R Z5678 u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2656,Z7275,Z2656,Z2656⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨Z1046,(R Z4934 u14 14),Z1046,Z1046⟩,⟨Z1829,Z6761,Z1829,Z1829⟩,⟨Z2838,(R Z7483 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z503,Z4246,Z503,Z503⟩,⟨(R u84 Z1213 84),Z5217,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2018 71),Z6887,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z7690 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4483 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1392,Z5412,Z1392,Z1392⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7050,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3415,(R Z7825 u52 52),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,(R Z4610 u107 107),Z754,Z754⟩,⟨(R u84 Z1440 84),(R Z5477 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2518 57),(R Z7156 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,(R Z4805 u45 45),Z917,Z917⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5802 u107 107),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2706,Z7337,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z370 71),Z4030,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,(R Z4979 u14 14),Z1103,Z1103⟩,⟨(R Z1869 u108 108),Z6810,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7548 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z557,Z4303,Z557,Z557⟩,⟨(R u121 Z1265 121),Z5299,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6923,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3201 126),(R Z7738 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨Z805,Z4675,Z805,Z805⟩,⟨(R u63 Z1571 63),(R Z5589 u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7199,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u102 Z291 102),Z3809,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z969,Z4845,Z969,Z969⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5833 u45 45),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2755,(R Z7409 u52 52),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z431 65),(R Z4070 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),(R (R Z5023 u14 14) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1951 102),(R (R Z6844 u28 28) u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2925,(R (R Z7595 u28 28) u52 52),Z2925,Z2925⟩⟩,⟨⟨Z586,Z4358,Z586,Z586⟩,⟨Z1328,Z5346,Z1328,Z1328⟩,⟨Z2210,Z6976,Z2210,Z2210⟩,⟨Z3325,(R Z7758 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),Z4715,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1638,(R Z5630 u45 45),Z1638,Z1638⟩,⟨(R Z2637 u52 52),(R Z7250 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3861,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1013 84),Z4892,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1813 u107 107),Z6743,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2816 126),(R Z7450 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z480,Z4191,Z480,Z480⟩,⟨Z1186,(R Z5049 u14 14),Z1186,Z1186⟩,⟨(R u7 Z1987 7),(R Z6867 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R (R Z7628 u52 52) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4451,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1374,(R Z5391 u45 45),Z1374,Z1374⟩,⟨Z2334,Z7016,Z2334,Z2334⟩,⟨Z3373,(R Z7793 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3654,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z892 84),Z4768,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1666 1),(R Z5684 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,(R Z7287 u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z338 7),Z3915,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1054 93),(R Z4940 u14 14),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1839 u52 52),Z6772,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2852,Z7494,Z2852,Z2852⟩⟩,⟨⟨Z518,Z4263,Z518,Z518⟩,⟨(R u84 Z1220 84),(R Z5239 u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2023 71),(R Z6891 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R (R Z7695 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4495,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1423,(R Z5434 u107 107),Z1423,Z1423⟩,⟨(R u48 (R u46 Z2455 46) 48),(R Z7093 u52 52),(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,⟨Z3425,(R Z7829 u108 108),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,(R Z4628 u45 45),Z775,Z775⟩,⟨(R u93 Z1490 93),(R Z5484 u45 45),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2541 121),(R (R Z7168 u52 52) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z938 u20 20),Z4811,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5807 u107 107),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u84 Z2710 84),(R Z7353 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u1 Z392 1),Z4038,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1123 u94 94),(R Z4986 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1895 u38 38) u45 45),Z6815,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z2905,(R Z7566 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R Z567 u28 28),Z4322,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5308,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u106 Z2171 106),Z6929,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7744 u28 28) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z809 u112 112),Z4682,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u93 Z1581 93),Z5594,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2590,(R Z7213 u52 52),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z304 7),Z3827,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1001 84),(R Z4870 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨(R Z2766 u125 125),Z7420,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z454,(R (R Z4086 u14 14) u107 107),Z454,Z454⟩,⟨(R u71 Z1158 71),(R (R Z5027 u14 14) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1962 102),Z6849,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2929,Z7605,Z2929,Z2929⟩⟩,⟨⟨(R Z597 u108 108),Z4421,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5354 u107 107),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2215,(R Z6982 u28 28),Z2215,Z2215⟩,⟨Z3333,(R Z7762 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),(R Z4734 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1642,Z5641,Z1642,Z1642⟩,⟨Z2644,(R (R Z7255 u28 28) u52 52),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z326 71),Z3866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1017 84),(R Z4921 u14 14),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1817 u107 107),Z6749,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2827 63),(R Z7466 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u106 Z484 106),Z4207,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1198,Z5196,Z1198,Z1198⟩,⟨(R u7 Z1995 7),(R Z6874 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7645 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z680,Z4456,Z680,Z680⟩,⟨Z1379,(R Z5395 u45 45),Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7020 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3382,(R Z7801 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3665,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z899,Z4784,Z899,Z899⟩,⟨(R u65 Z1689 65),Z5695,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z7294,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z342 7),(R Z3974 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1064 93),(R Z4948 u14 14),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1848,(R Z6783 u28 28),Z1848,Z1848⟩,⟨Z2858,(R Z7510 u52 52),Z2858,Z2858⟩⟩,⟨⟨Z540,(R Z4282 u45 45),Z540,Z540⟩,⟨Z1224,Z5253,Z1224,Z1224⟩,⟨(R Z2053 u38 38),Z6895,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7713,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4502,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1428 84),Z5439,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u48 Z2461 48),Z7112,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3434,(R Z7843 u108 108),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37439 ok37439)
