import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31625 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7896017197248293535772) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 8265105214304626065460) (lf 7046766631) (lf 7046766631)) (node (lf 1843405) (lf 1035945570495938646) (lf 1843405) (lf 1843405)) (node (lf 2023669) (lf 792724800862027814) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 9150611967044938924060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1035927976699183158) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 138000521404464) (lf 15101272279) (lf 15101272279)) (lf 2056429)) (node (node (lf 1777825) (lf 963862687690440744) (lf 1777825) (lf 1777825)) (node (lf 94905178115550791936065562) (lf 125358016593996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12986944728738600517664) (lf 1130511269347491872) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457325)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 9150593979034708475980) (lf 15503777987) (lf 15503777987)) (node (lf 61030076801099) (lf 1130534361910591562) (lf 61030076801099) (lf 61030076801099)) (lf 3391851))) (node (node (node (lf 872488965) (lf 10469457948) (lf 872488965) (lf 872488965)) (node (lf 92919873962120) (lf 8855473082258443518004) (lf 92919873962120) (lf 92919873962120)) (node (lf 14295916691) (lf 126450951569498) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 8781650074967428808752) (lf 991349) (lf 991349))) (node (node (lf 11879456905) (lf 98967321215016) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 1116992771199942710) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905947) (lf 137997836943368) (lf 52232909905947) (lf 52232909905947)) (lf 14093884496544902529118)) (node (node (lf 18143888236557) (lf 9150620980841263448104) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819284126) (lf 123159664394326) (lf 12819284126) (lf 12819284126)) (node (lf 57731139264581) (lf 1130507971215212582) (lf 57731139264581) (lf 57731139264581)) (lf 3277119)) (node (node (lf 88253503491431971867082756) (lf 1080958476085968940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 747672311913824264) (lf 7315693613) (lf 7315693613)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 10470015004) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 117659958689846) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510330671253) (lf 9150621011627589025888) (lf 121510330671253) (lf 121510330671253)) (lf 7986798679)) (node (node (lf 12013756563) (lf 8855256902879259574312) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 112156226453562) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241820701) (lf 1130514566540247052) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 8117414157133615890572) (lf 7527091331768779194412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 15033253984) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 1130534359763107882) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424597)) (node (node (lf 125905692565637) (lf 819754096684089396) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285601153092) (lf 9150593983432754987092) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826438324303) (lf 8781442889593360089100) (lf 69826438324303) (lf 69826438324303)) (lf 3383707))) (node (node (node (lf 352267) (lf 9150539909450900865052) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 918834387998048310) (lf 103915728511117) (lf 103915728511117)) (node (lf 14967038151) (lf 1117018060370149476) (lf 14967038151) (lf 14967038151)) (lf 140754200477940)) (node (node (lf 14295408773) (lf 7822338313941447966760) (lf 14295408773) (lf 14295408773)) (node (lf 16577454263) (lf 1117018059967332410) (lf 16577454263) (lf 16577454263)) (node (lf 69825364451415) (lf 1130494776270176282) (lf 69825364451415) (lf 69825364451415)) (lf 3195163)) (node (node (lf 53328528777233) (lf 125355869110316) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369609413) (lf 136355548954736) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720617126) (lf 138001460822078) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408225)) (node (node (lf 127004935774371) (lf 7896125296833490157620) (lf 127004935774371) (lf 127004935774371)) (node (lf 6375989319) (lf 1035945568885227606) (lf 6375989319) (lf 6375989319)) (node (lf 17248952559) (lf 8781505947684724785178) (lf 17248952559) (lf 17248952559)) (lf 7822176177757792567324)))) (node (node (node (node (lf 286739) (lf 9150395794262824747036) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 1008905279020679220) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174915729) (lf 9150666042126304673878) (lf 16174915729) (lf 16174915729)) (node (lf 2007219) (lf 972868785957175334) (lf 2007219) (lf 2007219))) (node (node (lf 13825720464) (lf 1116978477548781596) (lf 13825720464) (lf 13825720464)) (node (lf 11216124826914795126800) (lf 1008906379203444790) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272277) (lf 1130480481410842632) (lf 15101272277) (lf 15101272277)) (lf 2105581)) (node (node (lf 50029725442067) (lf 92367433187368) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124061) (lf 136353133035596) (lf 4094124061) (lf 4094124061)) (node (lf 1859683) (lf 137999447556128) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 11476983971) (lf 1008900881645305900) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 8855464088253328293964) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133265261609002) (lf 1103512765488545886) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3309935))) (node (node (node (lf 2483134469) (lf 85769020981276) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 1116991671688314932) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 131948912394330) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 7453376422963449479230) (lf 2040053) (lf 2040053))) (node (node (lf 1450129) (lf 8264952085320225423400) (lf 1450129) (lf 1450129)) (node (lf 12148170915) (lf 1116992771602710582) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357961242) (lf 1130491476795719692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249018097)) (node (node (lf 18143888187405) (lf 92367433318440) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819284126) (lf 131955757547606) (lf 12819284126) (lf 12819284126)) (node (lf 57731139018789) (lf 1130525563401519142) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 125905424130211) (lf 1080958477025542188) (lf 125905424130211) (lf 125905424130211)) (node (lf 58829979639883) (lf 9150548947436481200212) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 8191147077034557440008) (lf 16175177901) (lf 16175177901)) (lf 3473785))) (node (node (node (lf 581639) (lf 8412634117704157593628) (lf 581639) (lf 581639)) (node (lf 33538124898317) (lf 126456051843126) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002017000365523092) (lf 123153758896224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130775)) (node (node (lf 46732801187861) (lf 1116985074618155048) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 116554273030202) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101304989) (lf 137998105378828) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 4228112411) (lf 8855256905078282829868) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 126459138850916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127239) (lf 1130514568956166192) (lf 65427989127239) (lf 65427989127239)) (lf 3359063)) (node (node (lf 8412490009117514285188) (lf 112162266251316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980293) (lf 9150611997831264501844) (lf 13758980293) (lf 13758980293)) (node (lf 16108085478) (lf 8191210129628363997196) (lf 16108085478) (lf 16108085478)) (lf 3506559))) (node (node (node (lf 80999653353768227677749252) (lf 9150548916650155622428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 8486457137089800208438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348821) (lf 9150666050922397696102) (lf 53332287348821) (lf 53332287348821)) (lf 2056315)) (node (node (lf 117110136348821) (lf 918826690074476584) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120623157) (lf 1117019159478976570) (lf 8120623157) (lf 8120623157)) (node (lf 105785658223678075989245982) (lf 1130511268944838682) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277089)) (node (node (lf 1297089471455674384) (lf 136350985551916) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15369543813) (lf 8265096220299510841420) (lf 15369543813) (lf 15369543813)) (node (lf 57731273498665) (lf 1103492972534120516) (lf 57731273498665) (lf 57731273498665)) (lf 3375461)) (node (node (lf 126455112851618) (lf 918833287144243252) (lf 126455112851618) (lf 126455112851618)) (node (lf 1695943) (lf 117656200626262) (lf 1695943) (lf 1695943)) (node (lf 1153054011731837104) (lf 6494001601647080685604) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 9150341751067296202780)))) (node (node (node (node (lf 1204357) (lf 7896026204447548293148) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 8486511179185817124916) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069697327248) (lf 1035951066443415642) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2023603) (lf 7305766430581369323562) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 6641602578033813061672) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 1026920777712959542) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 1130494775062216712) (lf 16711885013) (lf 16711885013)) (lf 1941725)) (node (node (lf 85232590957989897477251082) (lf 1008898683964227624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058221) (lf 123159530176596) (lf 12685058221) (lf 12685058221)) (node (lf 7181459491) (lf 1130500274499485732) (lf 7181459491) (lf 7181459491)) (lf 3522869)) (node (node (lf 15235113123) (lf 1026915280154820652) (lf 15235113123) (lf 15235113123)) (node (lf 1630405) (lf 9150621000632472748108) (lf 1630405) (lf 1630405)) (node (lf 7584194667) (lf 7969687068957837836296) (lf 7584194667) (lf 7584194667)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 1116991672091082804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51133264076869) (lf 131949851967578) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 8781623061066245931070) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 100066832859176) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 737338) (lf 1482805) (lf 1482805)) (node (lf 6510321755) (lf 792710508083281932) (lf 6510321755) (lf 6510321755)) (lf 3162371)) (node (node (lf 85837127663780156267462668) (lf 6715425585324827770924) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033746499) (lf 15301640282) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 855777395541000234) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342663)) (node (node (lf 99517413531813) (lf 7822239241346715402292) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291233317385855918090) (lf 116555346821204) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080994217999302828) (lf 8781505937789120135176) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3375485))) (node (node (node (lf 9740061023700435124228) (lf 9150503880653881835548) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90673421238059478307651596) (lf 12214845494) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106587207) (lf 8855473108646722584676) (lf 48934106587207) (lf 48934106587207)) (lf 1117028512710705334)) (node (node (lf 14295408787) (lf 11275026472) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 1117009263874179130) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008927826794610844) (lf 1130493676355878932) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3178765)) (node (node (lf 12819112095) (lf 1035922479140782124) (lf 12819112095) (lf 12819112095)) (node (lf 11953940561512599404548) (lf 15301853284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798886) (lf 1071953476190060592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067)) (node (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 13758931085) (lf 1035944470984310868) (lf 13758931085) (lf 13758931085)) (node (lf 1974385) (lf 8191210134026410508308) (lf 1974385) (lf 1974385)) (lf 1080962874132037639))) (node (node (node (lf 112711552966797) (lf 1116978477548650524) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8265105215404137693238) (lf 3288719399) (lf 3288719399)) (node (lf 1549304248956297302) (lf 131949851967594) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 1007675)) (node (node (lf 1761427) (lf 8265096200508301541416) (lf 1761427) (lf 1761427)) (node (lf 34638710399003) (lf 8456585274) (lf 34638710399003) (lf 34638710399003)) (node (lf 123160269275294) (lf 1130525562596212762) (lf 123160269275294) (lf 123160269275294)) (lf 3309861)) (node (node (lf 15100813469) (lf 8412634126500250615852) (lf 15100813469) (lf 15100813469)) (node (lf 125908377182341) (lf 8855392030659290234956) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 1130534361507938372) (lf 66528037642341) (lf 66528037642341)) (lf 3506533)) (node (node (lf 1384489) (lf 7896161325630509187124) (lf 1384489) (lf 1384489)) (node (lf 14966972619) (lf 9150593984532266614870) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7010555471708161441828) (lf 974931) (lf 974931)) (lf 8486276978811053899804)))) (node (node (node (node (lf 1597587) (lf 8486322014807327686684) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 1026919678201331764) (lf 92919941079177) (lf 92919941079177)) (node (lf 5704933395) (lf 123153758814298) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 8781650071668893925418) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 7527046293573482151976) (lf 9731940489) (lf 9731940489)) (node (lf 131953275011216) (lf 8855473083357955145782) (lf 131953275011216) (lf 131953275011216)) (node (lf 2040025) (lf 1103489669972656136) (lf 2040025) (lf 2040025)) (lf 69826975227999)) (node (node (lf 10470252690) (lf 9150611973642008690728) (lf 10470252690) (lf 10470252690)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 90168208719908) (lf 15504007363) (lf 15504007363)) (lf 3473723)) (node (node (lf 29140078370853) (lf 1035922479409578028) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613961) (lf 9150666036628746534988) (lf 1613961) (lf 1613961)) (node (lf 7584194661) (lf 738665112659066888) (lf 7584194661) (lf 7584194661)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (node (lf 11544125602) (lf 1080963973643714614) (lf 11544125602) (lf 11544125602)) (node (lf 102762974708232082422267924) (lf 9150612004428334268512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 1071967769371410506) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 819747497198403624) (lf 14161191059) (lf 14161191059)) (node (lf 4094074917) (lf 868410) (lf 4094074917) (lf 4094074917)) (node (lf 6510321749) (lf 1130507969470382092) (lf 6510321749) (lf 6510321749)) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 8855247897879028072492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277955) (lf 16643981402) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 1130514568553513002) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457357)) (node (node (lf 125906229469349) (lf 8412535051706494795828) (lf 125906229469349) (lf 125906229469349)) (node (lf 13691871426) (lf 8412724220483030745172) (lf 13691871426) (lf 13691871426)) (node (lf 62129856929871) (lf 7969741114352389636108) (lf 62129856929871) (lf 62129856929871)) (lf 3473789))) (node (node (node (lf 11342585993) (lf 8412670146501176623132) (lf 11342585993) (lf 11342585993)) (node (lf 97318390292621) (lf 8412634131997808754742) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856315822162) (lf 1117018059967381604) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 8121032793)) (node (node (lf 10537312389) (lf 11275157544) (lf 10537312389) (lf 10537312389)) (node (lf 4228309031) (lf 126450683035706) (lf 4228309031) (lf 4228309031)) (node (lf 69825498701915) (lf 1130525562193559572) (lf 69825498701915) (lf 69825498701915)) (lf 3244303)) (node (node (lf 14966579355) (lf 116559775957036) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 15436071014) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 1130514569895690302) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490139)) (node (node (lf 88859811084653856798556166) (lf 131953475846196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 747682207518474266) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1032203))) (node (node (node (lf 918828892453732493) (lf 1008892085552283676) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7449468971) (lf 9150548930943806783542) (lf 7449468971) (lf 7449468971)) (node (lf 136903762043093) (lf 137999447662624) (lf 136903762043093) (lf 136903762043093)) (lf 892989)) (node (node (lf 117659959279762) (lf 8265105207707556298792) (lf 117659959279762) (lf 117659959279762)) (node (lf 34638576050203) (lf 116561923440716) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690051161) (lf 1130494776672829472) (lf 53332690051161) (lf 53332690051161)) (lf 3195179)) (node (node (lf 2885984291) (lf 918828890439909420) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 1008918473160212556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044840) (lf 1130534361642156102) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3424615)) (node (node (lf 3288670247) (lf 8855392017465150701620) (lf 3288670247) (lf 3288670247)) (node (lf 16040845519) (lf 1026938371241181270) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 7969849213937586257956) (lf 811091) (lf 811091)) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 286725) (lf 810733700873879580) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 8855401024664405458996) (lf 57727112241161) (lf 57727112241161)) (node (lf 1974477) (lf 1080981565830152278) (lf 1974477) (lf 1974477)) (node (lf 2056437) (lf 7969849215037097885734) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 8855473069064303984668) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 100064014581814) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885015) (lf 138001460928574) (lf 16711885015) (lf 16711885015)) (lf 2056413)) (node (node (lf 1777801) (lf 1026913080728829992) (lf 1777801) (lf 1777801)) (node (lf 1548349) (lf 126457528238156) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098144) (lf 1130512368859136032) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522861)) (node (node (lf 11476967587) (lf 954857687458938924) (lf 11476967587) (lf 11476967587)) (node (lf 14430101703) (lf 1008918475173527628) (lf 14430101703) (lf 14430101703)) (node (lf 61030076604459) (lf 134704670769240) (lf 61030076604459) (lf 61030076604459)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 918820090991296540) (lf 1409359877) (lf 1409359877)) (node (lf 96768366002312) (lf 9150620987438333214772) (lf 96768366002312) (lf 96768366002312)) (node (lf 14430134467) (lf 1080990361923141722) (lf 14430134467) (lf 14430134467)) (node (lf 958565) (lf 1071953475720249392) (lf 958565) (lf 958565))) (node (node (lf 1187977) (lf 7822230227550390878248) (lf 1187977) (lf 1187977)) (node (lf 3959873587) (lf 100064014712886) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1130534357481406472) (lf 52232909840411) (lf 52232909840411)) (lf 14093884496544902529086)) (node (node (lf 33537319477275) (lf 1035920281728499752) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564854) (lf 125358687682646) (lf 1564854) (lf 1564854)) (node (lf 57731139264549) (lf 1130511269750145062) (lf 57731139264549) (lf 57731139264549)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 1116987273641803820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829174317131) (lf 8412679184486756958292) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315497005) (lf 7969759126551875895304) (lf 7315497005) (lf 7315497005)) (lf 3408249))) (node (node (node (lf 7231862348606289805445) (lf 7822338307344378200092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 12214550582) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 1035951068054077536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986798647)) (node (node (lf 14161240211) (lf 9150404808059149271080) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995749) (lf 1008918473160097850) (lf 103915996995749) (lf 103915996995749)) (node (lf 6241755165) (lf 999876090942701580) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 1302559) (lf 8412535047308448284716) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 131956428636256) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 125906229436549) (lf 12080070708) (lf 125906229436549) (lf 125906229436549)) (node (lf 12249124504285601153036) (lf 1008922873220038740) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110621361578709332299202606) (lf 7231979437793722482700) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3408255))) (node (node (node (lf 614411) (lf 954848891365916700) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 7896161326730020814902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16577650887) (lf 1080990361923174502) (lf 16577650887) (lf 16577650887)) (lf 1153058410315284696)) (node (node (lf 14295670933) (lf 918826689000734760) (lf 14295670933) (lf 14295670933)) (node (lf 16577388711) (lf 125352782102586) (lf 16577388711) (lf 16577388711)) (node (lf 69825364418639) (lf 1130496975293464602) (lf 69825364418639) (lf 69825364418639)) (lf 3490077)) (node (node (lf 1297054836638056464) (lf 126455380754476) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13758931077) (lf 16107159664) (lf 13758931077) (lf 13758931077)) (node (lf 9076870067985174806694) (lf 1071961172771455038) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993)) (node (node (lf 127005875314855) (lf 918833286070501428) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449731143) (lf 117654858448982) (lf 7449731143) (lf 7449731143)) (node (lf 16175194289) (lf 7969741125347505913888) (lf 16175194289) (lf 16175194289)) (lf 756690505345335324)))) (node (node (node (node (lf 548883) (lf 100066027552796) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 1035926877187555380) (lf 2751766537) (lf 2751766537)) (node (lf 1974497) (lf 1080981566769725526) (lf 1974497) (lf 1974497)) (node (lf 2056439) (lf 999890383721447462) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 9150666010240467468316) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 8855446061760190873654) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272277) (lf 1130488177992351752) (lf 15101272277) (lf 15101272277)) (lf 2105565)) (node (node (lf 50031738724379) (lf 8412724196293774934056) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 13691240524) (lf 4094074925) (lf 4094074925)) (node (lf 6913040483) (lf 1130534359092019232) (lf 6913040483) (lf 6913040483)) (lf 3277107)) (node (node (lf 12013854883) (lf 9150593961442522431532) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 9150611993433217990732) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133265261412394) (lf 1130534363252768862) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375473))) (node (node (node (lf 4630683653) (lf 85770363158556) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 98964503085108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972369477) (lf 136347495776346) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007269) (lf 8191246185913173721150) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 9150395800859894513704) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 13690830906) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357895706) (lf 1130493675819008012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249018081)) (node (node (lf 33537319477261) (lf 9150666016837537234984) (lf 33537319477261) (lf 33537319477261)) (node (lf 1597507) (lf 136353804124246) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 137999850209318) (lf 59930162274341) (lf 59930162274341)) (lf 3211591)) (node (node (lf 99517413499043) (lf 1116987274044571692) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979607107) (lf 1008922871206723668) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 792708308187611144) (lf 15906676941) (lf 15906676941)) (lf 3506553))) (node (node (node (lf 1122313) (lf 8486421093999130017820) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 12214681654) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002018649834291348) (lf 9150666047623862812768) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16712130743)) (node (node (lf 10182836931262867980292) (lf 112161460944936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098981675319574692) (lf 1008922871206674490) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832804045) (lf 1130534357749841932) (lf 14832804045) (lf 14832804045)) (lf 3227913)) (node (node (lf 6375596059) (lf 9150404810258172526636) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 15301689444) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1103500667773452336) (lf 57731273252903) (lf 57731273252903)) (lf 3424599)) (node (node (lf 8412526037914533249156) (lf 116560312827956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906480331) (lf 1035944469642133588) (lf 15906480331) (lf 15906480331)) (node (lf 16108085454) (lf 8781505939988143390732) (lf 16108085454) (lf 16108085454)) (lf 3539327))) (node (node (node (lf 81000833945388945089052676) (lf 1008892084881145884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 954863183674900534) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426882133) (lf 1080990362862747750) (lf 66526426882133) (lf 66526426882133)) (lf 1040507)) (node (node (lf 117110136283269) (lf 8855355982071061905448) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623145) (lf 126452293746746) (lf 8120623145) (lf 8120623145)) (node (lf 123710025162911) (lf 1130512368456482842) (lf 123710025162911) (lf 123710025162911)) (lf 3178789)) (node (node (lf 10805829789) (lf 11543756844) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 8412670172889455689804) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 1103500669115629636) (lf 66528037642343) (lf 66528037642343)) (lf 3391845)) (node (node (lf 1035927981128999074) (lf 8855355988668131672116) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1827023) (lf 8412724221582542372950) (lf 1827023) (lf 1827023)) (node (lf 958563) (lf 7969741127546529169444) (lf 958563) (lf 958563)) (lf 6715389547731715719196)))) (node (node (node (node (lf 1335429) (lf 819740900128636956) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 8855446060660679245876) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 123152416637018) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 7969849217236121141290) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 6715389554328785485864) (lf 2214731785) (lf 2214731785)) (node (lf 132503030800529) (lf 8855464076158700388406) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950553) (lf 1130496974085505032) (lf 16711950553) (lf 16711950553)) (lf 1941693)) (node (node (lf 85232590957989897410068490) (lf 8486529186987256873000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058205) (lf 125358553464916) (lf 12685058205) (lf 12685058205)) (node (lf 15504023779) (lf 1130512369127571492) (lf 15504023779) (lf 15504023779)) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 8855464070661142249516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777863) (lf 1035940072937799756) (lf 1777863) (lf 1777863)) (node (lf 7315742821) (lf 7969714090555602108424) (lf 7315742821) (lf 7315742821)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 10469720092) (lf 11074084997) (lf 11074084997)) (node (lf 11544125602) (lf 12214288438) (lf 11544125602) (lf 11544125602)) (node (lf 48933972254741) (lf 136347898544218) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 999903577860980798) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220755) (lf 7527091329569755938856) (lf 1220755) (lf 1220755)) (node (lf 4094074931) (lf 15033172026) (lf 4094074931) (lf 4094074931)) (node (lf 6241869909) (lf 792710508485935116) (lf 6241869909) (lf 6241869909)) (lf 3187075)) (node (node (lf 103914654638221) (lf 98967589650476) (lf 103914654638221) (lf 103914654638221)) (node (lf 6644359235) (lf 15435874394) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076771388835266596) (lf 1130507971483648042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195211)) (node (node (lf 95119098552453) (lf 7896026217641687826484) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291233317385788735498) (lf 1080980466318393428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 972852293282758664) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 1188972292462395396) (lf 918820094346887196) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 90673421238057828838834188) (lf 7822338321638029361206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 99516339626131) (lf 123156577386536) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319459988) (lf 117653784674362) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826911) (lf 1130496974890811412) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 14966595743) (lf 1080958476085575724) (lf 14966595743) (lf 14966595743)) (node (lf 13758931139) (lf 15435907174) (lf 13758931139) (lf 13758931139)) (node (lf 127008828350631) (lf 1130534360165761072) (lf 127008828350631) (lf 127008828350631)) (lf 3391835)) (node (node (lf 56627600613411) (lf 125356405981236) (lf 56627600613411) (lf 56627600613411)) (node (lf 14832738445) (lf 1080980466318524500) (lf 14832738445) (lf 14832738445)) (node (lf 62129856946281) (lf 8781505944386189901844) (lf 62129856946281) (lf 62129856946281)) (lf 1080962874132037643))) (node (node (node (lf 774704907479523460) (lf 85770363420700) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228259887) (lf 8486466144289054965814) (lf 4228259887) (lf 4228259887)) (node (lf 1549304248956297300) (lf 136347898544234) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 1007709)) (node (node (lf 1499295) (lf 8412670153098246389800) (lf 1499295) (lf 1499295)) (node (lf 33539064422427) (lf 1117024657037197370) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008928926440472734) (lf 137999044902938) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162407)) (node (node (lf 1008894837821505680) (lf 918828889097732140) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 9150539935839179931724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227497) (lf 1130514570432561222) (lf 62129454227497) (lf 62129454227497)) (lf 3539301)) (node (node (lf 26940786663461) (lf 954862083089530932) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 8486529212276024311894) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 7969786163542802956324) (lf 1007715) (lf 1007715)) (lf 774704904928591900)))) (node (node (node (node (lf 1597603) (lf 819740901202378780) (lf 1597603) (lf 1597603)) (node (lf 792726454291169416) (lf 8855464075059188760628) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107619411) (lf 125351439925338) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 7969849220534656024624) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 8855211866882985787432) (lf 10805715085) (lf 10805715085)) (node (lf 131953274978448) (lf 9150620988537844842550) (lf 131953274978448) (lf 131953274978448)) (node (lf 52233044189211) (lf 1130512367248523272) (lf 52233044189211) (lf 52233044189211)) (lf 69826975227967)) (node (node (lf 10604470418) (lf 1026913082473742376) (lf 10604470418) (lf 10604470418)) (node (lf 69823216705591) (lf 136353669906516) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 1130534359360454692) (lf 15504007331) (lf 15504007331)) (lf 3506491)) (node (node (lf 55528357437477) (lf 8855473077860397006892) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564237449) (lf 1080976069211586636) (lf 14564237449) (lf 14564237449)) (node (lf 7584194637) (lf 6494001586253917896712) (lf 7584194637) (lf 7584194637)) (lf 3473779))) (node (node (node (lf 13221601413) (lf 10469851164) (lf 13221601413) (lf 13221601413)) (node (lf 1400994) (lf 1116992771199549494) (lf 1400994) (lf 1400994)) (node (lf 102762974726246480931749908) (lf 1026943868799320160) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800679) (lf 999917871512141912) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269907) (lf 8264961092519480180776) (lf 1269907) (lf 1269907)) (node (lf 4094074901) (lf 16107044922) (lf 4094074901) (lf 4094074901)) (node (lf 6510321741) (lf 1103489670241091596) (lf 6510321741) (lf 6510321741)) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 9150395803058917769260) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 1032282) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1130522265135022122) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490125)) (node (node (lf 125905424130181) (lf 8486322028001467220020) (lf 125905424130181) (lf 125905424130181)) (node (lf 13826089154) (lf 8486511196778003169364) (lf 13826089154) (lf 13826089154)) (node (lf 69826572574823) (lf 7010528436916257636364) (lf 69826572574823) (lf 69826572574823)) (lf 3506557))) (node (node (node (lf 1384585) (lf 8486457122796149047324) (lf 1384585) (lf 1384585)) (node (lf 95119232770189) (lf 8486421108292781178934) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419557713788998) (lf 125352782151780) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 13872496543863466164312)) (node (node (lf 12147990677) (lf 131952670539816) (lf 12147990677) (lf 12147990677)) (node (lf 7986405415) (lf 7114276922) (lf 7986405415) (lf 7986405415)) (node (lf 53332690034719) (lf 1130534358286712852) (lf 53332690034719) (lf 53332690034719)) (lf 3260687)) (node (node (lf 1564831) (lf 117659287601196) (lf 1564831) (lf 1564831)) (node (lf 125907840311491) (lf 16107044970) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 1130522266477199422) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244383)) (node (node (lf 88859811120685952419553286) (lf 136351522422836) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 1080980467258097748) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510992432) (lf 7969786158045244817434) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 7114276871))) (node (node (node (lf 918828892453707908) (lf 8855446047466539712540) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243495) (lf 963870384271835190) (lf 4228243495) (lf 4228243495)) (node (lf 14564384981) (lf 137999716098084) (lf 14564384981) (lf 14564384981)) (lf 761917)) (node (node (lf 1319061) (lf 8412679160297501147176) (lf 1319061) (lf 1319061)) (node (lf 32439015923739) (lf 117661435084876) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690051105) (lf 1130496975696117792) (lf 53332690051105) (lf 53332690051105)) (lf 3244331)) (node (node (lf 2886000675) (lf 8412670155297269645356) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504854511622) (lf 1117004865827717196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030211084363) (lf 1130522267282505802) (lf 61030211084363) (lf 61030211084363)) (lf 3457383)) (node (node (lf 26940786663433) (lf 9150539922645040398388) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695949) (lf 1035945569153761366) (lf 1695949) (lf 1695949)) (node (lf 811059) (lf 8781505953182282924068) (lf 811059) (lf 811059)) (lf 98966515908636))))) (node (node (node (node (node (lf 548869) (lf 8264952078723155656732) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 9150548929844295155764) (lf 3288670245) (lf 3288670245)) (node (lf 1679505) (lf 1117010363385987158) (lf 1679505) (lf 1679505)) (node (lf 2007267) (lf 855775195645329446) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 9150620974244193681436) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 8412724203990356328502) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777879) (lf 138003608412254) (lf 1777879) (lf 1777879)) (lf 2056381)) (node (node (lf 118757994430600) (lf 92366091010088) (lf 118757994430600) (lf 118757994430600)) (node (lf 4094124085) (lf 13691076684) (lf 4094124085) (lf 4094124085)) (node (lf 15101321377) (lf 1130514567882424352) (lf 15101321377) (lf 15101321377)) (lf 3178801)) (node (node (lf 12013838499) (lf 8412679162496524402732) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 8486529206778466173004) (lf 15503843527) (lf 15503843527)) (node (lf 58830516477995) (lf 1103512765085892696) (lf 58830516477995) (lf 58830516477995)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 85767947239452) (lf 2483101701) (lf 2483101701)) (node (lf 96768365985928) (lf 1035926878798266420) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430134419) (lf 1117019159478976602) (lf 14430134419) (lf 14430134419)) (node (lf 958549) (lf 8191237178713918963774) (lf 958549) (lf 958549))) (node (node (lf 11879587985) (lf 7896017203845363302440) (lf 11879587985) (lf 11879587985)) (node (lf 92484965266054652776169490) (lf 9150666024534118629430) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 50033349713947) (lf 1130484879725854732) (lf 50033349713947) (lf 50033349713947)) (lf 14093884496544902398014)) (node (node (lf 51129505521691) (lf 1080956277062713384) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564830) (lf 126458199326806) (lf 1564830) (lf 1564830)) (node (lf 59930162520133) (lf 1130512369261789222) (lf 59930162520133) (lf 59930162520133)) (lf 3547567)) (node (node (lf 95119098552483) (lf 94566456573996) (lf 95119098552483) (lf 95119098552483)) (node (lf 50032947060803) (lf 8486466160781729382484) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177957) (lf 7010555456314998652936) (lf 16175177957) (lf 16175177957)) (lf 3424633))) (node (node (node (lf 73735) (lf 918820091930968092) (lf 73735) (lf 73735)) (node (lf 33538124898341) (lf 123157516910646) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406036) (lf 1080987063388291168) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986667575)) (node (node (lf 1220629) (lf 819747499614322728) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 1117004865827602490) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101305045) (lf 1130525561656688652) (lf 15101305045) (lf 15101305045)) (lf 3383707)) (node (node (lf 2214846491) (lf 8486322023603420708908) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 136354475212896) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 1103489672657010736) (lf 61029942616135) (lf 61029942616135)) (lf 3490133)) (node (node (lf 6641602578041397330052) (lf 1116991671687921716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939107644646129676) (lf 1026937270387376212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192058063) (lf 7305766414088694906892) (lf 132507192058063) (lf 132507192058063)) (lf 3441023))) (node (node (node (lf 1155085) (lf 963856089278496796) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 8265096208204882935862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9076798002144061571270) (lf 1117019159479009382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905708437720)) (node (node (lf 99516339626117) (lf 8265060171711282511912) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161190) (lf 126450951569466) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105784551419033653416149022) (lf 1130500273828397082) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522845)) (node (node (lf 10625756950164884652048) (lf 11543593004) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369674949) (lf 16644030584) (lf 15369674949) (lf 15369674949)) (node (lf 62129454243941) (lf 1130534361105285182) (lf 62129454243941) (lf 62129454243941)) (lf 3490145)) (node (node (lf 127005875298467) (lf 8265060178308352278580) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1080981565830021206) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 747685506053357600) (lf 16175177905) (lf 16175177905)) (lf 8264898035527627112476)))) (node (node (node (node (lf 548899) (lf 7527091322972686172188) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 1080962874132348980) (lf 7046766629) (lf 7046766629)) (node (lf 1843345) (lf 1117010363788755030) (lf 1843345) (lf 1843345)) (node (lf 2023651) (lf 792726999885283370) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 1080949680932519964) (lf 1140957193) (lf 1140957193)) (node (lf 97318390276241) (lf 1008906380545622070) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711885013) (lf 1130491476527284232) (lf 16711885013) (lf 16711885013)) (lf 2105533)) (node (node (lf 85231410240267290920763402) (lf 8486511172588747358248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074909) (lf 117661971955796) (lf 4094074909) (lf 4094074909)) (node (lf 7181475939) (lf 1130494776941264932) (lf 7181475939) (lf 7181475939)) (lf 3424565)) (node (node (lf 15235080355) (lf 1008900882987483180) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 1035940071595622476) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288167125515646877738) (lf 134706147213416) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408241))) (node (node (node (lf 4630814725) (lf 112160655638556) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 9150666023434607001652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972369429) (lf 8456585306) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007253) (lf 8781541996272953114686) (lf 2007253) (lf 2007253))) (node (node (lf 3422724115) (lf 810740300359565352) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 14227767354) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 1130494775330652172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17248952545)) (node (node (lf 85837127663781805736280084) (lf 1080956278002286632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4765294659) (lf 14362329174) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1130534359494672422) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227975)) (node (node (lf 125905692565667) (lf 100067638165556) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1026937269984641108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 7969849198544423469064) (lf 15906676909) (lf 15906676909)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 918820093004709916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 131953610063926) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 1080987064327864416) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 10537312403) (lf 116559507521576) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675319574676) (lf 1026937269984591930) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832803997) (lf 1130488178797658132) (lf 14832803997) (lf 14832803997)) (lf 3260681)) (node (node (lf 6375858207) (lf 11543199788) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 131956697071716) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 1130525564072607792) (lf 61029808136231) (lf 61029808136231)) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980237) (lf 8855473099850629562452) (lf 13758980237) (lf 13758980237)) (node (lf 131957436235982) (lf 7010510426915794632724) (lf 131957436235982) (lf 131957436235982)) (lf 11274616843))) (node (node (node (lf 81000834017446539126980612) (lf 1026906483659063324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 8855392018564662329398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769431) (lf 1117019159881777254) (lf 66526963769431) (lf 66526963769431)) (lf 1007723)) (node (node (lf 7822230220957683957892) (lf 9150503887250951602216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120606761) (lf 131948912394298) (lf 8120606761) (lf 8120606761)) (node (lf 123160269340878) (lf 1130514567479771162) (lf 123160269340878) (lf 123160269340878)) (lf 3195173)) (node (node (lf 15100813471) (lf 7822338316140471222316) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289221) (lf 8486457149184428113996) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243881) (lf 134703328591940) (lf 62129454243881) (lf 62129454243881)) (lf 3424613)) (node (node (lf 126456052383911) (lf 9150503893848021368884) (lf 126456052383911) (lf 126456052383911)) (node (lf 1958095) (lf 8486511197877514797142) (lf 1958095) (lf 1958095)) (node (lf 1007735) (lf 747687705076613156) (lf 1007735) (lf 1007735)) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 8264961085922410414108) (lf 1597573) (lf 1597573)) (node (lf 7046766601) (lf 9150593965840568942644) (lf 7046766601) (lf 7046766601)) (node (lf 5839167571) (lf 1080987063388209242) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 8191210146121038413866) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 774711498777133096) (lf 3288473609) (lf 3288473609)) (node (lf 97318323159184) (lf 9150611981338590085174) (lf 97318323159184) (lf 97318323159184)) (node (lf 1843417) (lf 1130500272620437512) (lf 1843417) (lf 1843417)) (lf 1810621)) (node (node (lf 86871888846994) (lf 1026913081131565096) (lf 86871888846994) (lf 86871888846994)) (node (lf 12684992669) (lf 126458065109076) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 1130514568150859812) (lf 15369789635) (lf 15369789635)) (lf 3391803)) (node (node (lf 1351717) (lf 9150611975841031946284) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 1080976068272013388) (lf 1630345) (lf 1630345)) (node (lf 7315742797) (lf 6125057697579801018376) (lf 7315742797) (lf 7315742797)) (lf 3359091))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (node (lf 11544125602) (lf 1026920777309962294) (lf 11544125602) (lf 11544125602)) (node (lf 102762974726248130400632900) (lf 8486529217773582450784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 8781650082664010203198) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 7822239234749645635624) (lf 10403094675) (lf 10403094675)) (node (lf 3557187621) (lf 15301640250) (lf 3557187621) (lf 3557187621)) (node (lf 6241869901) (lf 1130500272888872972) (lf 6241869901) (lf 6241869901)) (lf 3195139)) (node (node (lf 121506572181645) (lf 7527082324569524437036) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570650179) (lf 868442) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304034852) (lf 1130511270018580522) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3244363)) (node (node (lf 125905692598437) (lf 819754094268170292) (lf 125905692598437) (lf 125905692598437)) (node (lf 113263389532354) (lf 1117009263874228308) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856929895) (lf 7969687071156861091852) (lf 62129856929895) (lf 62129856929895)) (lf 3416479))) (node (node (node (lf 1188972292932182022) (lf 954848888949997596) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 90673421238059478307602444) (lf 918834385582129206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641470535) (lf 1035953267077333092) (lf 52232641470535) (lf 52232641470535)) (lf 8121147497)) (node (node (lf 117108525670547) (lf 125355600674856) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1117010363385823290) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1130507970007253012) (lf 53332690034775) (lf 53332690034775)) (lf 3162383)) (node (node (lf 1302683) (lf 94566456180780) (lf 1302683) (lf 1302683)) (node (lf 14295802051) (lf 131956831289446) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 1130511271360757822) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)) (node (node (lf 56628540153895) (lf 126455917625396) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906480269) (lf 1117009263874359380) (lf 15906480269) (lf 15906480269)) (node (lf 62129856913457) (lf 882786897804951572) (lf 62129856913457) (lf 62129856913457)) (lf 475143))) (node (node (node (lf 918820095555379332) (lf 8412724189696705167388) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449485359) (lf 963870382929657910) (lf 7449485359) (lf 7449485359)) (node (lf 123709622509781) (lf 1117024657439916144) (lf 123709622509781) (lf 123709622509781)) (lf 1007677)) (node (node (lf 1761439) (lf 954855487093506088) (lf 1761439) (lf 1761439)) (node (lf 34638576115755) (lf 131949851967546) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609909481630) (lf 1130534358689366042) (lf 122609909481630) (lf 122609909481630)) (lf 3227943)) (node (node (lf 1335331) (lf 8855355984270085161004) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 954875279644983372) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1130525565549002822) (lf 66527500738601) (lf 66527500738601)) (lf 3359079)) (node (node (lf 2751782949) (lf 8265096207105371308084) (lf 2751782949) (lf 2751782949)) (node (lf 14966972615) (lf 8855464093750886432854) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 792723701350400036) (lf 1007699) (lf 1007699)) (lf 8855211860285916020764)))) (node (node (node (node (lf 106663500726404) (lf 8855256896282189807644) (lf 106663500726404) (lf 106663500726404)) (node (lf 96768366002340) (lf 9150611980239078457396) (lf 96768366002340) (lf 96768366002340)) (node (lf 14430150867) (lf 1117018059967332442) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 855780693203468336) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 9150359772062875484200) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1035927978309894198) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 1130514566271811592) (lf 51133398212635) (lf 51133398212635)) (lf 69826975096895)) (node (node (lf 1286173) (lf 1035920280386322472) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 14228111444) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876069) (lf 1130496976098770982) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 55528894308389) (lf 9150620983040286703660) (lf 55528894308389) (lf 55528894308389)) (node (lf 1777801) (lf 1117004866230616140) (lf 1777801) (lf 1777801)) (node (lf 7584194605) (lf 7010510420318724866056) (lf 7584194605) (lf 7584194605)) (lf 3506547))) (node (node (node (lf 11074183301) (lf 131951865233436) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 1035951066711900256) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800663) (lf 1071975465952804952) (lf 8523800663) (lf 8523800663))) (node (node (lf 1466515) (lf 8486322021404397453352) (lf 1466515) (lf 1466515)) (node (lf 3557072917) (lf 16643981370) (lf 3557072917) (lf 3557072917)) (node (lf 6510321693) (lf 1130511268005314572) (lf 6510321693) (lf 6510321693)) (lf 3326211)) (node (node (lf 8117414157133615939724) (lf 810742499382820908) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 125359358771296) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1130525563669954602) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375445)) (node (node (lf 99517413499013) (lf 8855256909476329340980) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 1008922871877861460) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 765688909446594572) (lf 69826572574799) (lf 69826572574799)) (lf 3539325))) (node (node (node (lf 106507) (lf 954848890023739420) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 8855355989767643299894) (lf 103915728511141) (lf 103915728511141)) (node (lf 14967054551) (lf 9150666049822886068324) (lf 14967054551) (lf 14967054551)) (lf 141303956299993)) (node (node (lf 14295474325) (lf 136350717116456) (lf 14295474325) (lf 14295474325)) (node (lf 12819292339) (lf 8456454202) (lf 12819292339) (lf 12819292339)) (node (lf 69825498701911) (lf 1130491477735243802) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 1826975) (lf 11543461932) (lf 1826975) (lf 1826975)) (node (lf 125908377182403) (lf 16643981418) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 999903578733396030) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277151)) (node (node (lf 88859811120685952352403462) (lf 12080627764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 1117009264277127252) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662171696) (lf 7969849208440028119066) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 92369446043676))) (node (node (node (lf 253969) (lf 9150593952646429409308) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1008906378532306998) (lf 7449468967) (lf 7449468967)) (node (lf 15101272279) (lf 137999850315814) (lf 15101272279) (lf 15101272279)) (lf 14020074998952721350716)) (node (node (lf 1220745) (lf 8486466136592473571368) (lf 1220745) (lf 1220745)) (node (lf 94905178124558541550665770) (lf 13690945612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690018337) (lf 1130500274231050272) (lf 53332690018337) (lf 53332690018337)) (lf 3260715)) (node (node (lf 3422904355) (lf 954857686116761644) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 8412724216084984234060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930565173323) (lf 1130525565817438282) (lf 59930565173323) (lf 59930565173323)) (lf 3309929)) (node (node (lf 57727649128487) (lf 954862085505450036) (lf 57727649128487) (lf 57727649128487)) (node (lf 1843407) (lf 8855473100950141190230) (lf 1843407) (lf 1843407)) (node (lf 679987) (lf 972867686445547556) (lf 679987) (lf 679987)) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 286731) (lf 8855247889082935050268) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 963869284760207412) (lf 26940786647049) (lf 26940786647049)) (node (lf 16175079629) (lf 117656200757334) (lf 16175079629) (lf 16175079629)) (node (lf 2007251) (lf 8781505954281794551846) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 1035913684658733084) (lf 1695903) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 8486511180285328752694) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885015) (lf 138004682154094) (lf 16711885015) (lf 16711885015)) (lf 2105589)) (node (node (lf 1269787) (lf 1116985074618417192) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 131955086458956) (lf 4094124077) (lf 4094124077)) (node (lf 9445746397716005191840) (lf 1130525562998865952) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244337)) (node (node (lf 15235063971) (lf 9150548925446248644652) (lf 15235063971) (lf 15235063971)) (node (lf 15503909063) (lf 1026932872340865100) (lf 15503909063) (lf 15503909063)) (node (lf 109412288176133265261609034) (lf 138003608305758) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 1035913683047759900) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1080962874132480052) (lf 1400875) (lf 1400875)) (node (lf 963886882651390098) (lf 126452293746778) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 958517) (lf 8781532989073698357310) (lf 958517) (lf 958517))) (node (node (lf 1319057) (lf 810740297943646248) (lf 1319057) (lf 1319057)) (node (lf 12282405043) (lf 1080963974583681078) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608357357961290) (lf 1130488178260787212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 14093884496544365527102)) (node (node (lf 15944730714125) (lf 1116985074618548264) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819284126) (lf 14362165334) (lf 12819284126) (lf 12819284126)) (node (lf 59930430971973) (lf 1130514568285077542) (lf 59930430971973) (lf 59930430971973)) (lf 3178821)) (node (node (lf 99517145063587) (lf 9150666019036560490540) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979623499) (lf 8855401042256591503444) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177933) (lf 7969786148149640167432) (lf 16175177933) (lf 16175177933)) (lf 3449251))) (node (node (node (lf 319495) (lf 8265060165114212745244) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 125356540198966) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 1117015860944126048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130791)) (node (node (lf 46731190509587) (lf 11274764328) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 112158642372666) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 76974069186572) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 4228128799) (lf 819749697295401004) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 15033417824) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1130512369932877872) (lf 61029942616103) (lf 61029942616103)) (lf 3539285)) (node (node (lf 8412526040113757855906) (lf 98964502691892) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124504285601103884) (lf 8855464092651374805076) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131957436235982) (lf 7969849200743446724620) (lf 131957436235982) (lf 131957436235982)) (lf 3473791))) (node (node (node (lf 42334217805837) (lf 8855401011470265925660) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 8412670160794827784246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777753) (lf 126452293779558) (lf 1777753) (lf 1777753)) (lf 140754200461528)) (node (node (lf 117108525670533) (lf 8412634124301227360296) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421737) (lf 1080990361923141690) (lf 3691421737) (lf 3691421737)) (node (lf 105785658228184424664121374) (lf 1130507970409906202) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178785)) (node (node (lf 10625756950164884652048) (lf 131952938975276) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295801989) (lf 954875277229064268) (lf 14295801989) (lf 14295801989)) (node (lf 66527500755045) (lf 1103490773510832196) (lf 66527500755045) (lf 66527500755045)) (lf 3514795)) (node (node (lf 100066833784994) (lf 8486421107193269551156) (lf 100066833784994) (lf 100066833784994)) (node (lf 1695947) (lf 1117010363385856086) (lf 1695947) (lf 1695947)) (node (lf 17248952497) (lf 7969849211738563002400) (lf 17248952497) (lf 17248952497)) (lf 8412471988117571960860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822239228152575868956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 98964502954036) (lf 3288670217) (lf 3288670217)) (node (lf 1974417) (lf 1026943867054456922) (lf 1974417) (lf 1974417)) (node (lf 2023635) (lf 7231979454286396899370) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 1116978477951549468) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833321) (lf 8486529194683838267446) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777877) (lf 1130493675550572552) (lf 1777877) (lf 1777877)) (lf 2007261)) (node (node (lf 85232590831888008332066826) (lf 9150593959243499175976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094009373) (lf 14227816532) (lf 4094009373) (lf 4094009373)) (node (lf 7181492323) (lf 1130496975964553252) (lf 7181492323) (lf 7181492323)) (lf 3473717)) (node (node (lf 12013887651) (lf 8486529189186280128556) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865442498) (lf 8855473095452583051340) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941613) (lf 138004682096744) (lf 1941613) (lf 1941613)) (lf 3441009))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 1080962875072053300) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 46734814781461) (lf 1117024657037197402) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 8191327250706466537534) (lf 2007221) (lf 2007221))) (node (node (lf 3422773267) (lf 819747495050919976) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 14362001466) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 1130496974353940492) (lf 1810525) (lf 1810525)) (lf 141303889133792)) (node (node (lf 85837127663781805736280076) (lf 1116985075021316136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5033730115) (lf 15033172058) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 1130500274902138922) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511)) (node (node (lf 125906229436579) (lf 7527091336166825705524) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291179273090748661770) (lf 1035944469373599828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 855758702970912776) (lf 15906480301) (lf 15906480301)) (lf 3219847))) (node (node (node (lf 1188959098322862084) (lf 8855355975473992138780) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90673421238059478307651620) (lf 136351656640566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232775721043) (lf 1117015861346893920) (lf 52232775721043) (lf 52232775721043)) (lf 16577781943)) (node (node (lf 12147925139) (lf 117659019165736) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 1080980466318344250) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832738461) (lf 1130491477332590612) (lf 14832738461) (lf 14832738461)) (lf 3293449)) (node (node (lf 1319071) (lf 94564040261676) (lf 1319071) (lf 1319071)) (node (lf 55531042086981) (lf 136354743648356) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 138000521297968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277145)) (node (node (lf 8412526040113757855876) (lf 12080332852) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121509793849485) (lf 9150621005030519259220) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040902862) (lf 747678908983590932) (lf 16040902862) (lf 16040902862)) (lf 1116987273641295879))) (node (node (node (lf 95118293049477) (lf 1035913683048022044) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 954863185017077814) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 1117024657037197418) (lf 66526963769429) (lf 66526963769429)) (lf 1007707)) (node (node (lf 1499283) (lf 7896161319033439420456) (lf 1499283) (lf 1499283)) (node (lf 34638710399019) (lf 136347495776314) (lf 34638710399019) (lf 34638710399019)) (node (lf 123160269340830) (lf 1130522264061280282) (lf 123160269340830) (lf 123160269340830)) (lf 3227941)) (node (node (lf 10805813393) (lf 8265060173910305767468) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311429) (lf 954875278302806092) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500754985) (lf 1103512763743715396) (lf 66527500754985) (lf 66527500754985)) (lf 3457381)) (node (node (lf 126456052375714) (lf 918833288486420532) (lf 126456052375714) (lf 126456052375714)) (node (lf 13893198023) (lf 8855446079352376918102) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 765702103586127908) (lf 974947) (lf 974947)) (lf 8412490002516081475612)))) (node (node (node (node (lf 1335443) (lf 8412535038512355262492) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 1008905281033994292) (lf 97318121824421) (lf 97318121824421)) (node (lf 6107603027) (lf 1117015860944044122) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 8781505956480817807402) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 94569274638376) (lf 3288604689) (lf 3288604689)) (node (lf 131953275011240) (lf 1035927976967716918) (lf 131953275011240) (lf 131953275011240)) (node (lf 16711950553) (lf 1130507969201946632) (lf 16711950553) (lf 16711950553)) (lf 9445858999802391134396)) (node (node (lf 10604478619) (lf 8855464068462118993960) (lf 10604478619) (lf 10604478619)) (node (lf 103915929829532) (lf 14227947604) (lf 103915929829532) (lf 103915929829532)) (node (lf 15369789603) (lf 1130525563267301412) (lf 15369789603) (lf 15369789603)) (lf 3440955)) (node (node (lf 55528088969251) (lf 1026915281496997932) (lf 55528088969251) (lf 55528088969251)) (node (lf 1777861) (lf 1117004865827848268) (lf 1777861) (lf 1777861)) (node (lf 7315742765) (lf 7969732104954111623176) (lf 7315742765) (lf 7315742765)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (node (lf 1409195) (lf 1035927976698921014) (lf 1409195) (lf 1409195)) (node (lf 102762974726248130400632852) (lf 8855464099248444571744) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 1071961172301643838) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 7896026211044618059816) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 15435874362) (lf 3557187605) (lf 3557187605)) (node (lf 6241869853) (lf 855760903269236748) (lf 6241869853) (lf 6241869853)) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 810742498040643628) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6644392003) (lf 16107044954) (lf 6644392003) (lf 6644392003)) (node (lf 130307497435301) (lf 1130512369530224682) (lf 130307497435301) (lf 130307497435301)) (lf 3391821)) (node (node (lf 99517145063557) (lf 8264961099116549947444) (lf 99517145063557) (lf 99517145063557)) (node (lf 13826097355) (lf 116556688998484) (lf 13826097355) (lf 13826097355)) (node (lf 69826572574827) (lf 738667311682322444) (lf 69826572574827) (lf 69826572574827)) (lf 3441021))) (node (node (node (lf 1122437) (lf 8265096193911231774748) (lf 1122437) (lf 1122437)) (node (lf 97318390292645) (lf 8265060179407863906358) (lf 97318390292645) (lf 97318390292645)) (node (lf 65427317907527) (lf 1080989262411546724) (lf 65427317907527) (lf 65427317907527)) (lf 8121147481)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309043) (lf 123151745499194) (lf 4228309043) (lf 4228309043)) (node (lf 53332690034767) (lf 1130512368053829652) (lf 53332690034767) (lf 53332690034767)) (lf 3211535)) (node (node (lf 12819095707) (lf 112161729380396) (lf 12819095707) (lf 12819095707)) (node (lf 15369543875) (lf 136354877866086) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 1130512370872401982) (lf 135805189808295) (lf 135805189808295)) (lf 3473755)) (node (node (lf 88858040197222780681601030) (lf 12080463924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 116556689129556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695729) (lf 7969741122048971030554) (lf 62129722695729) (lf 62129722695729)) (lf 16643981319))) (node (node (node (lf 918828891648401540) (lf 8486511165991677591580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228243499) (lf 8855401025763917086774) (lf 4228243499) (lf 4228243499)) (node (lf 14564384981) (lf 137998105485324) (lf 14564384981) (lf 14564384981)) (lf 893021)) (node (node (lf 1761463) (lf 954855488435683368) (lf 1761463) (lf 1761463)) (node (lf 34638576115739) (lf 136347898544186) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843297) (lf 1130493677161185312) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 2617548835) (lf 9150503889449974857772) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 9150548943038434689100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642281) (lf 138001997692998) (lf 66528037642281) (lf 66528037642281)) (lf 3408231)) (node (node (lf 22542605918217) (lf 8486457135990288580660) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 9150611998930776129622) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 7231979450987862016036) (lf 1007667) (lf 1007667)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1089541) (lf 819740902544556060) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 1035926877456089140) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295916739) (lf 125352782102618) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 972874283515314224) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187981) (lf 810740295796162600) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 1080963973644107830) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905995) (lf 1130525561388253192) (lf 52232909905995) (lf 52232909905995)) (lf 69826438225983)) (node (node (lf 18143888236565) (lf 8855473075661373751336) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070832476190) (lf 14362034262) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 59930430972003) (lf 1130500274633703462) (lf 59930430972003) (lf 59930430972003)) (lf 3244351)) (node (node (lf 55528894341157) (lf 1035922480751755308) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760544960648) (lf 963886874530332756) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315693645) (lf 7969741112153366380552) (lf 7315693645) (lf 7315693645)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 136349911810076) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 116560447045686) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 8855473106447699329120) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 1071978764487688286) (lf 8523800631) (lf 8523800631))) (node (node (lf 1728659) (lf 819747498272145448) (lf 1728659) (lf 1728659)) (node (lf 33538661720085) (lf 1032250) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241820749) (lf 1130512367516958732) (lf 6241820749) (lf 6241820749)) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 100067101294636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 126458870415456) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 138000118644778) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391829)) (node (node (lf 125906229502117) (lf 9150404814656219037748) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 8855446078252865290324) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 792710507210866700) (lf 69826438324327) (lf 69826438324327)) (lf 3359103))) (node (node (node (lf 221195) (lf 8855392004271011168284) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 9150503894947532996662) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134471) (lf 1080989263351119972) (lf 14430134471) (lf 14430134471)) (lf 1153058410315284696)) (node (node (lf 12147925125) (lf 11275321384) (lf 12147925125) (lf 12147925125)) (node (lf 12819292327) (lf 1080989262411497530) (lf 12819292327) (lf 12819292327)) (node (lf 69825498701903) (lf 1130493676758532122) (lf 69825498701903) (lf 69825498701903)) (lf 3195157)) (node (node (lf 1318945) (lf 123156845821996) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 1032298) (lf 14295867589) (lf 14295867589)) (node (lf 1108012517094375590) (lf 1130525565012131902) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3318163)) (node (node (lf 100616656707747) (lf 7822338320538517733428) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449731147) (lf 1026938369496268886) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792527921200) (lf 8191210137324945391642) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 7527028272577902870556))) (node (node (node (lf 647199) (lf 1026906484061798428) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1026920777310224438) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930391) (lf 138000118751274) (lf 136904298930391) (lf 136904298930391)) (lf 2105595)) (node (node (lf 1319049) (lf 9150548923247225389096) (lf 1319049) (lf 1319049)) (node (lf 94905178124558541550665754) (lf 123158993305676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401457348696) (lf 1130507970812559392) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440941)) (node (node (lf 6644129827) (lf 8855392013067104190508) (lf 6644129827) (lf 6644129827)) (node (lf 14430036163) (lf 1008918473831350348) (lf 14430036163) (lf 14430036163)) (node (lf 59930564976683) (lf 138002266128458) (lf 59930564976683) (lf 59930564976683)) (lf 3359083)) (node (node (lf 2751782921) (lf 963869282344288308) (lf 2751782921) (lf 2751782921)) (node (lf 1974479) (lf 9150621006130030886998) (lf 1974479) (lf 1974479)) (node (lf 111830139851395718072385586) (lf 7969786164642314584102) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 7822230220953321111580))))))
set_option maxRecDepth 524288 in
private def p31625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eca7b6c60b0c2a04042324f6b8f0e1b6a7b4c33106ed3d9e23e85069ecb178c2e546c38d861d123a9c7b50ea51e963d387a48e9b1d343b387c88e7f1ed439f4a1f91b23afc50f4f5d847634ca50fcecb1eca287c7b38edb1ed2078c4b286850c06182c33f868104ca06d43308cf316963d745a94f6999ce3d6e7ad8ab89ecf2ae47658ce70c2e182c1728f5a83af011c76081d71e0e338a7b2ca1f1d962ae475f8ce712ca3d6c14786170c163d940f182e49ecb17247738cf49eb73d6c5254f638ab6157c7b0c3f70b95287e50f8ab89ebf150c7acc28b0ba2171a352c63d09ba1a92677cd5907be359250fcf59143e3afc11e823719c5287e18c8ebf1eb6287a514c02700a1287e50f86170c1628a411e8a1f1ebe0ac430186170c26182c33f868119ca090c5258ca705ca00e40ef81cd0cc233cc29c8b5d0cb20e5c6774f5f8c06185c305867f13ae292c0dc82e51696078c5a9866119e63d762b38b5c9453085c1728a4a943f1a1430186170c26182c33f868119be0b2c52582e503c61984679853b1eba286450f856714513d760cf8b4a9eb70c6c5af4f599d963d527abc23f19bd3d566738ebf82aa3afa7a9c2a306360bfa7a8cce30b0633b27a7c1f919c139be7378c8a9e9b184c3058f458abe173a79ec3ed01113ace1f083dd1e79333e0418eb2994b333c7a28ca5023e329a7a2c12902423332667cccf19ba049c6544ed1845a020476886f89e6b3d1479a8cae9e970f8c1ec8f3b072a1aea7a4cd391d0e34da7a3c3b71e760ef4010806a991f011c76081db0a9a34da0f9c1f303f6323a7a2c24d0486343a7a1c79f0d953cce02381fb1e653d062c18d269e7f0f7c1f18f3d9a4e3a1c69247138f821c4a79dce87076e0f3465f4f398a8a318a79bc097012a3232773cb531dce16ec5af4f35847e32aa799c02300993cc6693854d1ae53aee75d82868a8f15342a38d769e5f3384676854d1d0e33aa796c5451a55397e2ff867d1cbe1e52795c6a50f7f19f472f87be9e5339343b44ec98bfe3b243b44f27813e3c9601c80729e47069410e4f21872a3272772cee50de93c7e1fa8ef89e3b16dc6134f1b828a0484040806b1e331b543d686d09e2f00ec03b4ee3805e01ca763caeb0b6e2b92397c6850d0600bc018813e8def0f9c76346bb87be0f8c6b946b38de61bdc35986bb0d8e1cbc7714f1580a2000c0ec46b78d6e1b640404f1381021b5436c86b30d6e1b1c3968ee39dc60142788c08106f21b64787c79f0e593c3612d82369e171bdc3af872e9e13011c0248d249e0f05d411d4f0582f60762781c3eb1dee011c7638d4909ea3be42268d471e031534198837c9dff151c6a74efd8a9a0de277dc01704753be623084f49def0f7c1f18ef59a923a1c6a34ef38b060cc425183b29de339b467e4eef9d0e35d2776cceb1d0e33b2144c28901013bae1f380889dd31754773cb6316b616fc5aa4ee58f3e1b62384c20f04223282144c6dd05121aec3844ee3800a0de2770c05f00c2338a668c11d023e01cc01b8cd09d6f01340408eb70d8d3b7e16f83289dbb099476dc1890475055e0ab83249db30e142ac4ed781060c9276ac26d1da7060c11d47298f5a1ca2768c7af0dad05460a883249d9f018413780971d9d3b1676286dc9d9f058c0408eb70dcd3b3635986c700991b7e3d786de9d97056c1924ec98f821e52763c3cd076d3b160eb86bb0ded3b0e3e187818f6a1e020e7c6f701021aec36e41c7838e004c0e74ec182f6075a75fc0bb02353af61428ebb81023ae63828eb78f5a1b5275ac11d023e048466d8ccb1d6700dc0394eb187c20f74757cd791d0e3602727c18103cd1e462ed86c18d821e42362ce4f0cb51afe3df87c50d8a1afc3c587790bb607e42a84ead8d061854301836508853aae316835f0996110a23cc62d08f2198a0c6c18b031a187a754c629091a197a361c6c30f553a9e02d82229d4b042c0964ea38626036c750c62f054e0b3274fc6290d52197a74ec18500393a6e31f86a49d3318b420e847b099a0374222470d8cd61a920c3c67d030e1c323ccc7990bfd1d063d387409d2f18a432386609d2b1d643b3871a8ea31f043a84e93814a0a52748c6290cbd1d263e087489d1f1e9c3864e8d8cd61a842ec87bf0f821e2a745c65b0ec713fc3d287a70ec53a2631585390d22110a11ac18304690ed61a083b49d0f0fbc1a083ba970b2e1474385650ae22e42743cb990ace2e3a5c2cb8b171215ac5c246678d56199a742c6f30f5a1c1273ece7d0cc93a0e2cc8e818c4614d473fc67d0eda061e3d387b6830b06140c3861e9cfb19242764e7b8c8e199273cce6d1cdd39de31486669ceb029414c4e73819e39c60d5801c876b0fbc1da4e6f993a128c64f4e698c5e06e42a044ef867639a2276c4ef010e13b2736c1530a0a39ae1f584f09cd30f241f383b49ccf070c0d7801c9ccb133c34b4e63896a19bc1d385951cc3129c33e87511cbf1f043d84e5d8f461dae3da876a9cb7093c72cc67d0e021e4c3dc4e57898e1a5a72ac66f096a0e9c2564e53896212a2728c3fd081a0222727c7a11c9b1f043df4ba7974e2efc2358bee974f11b42378ba69c9720f41848aba9c930c3c4b34e47883e108400e4e45831207ba721c4b10cde135420d84a68783166c25d83c09c8339041758a4108da2912720c8cf08da234a32dc6210cb5) (ReplayFast.packedGroup 6 0x3ade0438f650249348e092814f02ba011475b8d070126348c7e58d4d1f8e05d40bd823b1a793ade19b8087024a173c2a1814f1d7e050c0228d231d6e33740498eb91da608ec00d81750776073c0318cec9da73b84671817b039d3ae61ee83e11dd93ade6918337010e04942e785430b96053c0a1804500be3adc75c8ecd039e0f741f08f909d9b02542f18cfc9d7305d40bd8fc49d6f017c6918337010e04942e785430b96050c02286130c16024c2af83751d0e3ae40ba800302f608ec7a483dd1d6d3ae62e881cf03b20f7437987ad0bc61c141458d489a77020475c828a9a4704940fd82031f96353a3ecc3dd07c235647438d56866f021c09285cb02b60cdc13d82710bc6350a19bc087024a172c0ad8d2104e6178c68f412582b60494179c2f304fa09fc69042f39a5a09ec6b24125866e053c0ad815d1d7e050c02281251a5a33d46858d651b163ac402f80810daa1eb436382f31a8208ec0c18fbd1a350bce75f8cf500be050c0228eb101021b5c3d786f90dc2021c04182f902f608ac11e8eb5021a044400084a31b020edc1de8f1b050f1bdc6654125866e056c0ae8ebf024a34a46af8cf1050e34f417c82f307be0f8c27dceef1af90bce1438d3d02f63afc678805f0286021c02280810dae1b643d7879f0df21cb411885831afa3a1c1dd8d7506563bf2143cebf19e2017c0a18087008a08ec00d81830776345c6be81f7004a0f7c75b4125866e056c0a1804507ca13ec09287d900be020436c879f0e5a0bcc1438d211a4e31f634f8c7c850f348c14381fb03ee3b4a691c15b02ea3d7411d869f1a7231f62518b3a850f0f940a1804500be020436d87870eba1b543d6870502b6073c2a68c7d0a860f940a180871ab2355c6998d43094608ec11b801b047a0e3c143844d0b7613a263ec69f00be0f9459d8fc9094635223ecc15b07ca3afc0a18ce119ce3394671869f03f608ec3ec81751f91049627d83e51d7e050c030812519c233940bd81fb1f9113ee1f283371d7e050c043804509f6287c6708c7d1dc2338c7a880810b063a1c1dd86d91e5e3dcc6754c7d9d7e050c0228f8504ae329c66f805d004207dc75b46999d9a1b5227dc3e5066e053c0a1804500be020436a87ad0d8e049427d8cf91f7a3e3227dc3e5066e050c022805f01021b643cf872d024a0bcc36d87870eba1b543d686c70da2053c0ad8ebf09f61a64691869f18fa128c69c82371f0a08f47da8cc09a47017c69982371f0a08f47da8cb898fb0cdc0a7814309ce13f463e8d3719070e4c69d4c7d9d7e1a143418f8504ae04f443981211f7a32aa34cc6850d0634846938d1d0d3e128c7c2813d195a048443944fb87ca0cdc0a1804500be020436c879f0e5a049417986db0f0e1d7436b87af0e66056c309860b0cd20dd42b1869918fa3484693869f09460cc41d98add09d2139c613850f0af60bdc178845708aa13ec72f469987ca050c022805f01021b643cf86f50daa1eb4368854d05f608ec11b8f8504ae05d411e81d903ee3ed465542fb9a6634e434f84a3184d0bce043804507420eec00d832b0476347477e8f48824b0f9419b8143008a017c04086db0f0e1c8436c879f0e5a1b5c3d787330df21b8436a87ad0da2053c0ad8087024a3a1c1db83bb077a0cac19d86f705e61a6417d8cbf02423d1a34cc05f1a4632b4013812100d50bee0228efc85e7011467c8efd1a05049602f83e5028619a419a8fcf1a423d746418d590946160c56d822d185a0ec41d982f305f61a640924fcf8d3e0be418f4335866a33fa7e6c58315b50cde0a7815b02ba3afc0498095011a337467f8d071a1633f46548f850dee33ec19acd0505f2160c2518ada839f073c0ec41258b46002c19a83371cbe04940874f7386563dca742c3df07c63e420edc0870b9e172c2a185d11d0a076a7e5c0871ec93f2613e8045012a020436a86d90f5a1e7c38286f5051607642e885b50a863b9a7e3c271010e173c2e585430ba20764742ce8505153f1611d8cfa8f2f1ed43cb85fe9f8708f41154fc194862cec7dfc31b15613ef602281f7004a01327ddc2f906393d0e7a187069ebb05d40bd8f5c9f730f4403a4fb580423ed27dbc5430b9d3ed609080689f67350412b8d1a9f63173c6a94faf808a013a7d6c5551f3235ca7d5c6f71a713ea67b28d2e9f4f09dc1378d429f4b021c1ed83df1aea362c7d1c5550b9d3e862c18d7c9f3f009c0274f9d84fe35027cdcedb0cfe1a042e885e90aaa34dc6a38d5704ee02541454f9988060eda7cbc54306f13e562a181e89f270f947584ee59dca076a7c8cd051d0e340a7c7c7870e413e3667d825719ed3e2e11e82949f13056c1724ed39a223b4c6974f879f0e33d212bc18304ad3e1e17c8d408e630eec6a447238e461cc27c2c259046d3c6678c80809f0734bc17c8d4284af095c11c4f81807a06040e24f638c26182c7b14f7f81060a52369cf430da53df6258841b09aa12a27bdc06104553dae7b580809db31714309860b1db13de608d80b502813dde11d826a9eeb1f0c38ac7b50e29287e75f81018202333407e8a1f19153dce3cf872d06f13dc630b860b05c9287e6798215143d04060628a1f0d0a1a0c7b882ed1ee6040409d8b5d107612440648b169e4b027412f8f249ee7180c305867f0cc62d727b8c0c50c2e1a1430182cd13ad3dbe33e87a30f6a)) (q (ReplayFast.packedGroup 6 0x2040ad819699070114002804e832f1b5c3d787330df21b847708143032e0444087800b19060be46ab8d651d0e0ecc6ac4c838db61e1c3ae8d331a6e33ec69e8d410d3e139c27e8c82832f050c041811d1a12343c0cb8d5719fe3a1c08f81211ab2335465c8583006e0ec41de8074832f0be40cb8add15b63a1c34f8fa09a1f342c6b28eb505f208f40898009045534266998d3d1a03350466cc69f16751cc60a7873099af12dc17c86690b06128c25283ab15e208bc11883af190a1a6c1878ece8e6305743984cd199a209dc13c8d571f463592668cedb1a6634dc7d18cbc999f32f46684197823a340c08f812119ae32fc7928ccf032e344a398c12502a6058c67b8edb0b7a3afc7708143008a056c39882f904ee020466c86d70f5e1b8437c810d00020024115823d1d7e049476d8ee10286011404086d50f5a1b1c0a980831dce0a5267bc0871eca3e4c6ba8fa5066d336608e81251db6058c2de815b0e6209dc17c8ebf1dc2050c02280810dae1b6c3d787870df21c841f28cf71aea362c6838e87023e04846be8cd9198a160c667823d045d33de398827705f2128c18f8eae8e63355c6af8e87094635622decf49094634f20b1cebf024a3b6c7708143008a0f942de816319ea338c39882790101334e000804e99a334cc13c8d6482c7058c2de83e51d7e049476d8ee1028601140ad87071a66359413c80810dae1ebc3998cd11de63562668cebf024a3b6c77085bd028601140b183e51aca34cc13c8081010e0eec384833b1aa91cc62de83e5024a3afc0438eb707761c2419d8ce88e4f0ef41db419782f23f0a0b1cebf024a3b6c77085bd028601141f28cbd01021b543d686e70e623adc6688d39029e33ec680819702c50d4622b8e5e832f0cc436b87af0e661ad436a87ad0e4e1b1c2de81531d7e049476d8ee10106011408e811f1e4a334c6878037004a342403a8d35077a0eb41a880510212065c0074cd187ca1cc475b8ebf024a3b6c77085bd0286011465e80810dae1ebc37c82f919ee08ac11e8cd099ef0f9475f81251db63b842de8143008a32f404086d50f5a1b1c1ba8175000633dc773c1f100a133de309860b0ab207a2668c14f07ca1cc475b82f91d7e049476d8ee10b7a050c02283e5197a020436b87af0dc21b543d686c702a6020c14a81f1042e01440008021004a043467b8cd119553b4e02280810db21e7c39686d70f5e1be436a87ad0d8e009c196837900a2150c0f881e902ea3e2c1154ecf82fe05f42d18e5e9d6f049476d8ebf1d63287c7a88cf49d0b330466584a30767160c1d94d0981063ee20b1c14302c534060928edb19f63afc6718143195e04840b148738d3e128c4394cbd84ee3e72398c5bd07ca3afc0928edb1dc2050c0438045076e0eec1e486f7077a1cc46a08d3504fe1c2404047318b7a3afc0928edb1dc2050c022827701021c246748cbd00423c6c0a78d008e131b643cf872d0daa1eb4363832b00360114013805106f207c47ca45c19f3e33a22dec3e507c60f840ae8d8a87cb3f2c0a9c15307ca056c6a143e5824a054c04383e51dee354c2e58fa31a8e0f6c7cc8d4887cb049476d81531a5e09dc75f8ce505f232047708143010e011433480810dae1ebc37086f90e660f946a38e871a920eac7d18d530b062bc456d8231045e0ebc34d849d094a00240bf817d0b4604342dcc30f1cbd0eae13b82f90016003408983ab04610f9675f81251db63b840a98d2f04ee050c02280810db21e7c39680871a9e0f941bc832b06621cc21f2c0870a8615147d8431f8d3e0c7a0a9c14f02a50a2610985b882a70f94139808702a6172c09285cf0aaa150c1448ebf1db63b840a18d091a06084c2dc83db1f3234122dcc0451e250f96144814f02b633fa0a9c2891d96054c0a78cfe82a7049476d8ecb1a460a2475f8ee1028601142dc83e50102053c36c8cdd19f61e7c17c8abf15721cb42c1815287cb0f7c1f245b9829e342a0a9c3e5010e011434f85bf0b7a054c6828e87077616e468145bd810e01146be8e87077635d42dcc32b06f10f9674283e507c6054c27d43379d0e35f2144c337024a021c2e58ecb0d0a0a242e08edb1a463afc7708143008a1a042de85b919ea35047c38d2b15622ae4134820f0e123af22dccebf024a3b6c7708143008a16e22decebf024a3b6c7708143008a35942dcc5b9041e3af22dcc5b90b7a2d7a2e0c0870b9617046b285d51ac1170614180870b96049476d8ebf0b822ae446c8f5b1f0e078c77345c1847a021c2e581251db63afc0a18083008a17045588abf0b6e33d46a08eb50486332c76787098dee0ea46c045c1810e172c75f81251db63e1c11485d51a7d0a260928087066e172c7658edb05122d8c55d8b5b04523504699869f1d610a260928edb010e0cdc2e58ecb1a463afc0a180451dc20a245b18abb16b617047c38d648d771aec6bc83db1b011c1e0ae8d5e8d971b54040433780961c2402a833704de1744365879f0e0e0a2a759c6f71ab101560228054866f049419b8edb1d63057469e4d2b85f2253219bc125010e0cdc1f283dd07c23ac47d685ce866f174475f81251db63b840a18045066e056c69d8d239f4e09cc699433780961c22092cebf0286021c022815d029e04942e585d1066e348c6708cf91a523acc02f809301021b543d687051d6e347c14582131a55) (ReplayFast.packedGroup 6 0x34745728cbd9e3e34da572c125008a0cc4384c54d06fa11341f584f4850f054c0b18125050e0ca678f86ba850f350476d8d2d06320bcc0a4805f008a020436a87ad0d8e09bc6a981fb008a0144010802519963c3468d426f8daa1eb43638d411db634b47de8fb282c7052402f804507f209bc76d8fa30b9634dc38482870e5a1e7c36c808104e6058a137c12504de0ccc19487319e3e1c2613c8cf71a6d09e61ba83db04f10cce139827b1a3d0ca6092826f07f2052402f804501021b643cf872d0dea0a1c78f8fb7008a349469b8d47047607ec0ba81d8850f04941fc84f5089a01147b4837504f333dc69c426f87f23d920a9c26f050e0ccc7438d7502a61c242e18d5f1b16049413c8edf1a5109e613c83e30651170e384805f0292170a384c08d0e61170e6c582791d0e35d41f1804501021b543d686d10e12353437b83e7063e33120a9c26f050e362c1998e871aea0f8c02f8d3d0b860e946af814902a5170e2e1833384de0a1c6c581250c26182c6be83330116024c04a808d1a0e353466281511abe3e1469e858305f202241f48d750ab2361c2a28ae48f1334a46c586130c1635d42b187278a9a2b92199c2871afa0ccc1d28d5e8653017c092804502a20ca468382d5028a3b121d2c12506490cce13782871b160f7c02f8045029209fc04086d70f5e1b8437c873306663b6c69e858305f2335c118800902190cce13782871b160f7c02f8149008a09fc04086d70f5e1be469483331a7a160c17c817b04610cce1438d2904de362c1ef805f0292011413f8081066635340fd83a50baa361a1f2c5811cbd0e9613f8d3a86671b5c3d786b50daa1eb4368828700be01147c282370476331411e817500420b7e1a88069074a0426084800e850f09bc16f8333050e1c9c0468ecb07c91c9e199826f05be0a1c35b82791f26052c02f804501021b543d686d10f123b2c6a18cbd07c90c7e1218726850f052c02f82f90b8609dc7c9804501021b6c3c387210e120c7c1434d35880a0222143cf9304ee011404086d50f5a1b446a98287197b090c1f387278e4e0d42647c08505351e2616f8709824a1b761f384a181520222199c1250666128434ccedb064a34ca250c69909420b7a35bcecb1ac91a6619982df1d0e09bc7c9814b00be01146a08d1d1a6609f42e186b70dea09f4092832905aa07fc64745bd808a34b46a98d7103f628a2199c2df04de3e4c0a5805f008a170c1998edb0b7a32f404084ef07ce34d438483ba8b8704940458eea866709bc18c82f305be3e4c0a5805f008a020436a87ad0da21a6419984a18476006c24dc3e707750d46010806c86671a7c1378f9300be052c18c82f3008a020436e875f0f121b643cf872d0c160b7c74386130ac6126c25086690b7a31fc68e854d18ce2bac2e182f705e216440228d1706f60ccc1a8469980be350411b823b047a006c0c183b91a360ef41e6802500da332a16fc26f094636047c9814b00be049402286991a7209e476c8ee71ab20ca477980810db21b6c3cf87870dea1c8416f8ec09de7024c0a88d049dcf02240548ef29db309bc2518d810d3234e413c8f930296017c02286130c160fa47738081012634140a88d5905f21a7c5788f4507d235cc76c8d7f0a8a2baa773c26f0946360434c8d3904f2049436c879f0dea3c6c7738d589e371b6c3c387211e3636027a2caf50b6a15645754cc19b02184c3058f448d3309bc2518d811f26052c02f8699012a02346a48f8519813d162b18f3115d53b0613c81251a4e3c6c6ac832905aa3b0278dc27902963f3a773c32905aa3b0416f8d269d8301140ff8ec09d9b0b646934699808a3b6c11d8d27030609f434c426f824a09bc684c3f31d9a172a137c3ed1dce35f4684805f024a172c2f18d4d1d6a361c69e826f028a341c053808884df09bc10980950b9e150c0228f131aea3e8c694817b1e0a073c37a83a90f3e1bec1184f13812a0f6c1444d17808a0de20a9c0451db608ec694818304f6054c68b4efd812a0f842a582889dcf128c0928efd07da172c7668ee69dfb128c09283ed0b963b3477bc12507da172c2f18eb501123bce6a48d390d0a1a0404f8eef998209a475bc2431a553ad63428681046e08ec04481831d69342668481251d6e0c946af4eed8ba20a2a684c3ed024a172c6848ecd9d9a0eda684cd0909460494773c3251ab13ade09286850d020be469e82370476060c1f68eb69d9f0fb4309860b0652173c16f855e9d8b05ec0ff8ec501013b3620480889a13128c09286850d020be468485bd046e08ec0c18eb31ae60fa475bc5cb0112178c75ac09f04d93ace11d801b07e60eea684c2f9024a3424687c0a71e7934261f083750946017c02283ed19ee34e467d8335076e024c01083bd1e3609cc7d44cf787da184c3058edb1e891a6668a8153810207dc0128698824b021c75f8153012a02340928ce5194e1bdc7b28eb699ab172c7d185e31a8d334617c8583157104960a781248e631bdc66243e59abe32e42518eb2866b34f465784a31f55058e2f18d2e824b056c0a98093011a32a437b81251db633ec0b18d0b066a0574683416382a6024c0438ecd0b95054e0928ebf010e058c0a98ceb1d0e3e8c75b4153829e05740a9419787560eca0a9c163024a021c0a9815b19a1054e1f2812502a6058c67b87311d7e3b6c7708143008a))) (q (q (ReplayFast.packedGroup 6 0x13a66188c290b7e308a0b2cd4308aa354a057c125015e0f6425040af82ca0494057814915e20544736814a815f049419280af02ca3b6c02781250942139e1f583ed016209bc22b845515a5115e1f48d5688ab0be434f8adc84df0fb41f48d7881630fa469b40af874a24940b28edb00be011405783ed199e020405883eb1abd02c636b87af0e660fb40b28edb07d6170a057c1651db6013c02f8125008a0fb466780810dae1ebc39980af1a661adc36e892d1ab102be02f804501021b5c3d787330df21b840428165009e19a413782f915b62b74769811302221a7c34e8d710016002405880af190e13bc1158f1b061e165c2c285b9075909be36d87870eba1b5c3d7873302ca3b6c027805f024a19a41378c7f0d3e13a436e8add185a139c22b84551a720bdc17885810af60cc41d684bb1cbd2b4e6ba8d3d1b163a1c17c8fcd1af9170e027805f1b1634f42e18d7d125b0cc41d9487395ba2b5c26e8ad286f72f8c1bd85bf17d1052e0a4814b1abd0596092832502c90776772808082cb0494054816507b202220b2c165015204940ee81091abd077605481250296077404445b98986397a0eec1651a42017c02283e707d20fb46ac8d5705e61adc198854d1e210596027812502ca0f640ee8f65066f3c7c143c3d9024a13c414386ba83bb0f640ee8f931b160f8c1ef8337125907761ec8f6482cb052402f804503ba0fac7b282f301021b643cf872d02a60b7c6b281dd07d6052402f8045024a3d9417980810db21e7c396815305be1b543d686e70d8e13c427b8e6d1e3e340c0b28fbd023a04846898f25197d054e09284f5089a01140a98c7683bb0774492427d824221ca0eec3ed05e607741f4827c83bb013c309860b06ea158c0ee8d291a5a1a7c7968c2683bb052402f804501021b643cf86f5009e16e42a68ad9184e0be418d869f1a7a3c1c0ee45b98292017c02280810dae1ebc39986f90dc2013c3348d8b190e09bc1f38f1b05f20eae0bd83ab15b62b74088811304560eb42bf85850d3a130c05880af0b71334e3d787329957334c0894c8385b20772496c6130c1635d46bc85630d3e309c56e8c2d0b6a0be4618892d1a6d000e02280810daa1eb436380510006073a496c23712130a440444699807601d2274c69f09d109f602786130c1635d46928d790ac61a7c56e8c2d184e0be42da8d371862095c11b828f1a2607dc48442759a5a152c6c7415386ea0ddc1bd832b06620eec7988d80821b32e47c28d32809f04940a9804f011604261f58088809f0e940278153024a042478f8d56809f054c092810d09ea1134084805f008a24b413e86990d6e3b2c1f18d4318f609d40a280810daa1b643d6879f0d8e1cb4027800506ed1a661ba8153024a042402f85cf0d32150c7368d0915e23b3c6a18fa71ac23c4c6ac427d925a0434084815300be011464186b707c60b7c13e872d0f3e1b6404081451d9631ea641c375021a3d3263dce6d19fd2bc60a28edf19fd24b60868925824a128216fc3e306ea049427a844d008a0b7c195833107763cc41bd42df87c60b7a18cc5d115e216ec18c46b5923e24942df892c86333b1c573427d84ea09f468f41098212022c092810d011108c67368cfb1f0a32a2109cd411f0a332a086c3eb02a504260848cbd02a504260a98125021a05fc1178109021a0be41d48ab882ff0dd41ed8ef70d75043608482770292054c02f8125008a020436b87af0dc21be4399817f04260434117cf1f1ae5084e0bf810904ee017c0a4804501021b543d687050632054c1178c7704623e8c2e585cf0d6a351c6bb82131f3531de09283f48d6b0a0466a423182a6049411784f1021209dc02f81491aca05ec1fa82310406102c2e34203808a150c0e781fb0406353a1facf1f1af108c611781251eca1ad46bc422f87ea0fe46bc417f821209dc02f8149008a020436b87af0dc21be43998cab021a017c0a4804501021b643cf872d0daa1eb43638c831a2e15146bf410d85f209dc0a4805f0cd2129424e83ab0b060ebc118822f15e20ef42d1800902f205fc0be823d0d36043408e830f00ce397c63b8c7b1a2b00e403d4cab99563bdc6c04cab821209dc02f8149008a020436c879f0e5a1b5c3d786f90dc2054c1d58caa8213054c0848cbd87e20494194c4f1050f10041db410982a604940b18329050e09fc0a4815300be049402280810db21e7c39681091db634e465e833119570fac16fc125008a32aa084c28704fe05240a98ae502120b7c0a9814900be34546b2c1251e3e349268ac27f008a34540404d3b847208f41424d15824a08dc11e8d1507ea3ad268ac6d50f5a1c1413f8d4703f60a1216fc27f00be052402280810db21e7c37a86d50f5a1b1c1ba82df1a4e3cc46a481fb1e290b7e02f804501020b7c3848d1e995713d422683768e131b543d686c7008a08ec0c18d0d004a081c02842df8662011404086d90f3e1cb409287088213017c022808102a6049412b8f85046e08ec11e817502121ad416f8d728d6b0fd425042df8dae1ebc35a86d50f5a1b4402f80451a2632fc01282de8213017c02280810dae1ebc35a86d50f5a1b44655802519ae349c65683310211335e022854d03ee073a655c6d70f5e1ad436a87ad0da2017c0228d1519560cc40108109821201a2572c27f00be052402280810db21e7c39681251a72) (ReplayFast.packedGroup 6 0x49402780010dba003404582f915b602241f5811308aa3e82089c12500020024045808907d6024c6858d8b07d20fac0278f6d07fa21ca087cd210d6e184c30585631aae1534610400d809e000404a8009012600347788d431aa634bc6a68edb0d3e347c0878eff184d043e0008095001a00246978edb07590036092804f0002023400480930c26182c1098231021a043c76d8d3d0dba12841f484e71a7e15642a282fa801304941f6800101160222000c3a5009e00241d58001001a3e4c6778d5f1d0e0a1a006c00900020f64092800d1f4634240898d5707b63562089c3d90b960494684804f05f23bdc56d83a301121024560400d80020f64092800d021e1f646af8ef91aad043e02780af9ee23f02006c00d001200041ec812507b60f840578d5f06523562057c00107c20f6c057804f05f2043c65e817e821f089c34286811afa1bdc1348cc50486253a006c0af000204940068d471dea0f7478f8d4c801b000405783db07c2352465e8d4c80130004027812500123e4c00683e307be0cdc27d400d8c2e182c35b8d411db6002e1728fc0801300040578125000a34cc0048f4907420f740b18d3c80130f8413c8cbd1a7900161ec8eb480030e940cb80af009e017c09280450296000476d8d2301021b5c3d786e10df21ccc00281530512002435b8d571d0e35642c183b30762002c00683bd021e08b408e823d048632e4088c09f00f100262738d230296017c17c8adb0226044400480ab023a08ac11e8243047e3cec16f84550b0608bc569428982a600140a5805f008a065c05780011db6348c04086d70f5e1ccc36a87ad0da2013c14486b7125a356437b83e7063e32e2144c153000a052c02f8045032e02bc0008edb1a46020436c879f0e5a1b5c3d787330df21b84027812505f22b6c56e81130222002c00480ab023a08ac11e8243047e0a2416f84550b7e170c1be844d09e90b7e66d8ccb1a3600f413f4289809e0be456e805f010a0fac1f385c31d0a1a7c0398cdb007a346a0a9c0050296017c0228197015e000476d8d2301021b543d68705009e3504691820f166a2cec2db828a800b052c02f8045032e02bc0008edb1a46020436b87af0df21b84002815307da173c7d185431aae0a246b04153809e017c09282f902260024115824307da34242e780891dee150c04f8cc91f463c4c65f40059db60fb42e78fa30a8634dc1448d3e8003052c0cb804f00be011416f82f301021b5436b87ad0f5e1b1c37086f90e66054c00280011aae1adc7438d5907660cbc1c88d548003013c11384e705e6052c02f82f915b6044c004822b04863cec0008f411a5900060a5805f009e0be40898001008a07ec026400582a6052c02f804505be0bcc04086d50f5a1b1c0cb80050eb90eb6309860b0ab500160a982df015e013c33f8681000a34b46b283ad1a5100160a9814b00be011416f82f301021b543d68705032e02bc027867f0d0207ec2c284e9000a16e461685b50bd230c22dcc5bb051500160cb81fb00be011404086d50f5a1b1c0028eae8b0b054c16f804f1a823d241d08ae519b22b4a274c0810daa1eb438281cf02ea34ea0a9c14b00be011416f82f301021b643cf86f50dae1ebc37c86e10daa1eb4363819706ea054c27482f91a421adc0fd854d1e0913a630586130ac602bc027805f15b62b74089811115b20024055811d0b7e08ac66d85bd047a090c01f8ccb04ff027c03941538c160b7c30983750ac60bcc0a58197009e017c02281531a4234cc35b81fb0a9a30840e78c2702ea16dc11c823d1d75054e16f814b00be01141798081032e054c3848d1c82a70b7c0a5805f008a0bcc04086d50f5a1c140cb81fb04fe3bb4305861306ea158c02781530a9a2bc4274415380be011404086d90f3e1cb40cb81531b163bf46c7427f85be182c30983750ac6052c02f804505e6020436b87af0e66065c1f583e70b0a09fc11b45859a82170c2a682fa85bf052c0cb80af00be011416f85851f4e020436a87ad0d8e16e43aecd571a4207ec1c88a291aa916e602f804501021b5c3d786f90dc20fb40cb80af009e0be4089811100120474115823d048608fc2dc8203808a020436a87ad0e0a07ec1018f588b0b0fb405781250b0a3ad4699458582960fb40cb80af04e616120a5c149028a31ec0a545b9995a3c9c68643ab85f22ac216fc37507da3d3213fc23d17d1065e1d280af009e017c0228d4302920eac6a9827f01021b5c3d786e10df21ccc16f8d471dea16e476d81971a5d16e61f48d431aa6013c33f868117c635341d6c69f0bd230b4309860b186216d42ad8c2685bf02bc6a1814900be01141d58d5304fe020436c879f0e5a013c1d68d530eba0fac16f43ab815e350c0a483ab075b3b6c1d643ab815e0fb46a181491902013c02f8125008a19a41998d1f01021b5c3d786e10df21ccc2dc8d471dea3ad45f18d2f1f060eac6a645b9815e350c0a4837519ee0eb62dc8d2e800b014402f804501021b5c3d787330dc2013c00f8005000200841d6810f17d2332c1de811d047a01ea5f4c05f008a07ec75e4be3824a3be22c2c585024a3ad2578cf1d18411d761ba860b0c26158c6a18d1f1aa6353434ec69f0a9a309a2dcc05f008a02bc7d380810dae1ebc37086d50f5a1b1c113804f1f0632aa2c2c05f008a020436a87ad0e0a34740fd8f5f0005)) (q (ReplayFast.packedGroup 6 0x53c002c00902f608ec0c181750c26182c00280870b9e0764109800119223cdc0f980471f8d076600086130c16084c64a40058d021a1411b823b030609b411e80050666052402f822b03b200046488f3703e6011c75e422b800232540ecc0991e7905ee00481d90456349c0a78d3902f6011c6a48d05012e3f1c0fe8d7e845707640a781d902ba01b2109c3950abd080e75b8cac80db01b405841d98c2e182c0ec8d3905f20b947668a32803f184c30583950816007a0fdcab1157e1a0c33f8d7d09c213645578f671565077669c8d490d0a1a0477741d983b203fc73680011cde02ba0ecc3ed03b2347417c8ab915620e9c2518aab1a52100427841d98012011c03683ed09e2076417c81dd015d07661f684f109ee0ccc6978cfb012e02bc0ec81dd95720e9c2008aaa83b3052402f810b02ce1ba43c386db0e6202020bfc0470d0a1a0c3408269027a052c0bf81d905f22ac4341868115720e9c555839907ad07660008eb7191105fe17c8cfd196a0484410414b8292017c6978caf19f604840488167107620cc37483a91ed501b602380090666052402f814302960be40b280af0946341c04b8ab90752020436d87870e4201b20b2c00b1a99052e0328335015d050e34286830d0209a409e814305f2052c55884a31d6e33120a5ccfd196a353409084a31049050e6578cfb1a7a04842518832821f00046498e6f075504361758abc8163002c694406d85b23eea00fc55f0b8d00260048143003e339c6768ce100c6011c13d804f1d6233d412b8f85046e0f7c66f8ca7047a00a4058806d011e053c66e40b18002322c1df839919d1007e058807f003d02c600f80011e42013c00f8009029e05741ca80010d0a1a0c6518e6f193e323422a8c931f0a04f413e8c88803f002400f8d591a42021c7a686b71aae153430586130ac61a14341814f0e0e33fc251810f0b0634cc0868f85024204f4437401f8012007c0438f4d1b023cc430586130ac61a14341814f02ba35f434f8cc1184e0be40858d39110e3e1409e401f8c1600240438f4d0c26158c30b815d05ca3f042518d2905b2052a004c1630162000464b80090476044c00f40b18162058e05483e90111052e33484a3094a12746c58c850a8e2a5c51b8a9d0b0215ec092c2f705e21a6c72f40b18162044e05481088163013c004823b003e182c3098563000232446518c9b1cde1a7464f401f802e185c305861505ca007c07c406d9e3201b203fc001072a325a03ec2f705e2129424e869b00a316042bd8e5e801300240278eb100fe014403e408b8b060c64576407f8012013c1f583e900fe35646be8d8105f21a7c660407f80fe357c6c582f90b061e2203fc60b0c26158c25184e700fe043c2c186b680ff0be422a827515b101f600086130c16324464b8c9d19460be42c18adb1cde3c7c2b18727193501460508088803f040c232400b894602ba004c00919c6002c250400d81fa04ea005cd410c26182c05883eb07d2052c69e856305f500260008c930142022469c8ce31a66185c30583f91a7a128c00540039ec61722000c3a50002000c7aa400787b20f6c7d18d56800700340008125003e000c76d81531a12001c0a3800907e213c475f850519b9001e7438001024a01440038cea80a300040228ebf19ca3b8467a809507c6020436a87ad0d8e0f9c1dd833b0b81000e00f8e87001a00040928045000601f403f800907e213d41dd844d06560cec75f8ce919ca33ac670802703f6022c0284003803e3a1c00080031d7e33aa001c00d003e049400180078236006424d40038666044c1d08001008a33d46728ce11e5e0f8c04a81fb00061acc00381d882273a1c0008125008a0fcc75983bb00320cec08d8ce919ca33ac6708ce3004e02540fd80510d8e1eb437981131e09007e0bf81dd02ca05fc00682f31d7e00040928cf502c633946768ceb19c2018c1ef801f1e3e002200fc095008a020436a87ad0d8e07ec04a8001003e02cc7998ccc803f00040228fbd009a337c00f80270306007419c8ce882cb05fc0b281dd9db63afc0b141979a9234bc2c18d5282cb05fc00682f31d7e0dd435d800119ea33b467081650a9a018c0008ce503f6025402282d903b905fe000812507da05fc1018fa319d6045c08d8089016a065a101c17f07da00340928203022e046c05a81250112065e3428683032d080e1998001024a33b46758ce11df200040928eb519c605ec0318ce5012a00246788eb9040505fe1f681250d0a1a0c0bf8117023602d40448197814e027c0a0417f87da00340008ce519da09cc03185cf0a8633cc7898165828e00247368cdc82a73e9c6918d2e801b000450f8125009e054c67386b702360064006858309363562006c00d02a7054c492416380023ac20a9c153009e3b6c75f8001143e049467a86dd1ea1054e00083eb143e04940a9826f02c6046c00b823b0162160c36e83e91ae5058e1f48cea82a7049436e80010012013c1798ebf07b2000450f8cf519c233b47a8806304ae3e1411d8cdf194e05d40468cd6829735042a68d1c8227152c679408b86ee1ca4363404f87da3d92006c001024a339c6998efb023500260a68ebf19e100067658001012a024c0278009001a022c77881651a99022e0068125009e0024309860b0dba022c35b84a11ab20fa422b85831ac215642a28c208117) (ReplayFast.packedGroup 6 0x4650401f8f261c02005c1390d2a04da004c4830c92197a002cebf0009001e00c8372800b001476d800719da3ac40048ceb07b60cc4005801f000203fc645401f99ca0024675804919ce3b6c67182770002322c7708cdd028e025c00f81f104323d5c75e401f9db63b846738cdd028e0024675804919c609dc672809701021b643cf872d003e06047cb81e8803f339476d8ce30d0a1a0466f8265047e225c1048cf28017001c0028edb009e3ac2003c00b000e000407f8c968017001c07f800b05f2001c55880011cf100360a780888017001400380011db603fc6494007800a3b6c770800b001a356469980070d6e160c35b8d430002325c309860b0cfe1a041ca85e91ac215646ab85d51e71001e6a18cff012e051476d81530012001c6ab80490662020436c879f0e5a0fb47cb85ce801b19fc00580051db61a040068d3905f22afc55c81fb003e36042db85e91575007e1fc807d0b950036002805f072a0014005805f003e014417c80311db6054c35d803500b6017c17c803101463b6c34286830c26182c340861507320d242ac808f04ca0034771408f830207ac045c0ef003900d617c81491db63b84309860b0286022c0f882190ab21f5401a808e81170fac3428edb0d0209a417c86030c26182c1cc807d0ab214e403f808b011f1a1434082691aa63cd4695407f83020722028cedb02a635041ca8edb1a5e33ec63e8d3d07d6025c1ef81491dc234dc02480810daa1eb4373807f0162014203fc3df1dc205246978cfb012e012404086d90f3e1cb41988c7d1a7a1a14341813d195e052c09084f71076210427685bf089a0df201ac0350b060c6200fc0050016017c1f685cb00fa007a01ac03500fe33f40488ca880ff025c0478cb4806b020436a87ad0da200d467e8d11196a0484014824700d100d679a8eba80631a0c3408031005e1cbc01a8ca507ae209441483a7104501f62058050803f0fb42e580a31db6050c032808901e63f0419a82f9003e2ae202fcedb0002324c08782f9032e0fe455c8ab10b96007e1d384031555002e005815d0225002e0028edb1dc2000430586150016325c6ac8d331abe0f74251804f0d6e160c3ed807f1aae24b439a879f0e5a040c6ad846508a60dea005c0051db6002c6be8d3905f2013c6c0869f157d002e0028edb009e007c0058d3c803f128c680800b85f201f2004c3f71f4500160048e6d000a338467386170c1633c400f8cf50d3e0b94005401f99e200046458ce119ce185c30583ed05ca02bc16c8a5109b2007c5224009800a33840238ced00c60024673833319ca040466e8147012e042408e8eb119ea0f7c04086d50f5a1c1402f8ebd051608f42da823902ea073a08ec09719ce33840238101023a0f6c1d48ceb1f82017c16a81db1e3d0476031811d0ba201b208ec097028e011c04086d50f5a1c1402f828a821300240028ce519ba025c673814719c2011c6768063066633c475c80810db21e7c37a8f4f05b2075a036c3ed0b95017e0fe8cf2800b00146ac805f1cda357c30584a30002325c301867f073a356c3318d610cb22ce202fc0050012356402f86b71a86184c305867f0d0217a42ad8ee91ac1017e6a18cff012e05146908271008e000464b81f900be01b46af405f80be0f742518ebd15622cd411e8229046e34ca036c3f9003e01460ae84f0800b0144736800480170b645284005800a185c305800b1b0235f434f82e51d9a2942005c0050c2e182c101800b1a52321417282d9023901460028009066601b40288d271a9234140238097021205746be405180da0574028411d9f8212742528669024a3d6a028c00900a2059203ecab11572128c2c18d8a80db002400283330292017c000806d193a349c6a48d811a0a011c04b807d021235f40bd806507d613c405886e90f0e1b6c7a580808213000464e8d051b02052402f8f930d3e020459d8abf0daa042c3d686e702ce13f41ce8d7a80fb000464e8d3903ba0be404c810903f501b6004800500da05fc028817b023a3c7c03e41258b0215ec519812514a101f66858c7919f2184c30586690ac6340c2a68b33156e2d6403e8b52823b0ccc0a4805f0002025c08e8d2d19223cfc1f584f101621ba43c386db01023c7c784411d812e052402f8047023a0f7c04086d50f5a1b9c0ec83eb016213c20ecc14900be025c02383df01021b643cf872d00020fac27a844d1e3e3c0464d411d808e025c0a4805f0002328c1f584f101621ba43c386db01020f6c1fa40b189ee02640178167023a100403a4051801200140f981d90162080c057814900be025c023833307be020436c879f0e5a002c1ca849d094a32141ef80470c26182c33485631aea0cc42a6837d156e2d645a9863d05ee0bc402842038016362a0f9c001194639bc66c8c9e83b3002c683417f8666000464a8d1f1aa6002c6a6817b03b20e546a3854d1e063c2c0bf41d982ea05dc11c825b1a2105fe0238c8282f71a143408ed5046d01b6002806d032e05ec04c810882f70024002868502f61a0c3408269027a0764101806d00120ccc1f584f109ee05fa0ecc6850d0209a419986691a8231fc68e8cfb195e011c090814b10661fb44108841107612c42528597060e0bdc34d83e4832f00046518cd1192505ee0cb8f831571001600486850d0205ec11b823b030609b4002809b1e7a)))) (q (q (q (ReplayFast.packedGroup 6 0x164c17d479d8a2604e23c8c62f0f21158628583188abb1584306855c8f3718cc1d147998b4a044a3cac4b108751e4e20a83368d470c543514791862639923c4c5ad037e17462e8805e8f0f144c2af4785802a006c72380ae8f0706340f3445f817e117c07c477f83ae09d41f0475784ea1d5a3bec7a30ed60c623bdc6350cb5099e133839e8ef3123475547758a1a0c623b7c59109b21dbc2fc85f107c23b0c1d1476f89b2164435387588edb18cc32d442f8bf210bc1d8475f861e1d7a3b3c6930d2204f409d803700ed1d9628981128ebf168c03383c783ae096c1e345ff8b3216dc28685ff07c11d7615580d702491d6625884d9077d1d3e2da850f07c11d2e1ab83690039001e00880068e8b00ec03d473b85be1e3a39cc34b015d1cde02d82248e6b1d2422c473389721894151831b03211c262ca87088e63142c3118e5e8927124c748447f88fe170a397c1970e5b09f419b4727874e390a392c48f02391c8602d8485070e0e7a387c2310e1d1c7626284750b091c6628682fa8e230e9c1df470b882e0e92384c50d04520e9c1f8470783ae1b042ec470584ea1c62381c79103ad1c060eb823106311bf6114850f0a611bee13a83e48df3143c2cb82290a6314c41f246f58f7e0cd20c8c671060e0642379c67103211b4e6ee8de70242371a1a8c0211f5e1b4c1a846c38d860e92378c2f70f8914e629c81ce8ddf171c19b46ed8c42196c3d186e98ed6076c2f982fa83d306240f446e78cd6165c2df81db0f861b720c8c5970452076438982fc831f063c0c8861e8dcb179418a807483ef02a4208417783ee05dc0d046e381be01f2370c09d04b201da36ec63b06691b6e36d8dab03fe380236dc21103f2083c6d046d98b321a7a36bc50d07611b562ed86d18d821ea22aac55503dd0ebe2c183ae80d31b4c03446cb8512077235ec0c102351aee020801c8d73193c30f46b3810a172a1f1c3e30a8a0de205dc155017603e2358c2a706260202353c2870f921d5c13a85b707c217bc1d146a5813a01da351c4cf00e20502350ce4d0745125e24b81468d3f142c17d469d882a11a41d2469b8aa208ac3b4467d85121f22334c4970992141a333c0db0101199607180808cc7131404b46618c96197e3548050816b02d408a46158b6e0cd2305c0970c32044a301c09f082117fe18c85e785be1e0a2f2c09f00ed174630d81008b8f09f40ee45c38c923a42280c4b10a01170639f876b063217e419b45bd837e04922dcc3650b1b1074057458b86ca02c22c4c05b0209161e0eb827507e1161620e811c8af70a9c09b454d8912025a2a5c36b0201151e13c81dc8a831d8427f453f86ca3a2229ec517003914ee26c83d88a731d041d245358b360f0a299c5170a2a0072298c22f03b10fd623783a5018a05040af850280c7018c030859107e90e76259839c8a5f03a4092452d81ba0472097c15f025d13ee0ec82a10e260c0227acf6f0cb513a6150830089cf03a403e439d882e0e72256c02f00e912ae0aa80bb022912a62d783d6894f051c0b9445d81f2117408244a5838e0c4c0e381c905520202251c3450686187a24ec31300bd11e61f685cc88af18340284455854e017a225c1870581056e0ad808880d71b4c03544498bc60a62168c5e70bca1a5a116c08d00423eba0d1c179045a0b440d143d388ee107475542e1816603e216ec2e105ba187a09ac09f026a0f4c03a426787d20e3a131c2670d26098a099c13300e5111e73f83b0817b005c05e808103990cf619f833d0c3d11163548e7685a30b4437d444383ba0a2427f443d8dfa3e3c18e443b8cd63caa21cc0df1ce510de3148e7c886b029414d435180ba0d42204c6711ea501363358e9a808b01140264053808a014a1fac66d0b150fc6336858c87cb19b42c443e18cda161a1ecc66f09550efe33784a68767188c29843b18c4614ca116c06104590de6024837880d3017403443af80c60eba1bbc04906ed01ae02e806a8583189c16043ad8c4a10e21d5c62508790ea6312843a874b189421b43a38cd61a8217ec67105f90e7633784ac86fb19bc254437b8cde394a180c67106010bfe33882fe866f189421a43358cd61a8a199c66b0d4d0ca6724883c863f188c29a43198c4614b217dc6230a5d0026314800885ef1e9c3cc42f38f4e1de2178c7a70e950b7e3d3876c83b71ed40ed42d38f6a1cda168c79f0ddd0b3e3d686ca82cb1eb40b242cd8e4a1c72165c7250e210a96392870285171c9437242898ece1d92143c7670eb109f63b3874484f71d9c39d42798ece1b8a13ac7930f0909be3c9877a84b71e4c39c42318f261dba0bdc7c102f508be3e0877e84571f043ba42138ebe1df2104c75f0de105d63c3817484071e1c3a741fd8f0e1ba20fdc7af0dd907ce3de867c83bb1eec33e41db8f6619f20ecc7b10cf9075e3dc867c839f1edc33e41978f3a17fa0bfc79b0bfd05ee3ca85fe82eb1c2c152400f8d7a003a0b3c6b9001d0596358800e82a719bc7be414b8cd61a920a4c64908f1051e3148666828718a473d41398c5614ea09bc62f059d049631782d0823b18b422241138c5614e2087c62b0a810426315853c820318ac29f40b18c5a112a057c62d088d025e3168442811f18b422440818c5e0b3203ec62f05a5017e31782ca80a318a4330404f8c52199201ac6471d3d00060008c948063) (ReplayFast.packedGroup 6 0x16742cc89909dbf315c2d089a09db318d427a4ed58616259243fc5a5021d1fce43f85a10fe53b4e20d83be9d9f0c2c4b14ecd8616257a5efc4d917bd3b2e74785fb05811fde18587f69d8f0c2c4b44ec5806e02740394ec189c213645f84ebd93ca12d450448039006201425b8a08900712c425e88029d773ae457f84b5165d3ae625884bb15f93ade72e865a9d6b20cc258883489eb188427a4beb89c22faa759c4b7097a2cba752cea516893ac628b81a902713abe2d28764972718cc31a8b928fdf164c2cb87ee9aff164c6bf4ea5897a20fa74fce9f10a212ec43e4e9f898612f45c04b7d96fa12ec25e88489d373a6c57f84c310693a6e25d84bd10592df65be84c310e935662df8d591d861b723b1c7630ed93a1e6ac8ec31b553a162d081da9cfb1dd4396c72d0ee139ee20b8e79882a2f9a6a9cd530ff535ce1868d729ae313046b84e738a42397a737c5a112c939b625984b9182539962cf834f0ddd33c66788b649ca712cc25c8b2e9c93077472f827d056e0e926d5c5bf0c760e8a6c7c4170ddd362e1a785c09b0f12cc25f84b916f1306625984b9183136062378a849aff165c4b046018c0218142ac4d7d87ce0eda6bdc5fd0581348669087709af313741d14d778972205229ec10f02720dbc29e4d758c923a7a377c6250ddd35ce18587ec9ae312e441a4d6585260222694c64d070e11922c3cd2913b90f161a785950c4a07740e7858704f60b7c1e28247110d35860eb82751ab1357e32580509ab711ac2378bea9a8f164c6a34d598a1e16fc1f04d578b2e165449a4d5581520a526a9c30f1265353e18589589a9b0b7c4434d49853e0b025c3cb870b42167c4b94b879322168c5c34d478b2e16544b842539cb2094a6a1cb11097a20ba42bcd431a8e210c25d88569a8f12f42618b689a8712fc25c84c1108d350601c80749a7b21cc69e4d3f90c2130c5b94d3d95f2130c4174d3b963633b667689ca9a731c3c1604d378b2a34ce2c98b009a5f0bb44694c8b9916275a696c56f13a934ae14781b504c934a62df89d49a4f16542c98b8a9a4b027c03a4d238b2a164c4244d2184fa0eaa68fc637165934761748a509a3726b417588a09a2f0894689c4ad04d9344617688ca9a1b1d2c08945c78b8e0eaa685c64d0ab13426336850d0b26341e73f82fa8eff19b428685930efd0f2626583c907ce025c20f83ba9a0b14240894d0385d20bb44604d0185be1b5a67fc63d09c210ea67ec67d09fd322664489d697bf13745ef4cfb8c42188c50e4cf98b6a2c5267bc305156133d61828abc99e70bb44684cf185da237a677c015039533b61748a3e99d70ba45214ce987560cdc15e842e99cf03143514ce58b6e1762671c0a702d602221fac4cf0f461eac39f828907e931e663c8c8499c307d42a84cdf9d920eca66ec3a919b709f43b84cd98c9e0b92666cccd13b5335e2b5877a99ab1864306846499a30d843b24ccf8696044a666c30d107d332e28585650b321c02664c1b5021d331631d85bb074532b66568bd29983016c1cf4cbf83de088265ec6470ab132e65ad85bb16a532d61868832995f0c3441e4cad8b762f2a655c30d108130fe2db85bf187d32a62db85bf17992e7e26c84dd173d329e2db85bf14411d6620b8758994b13845f64ca3988e13646154ca185d6236264fc46f075513a618284e897a316d45e84c9d84fa1eac3b64c9b85d2202a64bc36f0382040264ac6210c4a27ea649c5bb0db9289e2368a26992319ac0ed87a30ed932362f382fa99172d7417688d899130c3441d4c878f46196a642c9c306121fea641c9cb061a20ba640cb4f18ff0ba4523481d85d2207263ec31b08123dd419a4c7b8b22164c5e345878cda164c2c344fb860a13ea2c3c50d0b0d13ee33884fa98f30c14186882094570ba45254a278b7613743624a1f88de11a45024a1b8cd619b45154a19943e28642c88a1a943f16642c98a268ebf130c3af445d82ba117205ec0b301791a6e2b2869a8f4f18ec3d348878b26287a3e0c637110d1dbe18487c08e9f16dc3b746a78b221a9a334c1710cd105de01281768a7712c429d4437828e10da2a6c4c50a991b5e2c986d68dcb16443a746678626199a36cc5650db11a7625c869c82b3027c37240c382b2030a23fc6ab08fd04d601b813498ef075c12d83c29843126473b4be98c7a0e8a5f1c477012d2bc63c0878d0bb52b962b4819b0b421a7a130c09d04c104ce04d813295b706040f54ad98b320c6210bc2171c9d2b4e1708104946f2ab4184882e94530c244184873896621ca50fc34f0dad24b631284c115de268c5cb8c590ce20d3c3af4925924a24b42cd8599170d24b64928c570b3e2e52492c5910b2a164c5c4488788d6105422d4873898212fc422486f861a0c3c49d4829898a0472412c6410c6e18f463648238b321b6417d850d17191f6e04e825f05311f6632785130ab11f56050829a8f932f3c1a78b9080d3008403447c58e76176a256c09909591f0625b8ea48f7b146c00e46c58c661b141d14069811a01a402240c38186046a3ddc09300891e26188878885c715742ac82e30c9a03e23dcca41148a11a451f47b7830207ba34dc50b0db216ec34d47b58b3e0c623d9c4cb011d1ec62598417066d1b2e365850284c3098414a47af899a16123d6c619011d1e9e2dd854e8e1712cc385479f8a1a)) (q (ReplayFast.packedGroup 6 0x13645224e799f9e39e45da5027860e2afa80cce6720224062812c64f201e187a37cc5bf0df1408e19c9010a0434034458501f939a407617688ce9e6f3cdc4e54c199c3637e411f8e12976f2edc60c501b98e608a457b501981a6020280bc1390c36017a80ac1390c36145428b81252027034c00e501185520aac00e500f855a0abc00e500d8636231a805c3a30c762d5a5f3cabd0636293a5d0c4dd17cd2e7e5cf8ba0a0131d7409282a90039401e52585bf1491161e2c389d6a00b2bbc2df8ae8a00734bc4e85001897212ec5ba4cf199e2277245dc8b909b222ea7ffc4cd1c8e007406a811c9ffb050409f816b02353fee06d807c9757187417244fb8c4e13ea5d0cba109c22eaa6cdcaad063628fa36dcb3909b22d1205cc6db042a08441008d9a816f02dc05c861e94f318cc53c44a9899e12a27fcca3d06362aaa7fbc2ed11b534be6978b449e7718d46004f399a363cec4ed4d1b9e72346a5cac30b17293fd620b84b31ee1347e3b68d1f0cb53fce319863718153fc62708f1287e3089c1f84ed59daa275a7f7c63b17fd0fc61d083f09fdb020c1934feb933a067c5114fe9833e067444e43e18a1a0f827f3c4b3097e29527f2c38708fa0e7a7f1ca2b13ad3f86327855a9fbf19ac3368bd69fbb3ec402f4fdb89662cd27c7c4171f1d1b562db86d50ed93f6653c8b649faf269c0cf8a2c9ee33dc40ec4fd58c7a1d341d14a798c7a18fc53c44938c8e124a0bac64b0925059e0ba816689271aac2494fd39d921b627e8c6d916ad3f3e20b841b175109062b285b504813f36266811c974711b45d14c7f98fe274a53ec4b314f93f2e06e87249f9301dc09e4fc789622ce27e2c64d0c3e1ef628c87bc9f87146c0f0855e9df30d2c77c4fc186b2023a3a6c74d08b133ae2db8cea9f7b11b44e64fbb80b6088239ac7350f413ee6233834b01613ede2c98e5c9f6b11dc2c24fb386963c1a7d8c1a7036e00727d7c64f03c614641c0855e9a3b34744ee4d21869e34844434fad8b42164c4d14fa788062c22684cec90d3d33ae2b882408e3333ac4e74245869e221c66d87b084831684311824103b60764684878d045e176c11f8f9e848309043c6876b0f021c641228f9e921b159c2ba890c9a8f188c3368d469cbb196c72e87189ebf1dac39f87191f4e0e920cbc645053e065a1e2c66d0789306660c8bc29d9b3b344e84c3f987e3d7c6264fab853e191417b4bb7897212c45db4fa992ae0c2c4e443c5874e0f127d3c0c5032a0492646c5f106f5092e0ca805e848314342ed8241049632347cf44838c92120a4c8c9910b22165c2c989929f4b0d2c1d84fa38932013a788cf1113b92f9626c84dd17c93e8606e849102393bf626c8efc9f3f14341f24f9d861625827cdc60f009d3e663368e7f0ee93e5e325804e976712e42588bb2975b12e42588bac9f2b19bc3368c28983719bc3368c1a8df7075c28686fa9f2707542a84d4d86be3c1a69ac3fb1a691d5e3ab83e09a8f35340e74b879a8e2e1a7c8c6231a113e3e20a8b1e9f1b0d3c73e4f8b86961e627c3c5910b2e259a7c2c0a905313e0e175893e9efb021c2084f69850623323b0c7611ed13dd60dc81089ee71d047b683a49ee31d441be4f6f81ca070c0924f6d818a02027b5c7550e821ec27b4c4dd09fd3d9e7a6803b027d3d961d386e49ec70da4084478b8aa208ac3c54f5f8b6a310a241c483009d3d7625d84b913bd3d6e0ed87c307453d661748a9e99af19b40ed46d19dee1b4466b4f578f5209bc2a84f558a26361a7a9cf0d16353d4628981089b0f0e1c6854d578b4a1e724f4cd8716d11d0e12d874292fb27a42d1859512f927a65b7859712d924de6ab89e9126d3d3e20b837a9e9b04ec09f809b00ed395620b8e54982719bc3368c1296d32da425d84b116cd2da65b484b5175526262f886ee8d7318ac28986b892df26242ca859712dd26265bf85a313113d2e0dd810e9e930d6c0804ec79d8e276a7a3c517035204027a2c63f06693d0625c84b3182d3cfe79c8f3b949e0b9c46e4f3985da0ba44584f3785da233264fc4b9193d3cd62588bb49e6718cc31c863515393cc628785b507c93cbe2e5855893ff27fc50784d5140d27fe26e84d913fd3cb62db86c493d3168c4f44f2b897612c44f14f278c7218dc5204f218cde19b46154f1f8cde19b459a4f1d897612c452a4f1b89360f5a78cc1bb02113c5625d84429e2716dc3cd49a9874e1d3a4d2c9a50b2e16444d44be3883a2f8a788c30b12d525ce4b985950b2e16444ba4f0d86ca3c1a770cee10b2e16444d34f0b9e1616542cb89769e17268c2d18b969e1313742368cfd0f353c1e26680dd1e0b123c0584f038c9e078c289855a9dff3bfc780c5950b2e255a77fc9650b462c1277ec4dd163d3a1e1d38e8697d313845f44efb8c9612440274ef98826025a77bc5bb0ad6176277acb4505d22912779c3651d5d33462d58cd09de30ba44a44eef8b563bb61b581129dd7137423686c49dd329f425a8a56890f121c0a14ee78932050a772c649009d363e3378d8e98ef019c63b4ee396b616744b24ee198de16744d149a598e216744d24bb1897212c45d84b95833e3a024d0c50b0db21da41188e4d04561ea466287a708a6335a4b9c973172a168c4d04edf897a12ec42643b986760ee2350c63b0b76137435049738b3616744b949919dbe) (ReplayFast.packedGroup 6 0x24fc4a6831b12d5437e86f81eca1c72f9c5b250e1963a2d1c2378b64a1bf1edc11250dd88de274423780c91069436e58d883f0192276a86cc95912be11bc4b450d786160c144a643e3865a0f8a86ac7c918a524261478f3901e624221a8c08d06a1434e1ff8ce2a1a300fc076490987fe24226f6cbff0aea23f26cad0d11bda08546ca50d1841608346d050cf82da141a866c4b9097a1f825b6c4c109862db2865c391022543261b090b4a0e30d8483842b7882a0ada863c41508d60e92862c3651ea1430e1b28be2a1831314244858aa17f1654377475786962f8a1dfc3a70b2a1d5c1df477f8c461dfa85ec6110c36156285dc1e3044542e624c8f96a16f16cc37d453d8b5614f2376c60d0c221bb27d2c4130bf23e947a150b58b56044a859c1b11f3d1eb6265836b0f5a152a858c66d0b2a130c0ed4eb79d6e1aaa43ec861097221f275ac4bd09722162759ceb31d6942be135809d00e942b618881b104c942ae18784bd03b542a62428588a14f0d3c35550a583a2086a80ed01d1655428e1748a409d933b2418c50a1873e1a6604f83d10d31427e1c88d6ca13b1664380c50b0e01426e0b684eb0a0d3e662c98f98a1332f1c2b38bcca12f167c1e3509587fe103c849c0f50111424631f866b06360c2437a4f298c2a3ca43cf4f938c863e4a847c5b50bb135ce1408d72a11b066c3cf424f860e093a2e0c5c1190d422e01b807aa1130aa402f50878b5a06fc3ce5085836a420e2d68138a103132c1b58096a0ff258c5a98229156d41f626c879a9d1718dc26a8e8a8e9b18f43a6870ca0f7105431e814b09ba11a43a640998d221a54134402f805e02621ddc3bb0676001283cc71d098a11d401f8096a0ef0c6c15182fc8e23106c38850758b6e0f92839c3f90b9541c62d5810e879b0f3401b85e49e8713340474e8d8aca16ec31d8e8c9757183c5d54e0196b22adc18d8a489bd33804108820d040237a2700cf4303ea08147004f439bea07e46f64c8d83c608721d1c4d91c9a1d4464683a29243132c058491f8c4a13040ed43db803203e2142c3db050a246449585651241244e48c88ab033e22720ccc199033628721edc3db123e245c2b58912923f159c2b8891e87b715bc2ba857718a10a161428c5d0ada314a142c5690ae631a2103c025040d01160228f430509081e103804486630cc41ed8378a0df02fc07c506d85460bfa7bdc033039607142d681129cd70b9c4e843ef82ba39aa12ccf2504b2064a0c4c18903cd0e3e1f78341071d3d5e51e82e913913c3e071807c9d2b0e140ad450189aa14024d0c40f01111d6e02081cc88af06e43ad805f0d261a3422b81388eb7184430d80510d1204e238fd011003a033c04046f18372144c376c05f0d2604e236ac41508d632741d246bf8c461bb42f785ed1a0d1ac6071848f015d0cfe2d281b91d6239a409c8137067e00fc067801c89f303a435844e58de21c3218ec69b05b20c7224fc56b134110f634a811c87bb09bc3e343778372115218ecc931e521b62177ce450439074e18481da829b143c2db86330cda188417586bf0daa1854789814d1eae176c3c6878f0f020bcc37283e50a9e154413b845303a60bbc114831d06ee1c7a177c277029a3a543cb849f07ba076c177843c87bb114c1ee84f909ca1d6c1bbcf0f06ed3d5e31985b70a1e07e42a882f30f1e3bda74ac2f502fa10f621e8f7a8dab143c2db86330daa196c0fc8f569ae7143411882751ae60bea301c3cd0c051d0e74a837c8df7188c37d43c1897e11a41e087430f2523a62cd88e88e4731642cf8b96801f1c8c007437787b60cc41bb452d899a14b2835c4bb09fd41a608581529f9713347e5506785420c1417f506586ca1e62831ce7f0f69418626083aaa0bf0a740bd46c38d86196a6b9cd73032a089c132505d8e7e1e4a82dc3650ec941660c7823a9ff7072c0e48fa186223a82655ccab13b91a6e31d869a895301c42544f9f86263fea1f0c59307c13dbe2668fa09ae7164c7cf4d7186263dba6a1cd711a85354e6b98d52992f16bc64b47758b5a3322355c5930ee9152e2d5854a8cd31aac3344fd58b5a3f5267dc62719f53a163118e84a0af13fc33e870ca0ab0a3c0d882248dd3188c3745053896a073a828c3110362017a827c1131d621d2a826c3110d2d412e0ca831e9a0b122c41442b7839e1d041d286ef056e0d2c6828e5e9e330abc15685131f5e1d2c78c900ea0934124637859b172d41262c885951731411e26c804c985b301c62484d518593cae1c685c51a15026604c80769d7b3cac75e50458a2a0d740895031a0622bf425f8b0ea0873bd44e84d8f8966363a820c0bb001540fe172903d81e60c927f7c6331fdd40ee20b83a8a073193c2af4fd58a2e06b409c4c17882a3f525d0cec11742305a79dc423069120964128f3aa06f1374221503581ba05c424585070016030c08e50338322301280cc1c320313dae68889c88eb33dac3ac4cf399e6273a127c229049d40c625984b515f12b76337867115b92b0e1ae841f011d2b065608ad7096a2b0a560c4b109762b02800c5a30b2e2c125e1cbc3178212ec5b94bc3897212fc5c04b83a0022f0c25f8b82a05f256425c895e9ef33de409e43bb87760012816c61d010132563138c949fdf20947f7501986264062815c61b0ccd406e80d89aaa0530c1c2044fcf9486))) (q (q (ReplayFast.packedGroup 6 0xa2c3aa839d059604c42bf81a32255437607b8d3a834700a40d148038afa024432980f71de909ce329831104e515f618889c301ee437418889cf021602444e88671062a200c32980450c420c0c4d68639054645dc69d841708de45bc29c873d0ea205ec1ce857d13ad45de329831121ba273c085867101220c5440186210d2a0c0c1e990c31392274c2cf81f3059a45dc89d516f88de1c2a86ec311062a1fea022c0f70089026e0fd81a0808b0c4404d804513590296087879d02720d2c41c85090c6a1cba04dc045062a026c06480f71015026e04d8695018a3ed204dc04501ee28fa022c69506220c5402280c51042270c0648fb5155901160628091062a0c4411e916f21ba0b543298f3922ba0ba4242805b21521fec07a81730136042c0528044a2f720d4237882ea2df0b54062865306221a547da8d3aa1371a6489941c18382044a6edc019002a03b2139c0f704e536d652882eb11bd070629981c1021d34367ea8d0c81230244728474380122ce2190c4c10216105c3a1906c84e728cc8b789c2822f45ec41040918902426a022c1170642376c6da8d911bba083c048802104e601128bec1a5036600728bdc8410636202a8bcc41d0cc545de4e18409135904a609483c6900b12e440251758c4a189c4e551738c4a189c4515171962a16fc58b516f85d22af28b6c5c322cd45ae5498593153d45a65a6859316b5459e7ab8b08a2cb1a3400450e7a1ce2d4282cc6110c124162848c61120b3185c30e90588233166484840c1818204628b1ca790c8a2aa28b0cba11865454e06880e10039362e2cf8d8a825b0c340964e598c7639621eec56507b935e631e8d78a0eb164483a424f8b2e093a388c4b50e213a362cc8e8ca213123c8a950e98c9a4422706c3111c19112611e90e8815302a42244fc189963f02301c3e70c0516e623b85b8904b194c4125079883a41e280ac3132029402e3cd900a8e5f1894397515f8b523dda7c6c5931f190f1625983c499d719ac6754d478b3e351a73ec5931cf932463108c90a06b132481a42418cda0902690c4bf1a413eae3138faa817b004405e48258c66209229ac4bb0a6934ae2d68d2a8307071c0e581830131457638c8b389d3b00f474e44a7894e2b4a0a9c50b0ace11ac0a945c189760d3c23785c0a2b7038c7da48f591ea15d45e251598972262488b4f8b882618647c583368a0712ec28151578502177a8aac50b1b32159466d9110a287137482b455d8bd2085c1c8855c9843137418d843a8a0318d42b385a109e9054e8a187928247054c09185008efb13d432d85f30ef91aa63548c20a2a703841b380aea2a3166c2ec50738a2641cc2ac514f8c4a14e2837d06f05c204728a6c355012d452e06e8104a293125408247358e6a196a8a3c48b0a593dc625b810b1ee145160da90709b1712fc6c54465870e193420e8464a287336c18c4d0b9e5e0fb4685506181924182096c0c9098204b2387c2fb0e1e44aa446cc31021622328a0c9d9227f29341748b60a27b44f463485bf18dd44f62db85bb18c944ee68e8b64a27331b463a85b518e544de1108f5103dd39be2c98e6ea26b1c7c06f8ea09cb3143c2df855084ab0c3c03384c31cb209523e2c2830f8944ce11d8262a2631a5434580510c220202897c5a321550f762858cc507ba1e9a39dc5bb0e753b46265809680c3018476843d9896a0f62896c0fb0a0d44ae1508305058144a6085906ca24f036c08251258856397a891c67105461e5a890c78f223f0bcc7c94e5d88da397288cc22909d136662348f40855f44646cc42ad8c360abc1568df18e961e622e3c7ed060e20821efc6250b8d0cbe1ef832e9b4b37c41058da483a719c40e94f3184523cc288ec4c501c60474382c61d083e10847d8813687cb0f9438282fc8edf14cc0df90fe8a8f0c242a3876ea0130c440df90089a4b00dc692511b9742313a88cc2011b2936666ca81ff03ea3662119c01b0465445e23784f495cb005c00881c88f8b15cc2ce85bb0f8a2b92827c533021133062428cc09caf169c3568e569e97413c75885330e963d2a376c6ed009d445618890110249444e084810f0c361a4c0925111869e1ed2887c36d0f653d8e2898f62a21b0a9c06f8136a2170c5409d509b8d1a1a5484d51098a320e2c2ac5107803a033c7fd4dbf82721a4c22a4dbd870e1e1a0adced702b516f618885bc9b6f0a9c8284243848636fc6db823f1b79441626a8c0a97c32f8426e8c10a20730545f28c3087b30e9c35383d88e7716642b2850b0bb21cec18c5101883a4202069c3110556034c2de4253861e168c03384c304a54136317904c9e631644798492186be248287fc5ad020143f6306860f0a7d14be189852ea1f715d447c50f984520a8c18d830705f9412e2358f409feb0d2c8254f41882a0d3c25f83369e6b18443334e0d837a03ac092487d90fa130425e8bc09bdf3d0479a8bc0875f19bc3128ff4849b16b40da879c8487090c70682471be9090e12682431bdd0cbe19783aea1ef060435d50f5814e0412879c46d08de2c322abc189042e09aa104c2090d9d154e2a985570c3d081e04a82069e7b02a479e46bb867a1aea878c29301460892877d0d721d224ca876c69300bd1bee11486fa8de70c1c15186f2a15b16a414790aca1d72cf42378b12a1d3435c18389c2a1cf291c18d8ab4a1cb) (ReplayFast.packedGroup 6 0x139e18984e6a2ff038c2bd4e718622023c8bf8421083e06f4738428d851a02228cfc3111e1e02040de81ab0c3a3f0438f519d899a04742108ffc9d1712c4745519b820a05ac07c5191862a464204ec09d0535451e18980e9205940d60ef801c81874044040403b899a40d48a380dd091605c4504850700760f440619138a09b16bc8264fd3832a3e42739c1950f3d149628586411fa5147e31b841505461494739851f0a4e1cba292c637082a13d432d87a30e7e448c292879295b315c433d834f232a17bc2f8872d15b1466606d86a2a32f12fc1a785c10bde17c439687b4a32b362c6434f6d853a3db28c9c50d231504ce01d81328f63448c29287b0a32316bc038826a9ae71b042cc8d730bb5463e188805ea31b065409b518b854618e417b45e7874e179a8c4c46b0d8539863378e60a30f0d64768501381ca404a7f0c1e51fc146162f685f50d85460e20a914ea02f06fc2d69016a3031d44834517fa2ca04928bbd16d024945be184891ea2db187441451658c3a023a89cc13b02b2002a880c5b513ad414e3379052a1c30c5403885af04d917062cf85c0a13b130484e4e739ce61bba831c59f0a16418a86ec0e9062640b47a14f5f8b263d7a86dc591211d42762358792a137188c66547f58fea0c3449c50978c36184430b861d0f06157a305c365091a3a44344868b0c153aa63258ea894131334058453f8c1a183c246853e887f18b405b843f1d3927fe28b81810271179e35585e707c1136e4ff84db141141f66488cf0a0cf13843884ffb854a093a7ccc6370c662cb27bdc57311b93d3e311862517911d1e3a3885e9ddb194c2b885e89cbb122426280b09a7f391c0474757897e0d3c84b47559872318462e8c590e9e30722e1ca4116560bac4674219873208640c0803301fa170c3aa87568b8703f410c818100662b6c0778ffb0a66170a494c5b51251170e2e18f7a8eab1d5415381e6988b454c0574c3b88362c3a5f5cb2d16522c9458f85bb20f92f9e590846b1621248631b8e5c900712dc587410d861228cc08688c68faf291c5a782eb11a91eee3ee880b05d620fa3abc0330396144c7bd47558e36020434987648e8f21cc2618b708e8711ac23788f88e37060403f81cb0622020238bc2eb14991c3e10888dc8db722c4463831b11bd17a65a68b610aea236a2e1cea10d26044a2bfc20b0f7515f64e4830d1059151e5d38c4b181211a45ec4539986e2fd426e8c5e8a5f0c440d8807c89d330fc62244db942e138450044d797d630ea243c0cd00150ebe7508322874734fc26084bf10a10e766368c750aca31821bed13d227107062d681c11faa1d2a1bdc61d083e10847d8852e84f3184430d855a84ef01c42d78f1a84e709cc5c585a3132909ce2d0859f12ed05867d689950b2e3162098c5a10b3e255a048d0810c32152a030c1df04410116247892080130114048868d00c200245a2406180c21a340228742825b0a3c1bd4061808a45940308b1b0d2a430c0229165169e018458d812d0b3e15f2096d165008a04c45b0806116361a3434a831504e604b455e810b16ae19bc0488eb3090e189c34983031f6a2f8c06281610ad2237414785e90b662d941d181d882c309cc0228b570a162af4243870f032a067446e828f07320892098c04500c2459458d827316ae1a5418a866f01223acc2438627060604c45a785650eae4272098c695008a01848b290c3163504b6098883e80c31a3403084670b8603dc0228abd090e0c5441f810b08520c4486d827920ce02445f390e080c3121c0228091062a0c4411e806122ca2af4085883e80c33acc3468009082e10a43138303157a20fc3eb90db04f21c2c1d7906709d21cf43a382770ea20a2c165837d073a04b489584d709b615fc0b0817900c114ae2cc8730890f459424344fd8c4616640e944fb8c463e62243c311008a276a1bdc3150d2606d46648fd5213509ce022831122ca09cc4ed42ff8e2a1d4c17f85fd06f509ce0488045062a4594752827306221a4c1818627157a2ce45a286710216121c86d8b1b082e13ec7a78755050e3a3c3a0912b075206543ce81dd0a562d3a27dc6db16c909e638b871b0e8209e4143870b025a13f47a743af882e042c33883af0a7213f42a34487808a459455e82731672042c0488b45062a3a943498b6509f6121c5ae453b88f6440227dcabd0ce2189c18184fb03ba076414383a30a76160c5ae457d87a62c22243c5930b2a2d3c58485131dd909ce18a8045090e20fa098c149105d0296523859f147901160528091062a3acc13986710afa0114329862106221a5418182e910062f8c7da835507a603dc79c915d148e202c51e80d10216167c8be81d303ba13ec3c68279044e04c4032826305020a3c8a085710bbd200e05288030ca60c4486e916f0afa0ba404883151d6609cc33880450c420c443468303082e11bc29c848501ee291c2cc859f149a100c8b6516f862203dc38c40a581220c54759880304e619c42be80450d2a1a4c18182ed2186029458788d108de33248a28b3506962bf40d1c59507bd029634a83110afa430c1768091062a3acc4018273054219c40228303047a029408581a2814b0c54349882f22f61f7420b81b50149068e32981a30e2e1d048b790dc83470bb428e82a10ce2194c31082ff09d209dc86e841708de45bc29c87470e82)) (q (ReplayFast.packedGroup 6 0x12fc58350bf82b610047f9d1b916b5392685f815b1f2a3fcc5948b5b082a143c72450bf82b62d52667c4bf217d302e20a846b1c921bbc2848cce934b056c58c815b01ee2e9c7b080a302ae432c7ca8ff3181631346358c71082a12e42878e49134a16548a28b9a9c93188472450cb8146056c07b8ba71fe6055c865858f1a2146e62ca8b06a1972ca422c8b429ec3028c0ad81571d3b193c0f18f031ec21e1a512c56b13a928462c8859d1331279e4f38a10941b16442cd8b8c941719ac3368c6693cf279c50589a91449254e4f589d7074e2832470c30b060a254a3ecc1bb03520072332c2a70cc914de7238e9c8147056c0518343a1964712051c1570a26028c153815b1b7e06bc0e185370d021a4c35c871f06861ace3ec91e10b9514de05181570a2636fc0e2c1c3035e03bc47740a3814615dc0ad89d905da028e0ad91c523be055c47085ad0a26056c0e291df007a055c470853702b61acc051849520e70ff420691ea91c3477c0ab851302b6479c3b280410a2607168dc81c4872f3d441cb90728fc3238426187e0a3cb12fc3ef50738f3a1a443448f510a0e0e4483951df82ae056c2898f5123ca46e60f291b88147056c05190cb23bd411e084810f0c32411a69fcea10d2a34fa8efc15b0146471689a88daa227042488991b38a2a145c07551358ad6235a865c5770ade2d524cdcc630b2e266a7f0c307112d3e065d385770e871d0c8e246b38a26042432782190f0e46cc2ad40a382ae144c0ad91e1014616b466890cb08221acc3ec40a382ae4784289815b19a2477c34984110d66029c05191b90fb23f841c083930722042489a8f81020947861f483ed0fb1477e289864f0f3a044c865836906ae1e1c0f28d0d0389056e205815aa01303ac8044e9da2a63412309c01106e2477c822862b02261864309860d1d3934b606a8f4282b7055c2d2815b1a2303bc7a54ba5851e06d439b479992ba0c3c419415b82ae056c2d28ba5038606bc87991e50f312e9609c910d21e523be3a585330225056e5d281571e1a055c201815b01ee47b447788251a5a194c6788f372006322c80f8459126e16546884d2d912a435c6964ba582ae16945d291cd86ca123c8f04ba582b6473407b88efa3e223bc2368ba4a3e311bc2358bed0ade23e28f7c5a5021e04e41b490f2a39b055c8e691ed81de07025d2cbbb0ade23c2477cba50ade23ba8f5c00d0209473607b84031aa6215c3298cf11ed6322c2ca91cca3d315bc1768a24a1e703bc299415b82ae16943b283571aae056c686c0ef1ccd056e0ab85130b4a03bc68681570b4a1d941b483ff1aae193c15681c513fe056a5f3d0f317cd479e0778d0c92df25bc237897ca3cb03bc3a551e39a8209a28f0d0450226186428b8c44a3bf043c09c83710a65477628b9152a3b702140438172a3b31054732484b897e212a6b0c595074e35828ebc219073d47564b0830715692ebe25884b9175d258e4b18307156d474e18680c9229d4746236846f17491d3620a84dd0e99336e66d83b0a39f137433584428117038c04583550f0947268e591ce9bdb37b461a84dd239137b648684dd1bd9473e5a4856f11a9473633586530c42400c77e84428b8f171c184830f1299072600d80150391472e2b3857511ad2dae2618b6a986b30d448551c991f615bc5f944d789ae303a6f6c6530ace37b261ac56f186922568e4830b060a22521c6c5c5071a15628e4c89f060e22420adc15b05c9471e3f2857510e940963168e472049055e0ab89a181e626821bac3750f8126861ff89a0a0bb41743e144598cd612e426e862103b21d2420a8458884f0e042138552a1f743ec8e2857517472e8c5dc51c591de11b447850fb9ab611ac23790fa8fb7237c2ba8b5081d703ac3ed435986da047404b835922a50db6265841f1c8e454c1b680b08a37146c30c851922a6047256bc4b309722b5a42ad0b120a6215274ece9d011d470e2018b0a900b130440251c18ace2d528a5c35500393bb60b8914a82af055c2b385711dda2d528dbc2311e3e075a776ceed03c63ebc02d80ef217608848be8f848bd3194c2f451ab8ce246aa776ceed02ad46d62d182548fb7035c00e4157969a46d42bb88d50fb6055a22dc37508b5305e26084b310d91f6e7d781e300b603bc85d822122fa15062068298890f166c8294157967a055c5a6427989ba18842a041578aee23542b591b71692016c85d81e304423ebc327865916a203dc0ab82e5175609e47e585b316462c4c26e8c1682af3b5c0a8815705321f6c243917c8ba70c344e945418a82174c0ed51bf8cd61bd28decb4b0c2a2d428dbcb4d0aee23548db8836a3773ebc045c05b2362022a8dbd1b71f5e078c5a6805b217608841408ab5237612f459e51bb861219c40ca8621169616440eb801f049e2584077917ca373193c2ad91b3207146de5a691b58ad62d228d9c3850b95022e8d9808a8ba7174c78451b383be069c11051b1836e44328d7ceb5098221d221cc311054e3e8421c805ea35b15dc2c88914a08f1a4404b442388463f1217fc3090636411c26c810b05fe1f0a88ec48b223911d623a91789d0b0c3c74247b1882e1ec28d5c3071d09451e0749147105146a618a8071099e04f23cac4d90f29468e08584b72345469e3578790a34b16dc6b951a383b21c4c20451a1899205c475fcebf0275) (q (ReplayFast.packedGroup 6 0x26bc0ee827b03b21c4c0ed87c301460c8c00f82370caa196445d8293110e1bcc19a884f080604444a1894d12be25944ab906d20ee1b2c09091189287326c0338a2b1b76446458b48878c42028c78f89af03ae08c48738737146a065458e8b5f110e470a149ca3f148e24fc2018a2b1479007e2e383c511760a4c00f875f80b6038c2478105029e05ca128c2511286164c4a342518b2e1684548401f81463c7c1408621135e007c12886f3957e29444b586f316bd007e78f89af003d094631081d90e26028c128884f148d094632a8621087619643af82509cdf2ab487c8b168ebf076438984030ebe25344af895912ae41b436581210ead1d7e64d82550a521d7a64dcaab21f22c12128c0a31f9d007e31081d7003e076438982810cb2028c87390e5146a2afc58e8a5116be0a8c12782290a520944180812707bd28d605186211b36439c87284031ff228ae1a7875e935f39bc6bf8b4a926f1f6c0518937204122ee45d87da926f15d487348bb91761fcc3cd48bb8146194c31087d70aea408445d82a311b2064444b48bb8aea028c45847f385d6231a3f7c7ef0fe51fe603e82a9212e0e04075479b814622bc2ba8a34878f231445d879a878b028c1e28ef319a23abc1a58a2b13ae24dc50d83c708163bcc05186531a76284c89d43c78c42294c4d787f91262019c18783c694570f146688ef30146351c0518c9b078a355c6688ef305d2065405191c50146194c31086591a763bfc6bd43c58146100c51583c51eae130c3fd43c59aa628ac1e28403170e27dc05186532296273489d86590c42473c8e8514b8c9a10741c380f1221233047e1914aa3a3102c4e848799dbe21e2515c2e91456028c4054a2b880628ac26180a31ead28ae17480a308060c3431091c5170e077413d81db0f86194c515913b1eae474449f806704a644642058fcf0f3544662c183c2878b100c05183c514a644648ef89df09861ffa8efc0a31a8f0ba452943c5878a26d60518cec878b477c3fd91df13ae100c05183c5141a26d4051840323be275c6a98d471ead26d620191df13ae19b44e98529014618847ab875f12650f164d789b912620c3c1e289b4a3bf477c20180a305d2203440b881b0fd6067c1858d46a3bf0ba420180a323a219640648a4b148e348451e51d1927e067c52351c58cd619b45514d7b81920c340e791d31d1e35ea8d8c4c1101546be73f86d6a233130425f82e90ff9294e88c8a530986203a88cc4c1097e20323f0c7e1098247926dec64d1b792ee658084c3106d23c675a91af17711f963f290cd11e1413e05189430aea224a7b0c30b061e1fe245ac0a314ce15d445a4e9d81462a442ba88be99930c4480b42efa15a06c414782ee933318dc31c8a728d33168c2ca899882b706540ad412d8b520a3c0968cc9036a1a641364e89a3c60992695c12d051e06d41778d2a9b7f10847334d8f92ce0c2c4ec4d77960e130c41e4af58ca64502446c88d15e9344e32980a32281333e0dc8f9e983f454c7da4bf9983e13545fc4c638216446252ac4c3096e2952608c43d0101213e4b08b4b21f22ad23fac961169608a455a461f861e2582212c6530fad0eee4b383071575055e3fa8157061e201a1c6c4c1097e213a1c5cd57035e06e475780410a2618ac326838b071a0c8c1dd861f084a1aea19bc5f5066d1f9626084b90fc9302e1878896944b408419a4a218dde0f7c20a80c91365284e329904312661ccc4e148a99b1e1c6244fc4c11aed22464eb8891115a227c39988a893f325845a58ab513f220da506c2e913a5280e0518c7e93f3130437949f78146346a1c5c62f212e0e2c808499b8b4a47320a0c36502b500be017814091c3344c10f480586b642d23e9d1d70f0d1f463ee88c7021623423dfc8050ffe12f44fa43779422266a1a6ca0d18c616545c742f586ca0bd216ad04705aa025a0abc2b106161fd2056c30d2161028e7b080ad0146055c07b816685eb12242a6904705ab107c21087d882fb12ec3df8d7882cf0d9402d848f04ce145420f8e8882b7042408786190a2a145c3489153011d02b647080a302b6055c7b080ad02ce15ac60889f682cf30444fc40ad82ae028c60888e11ec228940ab815b01462384056830306ee2762056c15702b6028c47081671b7e02b4517416782b63e540ab80a311c203dc1a5836906c2059c4eb8a0313d611ac20a8cce82cf06e460540ad82ae056c05188e101ee1dd46df8a0308d623844eb815b1272165c07b8a03082a3d846538157014628847ca882505aa1884056840108b2284a056c9d70a1e24e43e887d312e627ac25f914f1cbe14c437786e700560bd40be80ad069a059a6dfc1b9236215ec067904e94432884608c1b92362302e2bd89a59b7e033c29948e191c215ac051815b02ae269474e8b14934b23844d2856b0146056c0ab8e9d1c923b3a4d2c8e10ad63d845ac88e10ad63d8450580f70146302c4d2846b082a15ac02d84950802283460884bf160530468e9914f107203140b88104981723847b0856b01ee302c8e8846b17d9302e07b88e11ec220942b589a51816283422c8b3e9817028c412856b141626940ab85ab228a284422c8c0b096630424d2c56b164923864d2815b0146055c4708e498b5a34424d2c15b1ec203dc4d28b1902b63924865c46b165142fe3498f4a9c93056c20090bf1c92) (ReplayFast.packedGroup 6 0x8764a3821d1c8a098c0f7801302b1057e00f814b02be09a418887f9035606f4723871f06aa1ac23fcc62d01461fe402f472581d60202256c367007a02c2134c9f702bf100c0af42459c8e09120afc14b0146224400f840f0296057c0d98d41034a391c1348695048b1c94247914d22a5057e147821d03c244cc25682248297100c0a58999048a23d400f414b803e09140a5815f1333007c122894d851e06c48568edb0439057e4a681bd035618bc051866702be25461c09096929b18bc00f83150146017c154909722be0e040379010848b27dc00f814b062a028c122828f0b5209340da8947843a391413242458cb20912498c46b14e1091600f814b062a16a414780a3126206541224937851e08920a5c40f029523d666491c882970ffc00f814b025a23d2470c28f0b520c4447090ac92633b7410e48e19c8a06c447048f591ea007c0a5840300b6415432c8195014609163298c7f1a763d5c7f182450e3123d600f814b11cb0a3c39b47db9dba087a134c28f0b5209b413481a50475052e051801f0296346c293c1c10622239219fcb2d08d62c720a5c40b21261f6c0a580a30ca61f5c2ba88d2829724dc87d80a31e4e0cfc05186530c421eec3eb85c3021a13740a5843b0f86149c2c9873f0f2623d2472c1bf113e033c09246098c12425a457d0df0445224e3f988ae90b30e645694699975a2cf21c5c38b10b10dee6ad8ba2867f3ad42ba90cc84ab18d44cc401f88161a641bd88ef112616940518653003e3d2c19f913a803f1a641bd88ef1126100c5c1801f11ca0952477c5a5099a41941b286130c3234b4299489388160dec34c85a51126227c6b89015035e23bc00c901891cb227c33348b597c21364652489f8c360aa41558df0912743bc2018f1f0146007c4f483c58c421e6c7f187191ac23d5a1bdc01f11ca1a641e2801f06f612248a3889286f7196434c83c5003e028c19189471d32123c7e584ed1c5e37b41bd88928bfb412c59243c58d32028c49883c51f3e06dc207840300ee434c277c0db0de641021e2c01f0d32102c0518931128e0c4c44f85fd116a12e41e243b5876a13bc1cf49478146439c4a1c5671c011a6620586989263007c449485996d6216237ecb6d10b51a6634c899b003e1bf420789310d31187e30f883692631d7c449c0a31125243620e858d188a0dfc413c0fd073d1bf634c86fd20ca0d9430c80a30d62346a3f8c8270fe20c244a84827861e0c1c41346fd8146007c32986fc912731fc2b3879b94920ba44ea46fda3961f5a37cca8708de29a234cc6f90ca6007c051869922762d642b38b510b4a0cfc7a546998806215c37c85c71e3e028c00f8621112616947a586990dfa0ba477f81f3059a0a4c19f879a8dfb171c00f80a31dfe188437e433f85560cfa37ed007149624fc37e8a328d33215c2e38b030d323c7c31081f3059a076c3e18f331c020cd4803907f20ee2ada472cb510ace2d62449cd43014626bc2e38f1f003e3ccc31081db0f86224c2b390e7066a16fc5a54893814626bc2e3801f1e6618847008b3f0f2a2cca37cc01f0146100c6da88570b8e028c2fe86f90ade292237cc62111ae408445f86e71125095678f80a30c42095422488e5121a22f445f88af0df2224a486c0a30ade0bb44dd48e5814647a4462489f921a30d2032ca091e2e467200fc01f00ca22a444f48bb860e2aca454c0e906264374451c08106ce0d54808489f80ca007c05189f71123016c443ce9901ba123c7e584212335218e7ae89f5097e2792032c40b00c9214e7f38a3e80cb100c4f48064909303940db81a702bd1d6669d84b92085019620580648eaf016c89346f381b642a2032c6590de6100c0328eaf1aae0d2c0dc8653014634ec77f913b20863d5c38c88a90eb20e9c76a40e58626127403e80e52021019603286f30806007c05190950cce3e7c06d86110c360aac0db8fb1070215642e28ce3208201dc04180f882bf0c4c424406588061bcc00f8b870ca63c7c05186211a7631fc89d90431eae019486b880f14263b52032c34f0d960f7c3ab815f018a019485490408de7007c4fb83130de63abc6ab835720311bce05189370de5212680890130101203e5198307127d1e6e50989d68893435c224893088b3028c22c8a408de70f142fecdb505d61fcc46688d911a61ccc44b43c59e3e028c3108e9d209e1e6c45a825103220c1c0e785fd053a19647b9425585d20bac44888a2803f0f1412a86f3223a007c2018e9a8de7007c37990308fdf1fbc43184bf10a51fbe26084c316e91bce20386f28fdb202c2608a3e8de7350c00f455d913e299425e880e84ab007c12a8ef30806102c5be85750aba12f425d87de8abb2df42ba91c70986239212ac01f0146157466882548abb007c05186530f761f5c260857511990e2e26084bf1091095652982eb0fc1007e1e2801f1aae06e405186530f7636d412a8c0b061e3e0a12ac621003e3bcc6688eaf069619641e28d570372028c329838b0b8619ac37987c30f763c9c0ca855d0b660cd4512821104a91bce39f81db0f2625f212ac66b0c42408487282eb2002095451e455d81460f1400f8d571d5e0d5c1b481af0b4a1574346871e803f171c00f87ef0146188441d87ed1016210433681d90e2643e441042939cde256200fc40b0b8e22ec1e2801f081e1d7a00fcf1f0c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc11f8621039e1d041788b130ae2016c32c8375164500fe02d84951fca19341c38363000e0ff479787bd19aa00fc282845c8de3007c09484951f2a08fc37886fd9632130441e46f18c42073c3a082f100b6196400f8b2916320dd63c9834b06ea0e7a11fc401124904a600780a30252057c365851f047e184e3788dbc8a3f18bc28f423f803e003c094815f1f02184c2bb8cd1210e25cc11f86210df210140e746f982be23343a086cb02be18bc05186530b8610543c9834b0eca3d4434981af1ee6254438f46f183ce06bc87689fe8d97070c7b14613801e04a40af85e9803e177605183018e2e236a0afc51303763dd43788357202104a605186530a2215c43eb85110ae220dc007851109c615c411f815f070e0d8c6608c1b0696196431081cf0e822c4c59e8b01193e04a4365415f801e1444271801f02be15c411f8b4b162615c400780a30cda18840e7874103e60b345238b23167a1a7436580c5023e14bc3fa89f9156a0b5c18044e38ae2007c27191ac8a23007c28885e88a3f425c1c090108a23007c41e801f1632007c00784e30a220e1c1b18cc10696007c7ca823f001e147c2378b428a3f18841ef8b4d018a2c1c2978a2b12cd144600f823f174e007c0518a4d1f2a18845a68b290a3e2aea271c62f0b1e24944c8831103624144297861d0c360aa4155909101be0074135838106a6180c1a444db8ae2280a202c66f0cda2412149c293163906ee0dd8f62878f1214694438d871a24c4532438d88de11b45314379896e2d9a11fc01f10ae08fc42f8cd10ae223c2196c9cd08d6272a16ac4950b1109e6084851504cd01ce1d387188093028c54985671531003e47a801f11c2003c2d58401080a33441b090b50a2a01242578073047f217c2b580c7818e12e42608876818f2eec25e885a809323840078361216a145420285ab11ea012426580738c2601cc78d404991c2003c8388195003e100466888f5014601242b58a111416275417488190c4229a437c8d7a809306547ca89d91eb2207402482e90c422a2c536846f1af501262cb8ef0801f238400f800f009235dc2bb80c7047e1f7c42282f50962211a11fc4b5097621ac17a87e2818f130c25b84bd16f20bd44714049801e012406341578dfa2db442540c7818e1ffc25f87fc818f130426189de80c7018c42e84bf1099018e26084c316dd01260518d47001d00ae1c68746801f23d400f897311c2003c0158d530ad63c7c1b2801f0c420764726875100920ba44eb806308ee11f48bc89e680c715dc03184db05ea229445684e1114d018e78989ef140e1c4450740498ad60d9400f80a3009211dc23e917915022a1c54b8a5b13522a72024c5770146012417a88b7117222cc45f9067118901260518f1f00922a8c5448a7508da09e2024c0a3009229ec5468a610e4e2a0a024c0a30aee15ac1b285b71e260f1c45a905b0d22123c16a402b803e23840078f1f11ea25cc3108157005624e44f5880712a631da015c3650c5600ac23b841d1d5a43f48238185121900ae00f8f95014600ac00f80a305ea340a015c2e914ed003e47a8d53174615ac00f88e1047e003c23e89d4801f23d400f8973174608fc05189ad13ba1fec4e589d701463c9c50d856b0c4207647268615045e16dc0318f1305ae273431081dd04fa07643a48415213a431c27187c11cbe00ac0638049065a0de4288800e847f0ba400f88e1102211f43f58ba30ad623d44b980a3238a206454b823f153911f60368f54847f18840eb86c10ad6028c2db85dd0cb218840ec8e4d1e26134c117847d0ca634ec6bd91d3082617e46949075047e2512408c2e901462e8c47a801f12e6238440580a3238a204240ac0c9218d20462b580a30cb2288451f47eb91ea354c3f5801f00da2e8c2b588f512e6238405182e913ae286c4088f550f35204640a8811103711bc2358a00902b27f44fa887b13e120463108811142e136c221481193a221ec4e647eb803e01b45d1856b11c223d4051881510220c347b087ea902b275c4db89c1137621ec7aa89b29023007c0368ba30ad623d44b988e1014620447aa8a690df2206405191c5003e25cc31081dd04fa35ec830819506963d4408483430a2e016c89b4811a38a29ac5378815103e204443d881a94df18840ee827d01922884863846f14e129ae5328a6f14d621ec5314a218c42077413e8a21019235ec1a590c7032a3d445394ba38146007c57a4a85950a12f440b4aa786961c8253bc62115162a9c53b8b83206d23a62c888e891830c248d1457581462a4c2ba88c097072a2c2368a7686c719341b1487b8b6e3c22433c86710f612dc60a486788da12f44334b75986e11b45fa4363870e33047e1835306c62dae078801c90bf2dac42f84bd177d2dae25c84c110f52a4631b863914ed28d62db8c54944b0d943ba483993aa0c3441c48f58146346c47a80a311c23f540da8775073232fa47ac0a311ea346a4f2cfd51333079c6de40b3816604124a3c5d3106d23d600f824d0295238600f814a843b001c35d415f974e15c41bd414b8146194c8a0857118fd007e0a5821d1152028c00f815f043a23d420188e0843b08744fb47f988ee1632134c36510fd08760a580a31122100c00f828f02be052c2d480a3043a06cc0d282690d2a0912134c01f014616a40af828f0806103c7448e451d4d) (ReplayFast.packedGroup 6 0x456c26d902b080200aa3f5c4af22b61f8a3efc99101121fac3ff911d1522003c3108f9503b213d438990cb0fbd1ffe548800f0c423e540e784f517062dd459b8b5b15762ca420d91928ffb2d0c2378b188fd702247ca89910c42075c118800f070e33045a68b5b06961aaa3efc7df14d91f8e5d98b428ecf39cc7cf46fb989212e45eb46f3896212f443646f1902e12dc53f40eb81d63ec403e46cb855203ac8879010811346ec04486670c22186c42483ed87020fb485e44db870e136a32ad02f0caa39b41148ad68cab19541148ac909622b2a35dc4b914f919565d88bbc89b7193468543ed87da3cba202cb0d123e20c2044c40509b602242efc4011a7915d661d8b0c8113136c200800f00b6136c24a862113223c7c0ed878d0aea0e7c20683fd0702177c1408737034e06dc00e808902da02ca2bac00f0c5e264420284db0c423c7c0ed878d0aea3c9c1a586211e3e076c3e1878d001e177c1408737032a3a0c2eed0e7237915d602d80310c9a3f9400385748aef40443ff45758722177c2ec8fc3050216cc39b90bd0d75136e2028991001e18846a18f1f03b61e342888485070e193426d83fb1e5e0fbc66a45119e4e2f9c27a44db80b612141c3839f00da177c874828106e606dc39b44059152101222ccedf10f2130c5bf4405a23a0dde071848f10210d361b3835501d608fe7238d04818702c434a807c807f025c058801f883e03aa007c00f018600fc18180a30ca60d3400f803f077600fc0078577047d0d3680b8f38847f3f84463400f803e028c11f8af5047e003c061803f014615ac7868377069a3f5484287750a120d2c3a580cd0fc619ec33a89d5167e292458a8b330c720a7c23784170e5d0e361828ab686ef0934877434d9d9e275202cc22100b20a621a1cd4f139508fe061803f060606e422e805e82973e744e940c3818608fc01f801f01460eec18090b3029508fe01f801f1c9504a606e84cd2215030e26d85710146194c3eb8571007e030c85991d4818715c401f8049956a0c2441b403f814601242b58577018604a401f88bd0d4a1e6a01fc0a3069a0d0c0948653007e08fc79c801f069a04a41a185dd007d0d36024856b01460d341bb879a869b0ddc0518d1b01460d0c061801f02520ddc0078511071a01242b58577069a26d432a80a30ca6410c22c913a86ef01242bb81290186028c35288b0868704a478691cd080a003a094c0a3009215c452380c3809215c41a18c1b068601242b880a318fe0d0c09480c306ee01242b8801f0c42038c02289250aea2cf45808b231662135478a45758252038c1a180c3091e0ddc02485770ae215d42c488a9029e17a605381728aeb242c23688fa81873a6420e800f22121ac4071915b06aa1a5406144e38b6e35e21bbc129068601242bb8571014618842628377001e353406e8e991e0e05c43f54377898a4474071915b122a23ec48180450836239c73184e1123504a61a180490ae2306c094834309b60122094c57506ee0d0c024857102521a64024834309c615c405186530c42076438987d72166213c5a844ef99c613ba2bac377068601242f484950aea00fa2f4c571014610922c5c4950aeb05c43ab437780920d0c2b5857116910d0e1a183771e1a003a1bbc34306ee0d947a886cb035e391c35843438aea028c32983431a75144602d84851b7a0e1c7aa83ed03c2330467180b30e950d0e288834306ee09342ba82e913ae028c50989dc8aeb0ddc0af851193ee028c1bb86cb0a3e0d0c333812886ef01242b585110d4a0dda202c48f01c61a442c54377809215dc89a434d8b1e16441a68cd10f3a23a40da8972869b0d341bb914512390d0e00f8343001e10142ba85dd88fa093466880a302e21f8c0668f4b081a02ec3b34575868601242b5851181461e6a202c9f70687035c352834281af0d94860854d2226035c20f8e668687007c0518405068608fe18984c902e2036c09d823f0175101600f803f0685012600f80a30ca6450400f80a3080a1774549916b009215d454f866d0de62a2c2888667216622a442486110c3614145368381097242dc2ac4405803e14442ee85e9080a264485982e91431101600f8d130bd2177428886f3003e199c85988a910923e542028381217a16cc5a18b4d16322aec4b38b5b09721bea2eec01f0146194c37891408a231bcc00f800f0ffa201c288848f01c61774408c05b21ea1d7a403c7fd003e10123ffc71f002e3f723fec6f1001d1bce3798ba28df33e545ad8b0720622cdc5b18d6116a91bce37c86f30feb038c38e46f3803e1fd40b886f901461bcc18047f5803e00fc37884048fd70d9c05d91388df3194c051801f0df245023f1c05b02e245223efcbd317b625fc87c8ace8df3028c37c80db09921f060b8874786261c5e05d813a8df31bc400f85e9223a00fc20246f18146007c18086a58372117409b805f019e42fa309cc5f0ace31aa282ca9f129208a451c446586a6212222ec61b05520aac3a58f7484bf097c3524405a3822d321b1c41b09c23dc2178c47708c900fe007801f0146188401f908719a2057c4b9823f05e215dc20287e1039e196437c42f18146007c007803f02be0c0211fc15f0d96147c309403f814600fc329823f0ae21f5a11fc01f0bba00fe0518129003e00fc3788571047e305c589423f892a15c460d80a3003e)) (q (ReplayFast.packedGroup 6 0x13f60078be70cb61e8c6a1872716462ca441884fd155d1c9e188800f0cb61e8c39f87a11a8619b43298621102616440ed87270a5e03148638a368ea7003c05e8be70cb61e8c6a1866d0ca618843a985c3129a23123a9c00f0cb61e843d1866d0c421d4c4d7875d83b60c0c43d861e8ea719b4329862106222534393c7d710ce233205ec0e3091e011439387a30cb63904297875f010641bc07c8695017a1d72393c76b0ea61c9c355879f0696065406147478cda076c8588d328247117431c800f0ca60ba482187fb0e8e196c3d188e322820ba44e686390cb61e8c3a987ab051219b425e859109ea048c38c48e38ca63ce402d82e90ff6410c25e800f0c42238c5068403025a3d5c87790b091c71dac336879f1d0a065449b89328e731434336876b0f2e1aac20987388e8f3ef44e8445d88ba05c426488e301b61d1a471c2e908ba18e400789cd0017194c79c800b1122031469d846b082a1b0c25f853d8802459a296c8051cce14f201dc68d0075056672e834d035645da005c4c902e2125405d813b00161a34200850702ba056400880f888bb18e429682eb08ba19b400786530c422c44590904311a6105406d8313010201f4044852f199e0a740ca8b3f135e2cf42878d0888bb0ba4175852d17ce19b431c800f0ca6196c3d1876b0e7e11744f388e3128220642cb859512be034c667889692bf3ce48b391451265250669d86a51199238e33686390ca622ec40c8593128235fa45dcd3b16260c4c739807c88bb18e42968be7001e196c3d1873f05d20bac33686530cf622ec47189a912be170c22e89cc92bf1a743c980c50696257a4d4c679001e43bc667843492bf034c3ba8f3891c718e42968be7001e196c3d187810ed6257c4f789b70f3e238c0ca8f9f21dd257e31c852d17ce003c32d87a312be2794591495f8ca614b417588bb0cf60c0c31c8be7001e196c3d1873f0f420ba433686210d3a03144db8867135122ee69d88cd01b614bc45245bd9176257a069c1bf01a616f430d82a90e9643fa4f7c73f13cf031406d82e913961a744e649e595f6362c586452d81ba2794233852d0842390402d919a93bf321c783834b0ed61d4c35589de93cb037431c800f0cb61e8c3a9848f14120d2c75b89df9a9a3c34393cb01167a2c8c3938b30936f194c8ea8941941a14bc3eb4371837e0dc2463c24d13c903a614f894081cb039407447ada022017a21ac8d3119a225c463830710310d7621a90e081cb43741ae80e489cf1f74463916f1199129633686210fba234c3d6889681ab039c06a853281d3139c07490dd00821292148c5a90522416413249b5919a465446549a9939a272482589ca92cf455c8704953898a430a280c93f148a28fc5248a4709721402177c08905dd25468038a5092932be41d38b0e928b16448dc438d871a27524a0c2a313851f7e3ef8b0a9263255c1838aaa923b423c58c49158b6a4542471c59311c524362ca8a5c92170a7402f49058cda294c0ed89038b2e16544a048f5837241c2471cfb70a1a3adc0ca834b05c511760dc85ad08ba238a474c5a51cd1239e43b840491c735c480a48e185024292409c66d001e188458c8b4322d2204c181881890271e843d1866d16322d0c25c88671699070606981c0901b29544069053102523164ad883116421eb62cb90aa8a97152c8d987ac86e316b48228fd5021e0dc480446cb8c3a1b2a056c627015922fe2458eec917b11bc8cb48b98c6e458a45bc46d1d1505362c8814c8a7b201429e457f804a15fa402c515100922ce3108f4e915b107c7e043f589720fd2298c66d0a61229e23791588397441c0e544e58cd6139240cc4b9222d0efe25a83be8adf1e6c5ab414d8ade05321f8c4bf1f19039680c80e485c746441f884a88113022433a800f0c42206423388a70b8e217c6678ea30cce036c7cf91d5101e187414e861b055606540db850d0c7214b43cf88a50ed205ec216842b0eae37540b590231a1e0b8a453c303036242cc8288f0f146e11ac39b886b070e03d479e90bc9033022400788190b8e217c6678ea31f3e475440781950c723eda40cc089060618bc12681b12166253429790511e1e28dc0248e4b01be187430d8ad9108a16bc2bb881906a60e0484883490c0609aa3d7c0e90f5d22964ac8307155921ee433885a90f3202c187893e90ef256c187883090cf1434433486d94660c244054835906a0c24559486b94522aba432cb41162e1a74593485d90ba431c4324867882a417c7af485f92ca0c1c55c485b92b20c3c417484f905a0c3c4ab484d90820c3c4b5484b92ca0c3c41d4847908a465451b484595560c24416481f95720c2441d481d8aee206602d849507020d4c1cf408981122534044852f01be4144188881180da42f41c085768a2308ec8c8415f8c2e4142044c15f237602242058510852718840ec87130525144604489af1e3e003c40888190a2212bc6a18f9f036e036c189840301763d3240cd0950111205e87385a121c9204645483768fd70d342a647df9936255a26dcd9b163902268dd8089001e1f7c26d8a910fd61ffc32d87a30ed6003c5a68b19098220f47cf81950f3e2d6a3ffd0cb16311fae88e8a911322003c3f58b4d0cb61e8c3b587ff107a201e7cf8ff521b91ffe25e8b428fd7038c2578467023a219c30e866689b71f7c04487eb095e) (ReplayFast.packedGroup 6 0xbac51b834f214e1da4726822f0f0a23443938db48f0b18e400780890ea616dc30a85e71f7d043639c80d301d2194c0af810c8e73034c14980bd01d215f439c89470b5a194c4638f391e9606d402d8017197d1ce6007840b0e71034e3ae80db01a603a43ae840b2166003c3b3c6390ca636d417583010fae3e7c80681951e511d7e58c8b4d214e2c1a3aec0e9017a1d1c066c5ad02e2194c79c90a9019a3d2a3a9cb3b16c63d945ac47478ca6459c0748293001e102c50687398ca634ec89d871922820d3c393c5b70bcd0a4e14980e9017a11d41a58e990fea003c1b285868b53130c25a88328b0f0ba47ab8a0d0ff6130c27d429381d202f474c87f50e71096e65789d880e701cc2ff40e9801e03a42c385a90b8e3a6c780825b05262bfc588866d0c4204ac0e782eb05be234c85386a521d50a4e074825b0b0e3c042d48e9b0b8e19b4237829284b7161c2d48e9b017a03a42e38f0108ce19b431082e903ae096c39380e322b6163434a88a28e4f3c043fd89c91266019c4e783a7078516a60748587017a3a64393896f001e1d1c5888aff0b5212fc393866d0c7218840e782eb05be3e7c21a90a7037243aa3a3c6530cda1884237812b15f2036c25d81cf05d60b7c4a088ba8e4f229423785bc8b0f1d4c2c38727017a0024074866d0c72003c3108e9b0eba45ec1758cc921d61d1c2c9850d09f63e443c681cf032a017c14e82f708562334044894d123a2c523aec467001e194c07183710a5e16341a584fb0fad1d4e2c3872701d21d4c51b846f10691d4e32980e30a5e043608687ba8b0f1c9c74d8753017a003c32982e91e723d5c0788587141a16b47a545879e7213ec4e7834b074e1c842c3877e8ea71c9c39cc2e919091c9e07485a921661c9c23782eb11a51c9e85980bd1d320bac46645a9817a3a64074812b8ca6410c2378d3a81d319b431c800f01d23c040958e9b0b8e13d21c6d0ef09e904ae0748f01025602f43368639001e3a641c68ccf05d610d21d5c4f50e4e2da21c6c0bd1d3203a47808639001e43bc336865b19da1c9c3d140e982560e341b880e91d3618e400786210cb60eac3d1438d81d23a6c3368639001e194c2d48639001e196c07480bd0256231c41c84850afa1ea4360800f1a3606d40968dfd057224544ec40e98256070405e8e990cda18e400786530cb61e8c0748ced071a1c9e31081db103212fc57f45a989ea0e362ca916681d318e4007865b0f4204ac05e866d0c4216a40748727082e05ec28788c707191c9e67b89ce8b533a64676412b8cda18e4007812b0b5226bc3938b3d160212ec8ea84f48e4f18e400787271d36171c16947278c721c9a2d4c639001e1ce474d82d30e7202f4095800f009218e432d87a31f6e0654423847b0b511ce605e866d0c72003c74c87390ea61a64580859509e91d4e09580bd1d3242cc31c800f05d626d239cc12b01b618e44db8727801e196c3d1876b0ecd140e02b80428257003c09585028a6b320c8ca857c8a0718e43299043141a34ec2e08f56825702f431c800f1d323a6c09582d38cda188432d84f50f461d1c691412b817a3a6431c800f0ca615f432d87a30f560b4c14482e92086238c38c87fb13b20e9c281812b0a691c560b891988b530c4431080e312161ce20afc15f0b510dbe2d5831300be186c15582a902020d6c1b7801c8bbf131407187c088bb303c25b887487e3038c45686cb0ccd0dd640d89f108da27d205ec66d0c72003c329862108ba02f41f8872706ea035c17585df11b6170c3dd88cd0b221304235865b09ea1e8c1d58c0a8bbf0fc435283748a9712cc4194375817a1174007854b1a3618e432982e91a761fec4e684c108d6196c3d187a10e7e1d2424a805b06e9152e68d80bd05ea0fc2202c5ab06d642047a3836c87e30fc42a58b131646117420245a98c5e0c442d4852f03620a3c8288e5701be09b41488074880b11ac31c800f0cb61c543d143f185d6152c1f880bd08ba18e400786530c421c9c3a985df080a1e8c32d846b0b8620c44ad8b29011213041208b24880b14342c9866d11ce101420a83032246247c41045df85d62c644ac88cd01122c542ef82408ea714342c9866d001e194c31083110ea610143d1865b08d6170c4189051098221ac14e912509f510162c9866d0496105443584048ea70c442868593001e188458c88cd011206c458a85b500b61d4c3bb878d0aa223842ed47538aea092a393c40b0179092e286866d0ed61e5c3cf829d04951c5638a88371662439c0249129156915d67c785748a970fc405e8639001e194c310848b098a038c08e80b1082618741a58081062226bc2a582a3094a44743eb454ba23a1fca29ec1ab22290fc605e800f0ca6152c1748a0d1a76273420a846b07e214f22a5c54b141905b62458829020a10840b680f88a9714342c982e908ba1fec05e84c5091619b40078c850a960d2c1af84fb09863d5a2a5c2e90ff618e431080970e32104c25b80e91cbd13f6336850d06323be40bd44a58cda143476443ab8e7e0c440df878900be01f41a582ab0552031406f801d07560d6c4178a3721622be2091c36b0a9622b46df87b2817b1174091863905d602f40618be7001e196c3d18cc90d4a1292061c0e3091e0d9405787851b7e030a05ec66d001e188405e8be71a86196c3d187a10ea613f44d7875d1189))) (q (q (ReplayFast.packedGroup 6 0x48a145c0e31f2213ec0ca834b1e1e04dc34a9164824719b4310812303ae09d451e8a47127e28cc3848a428497038c188852f1e1e3f4c3eb417f948a28f452388bd147d042e05e800f0215057e6c08a66821728f40858a468277194c4488f388247164c2ca8a58814b02f4336800f0c42291451e80a5148e26b4085880b061a13ec0ee81d705da0d2c14382751162290c1d383e11c86290439089508217291445e8a3f1d322904793846d13bd02f605e817f02160bac35288d88233038c091410b817a2d2c08c89af021605fc0af812f162e04ec425883b1e3e2ae448f87c305d62364044840716a62d6c5af831b192504ee05e817f021604bc58b84c702e2036c189813b020e3f6c05e8ab91e3e046442f89650c4207cc166902916bd057e05e8b4b0232259431c800f1682057c58b84b908de196c3d191ab1571057e05e8b4b023226bc085817f025f038c022410b817a2c140bf8119001e1884085812f162e12fc1a7848110960bac46c808916a646dc2b041539e3e3a02097c0bd223a3282085c9650c72003c3108b410976170458b80e310be3c7c55c81f303ae13d4145823105d611b440388d9164e20ec8548b3500ce042c097411982a605fc1888125017a054c0bf82930496188441d8b4b16be2ae41778b1709820bac46c808902be2d6c65c811885df038c2458d0505de004c1b642ef81c6122c68288ad0a7a0db2149c0bd02fe054c1258639001e18845a58b41103e3c7c55c8293162e11bc40c865b0f462cd439f87b08527038c8cf415382a633240bf4153849602f441d8b0509862d2c149815302fe1fd458b834f05d62364044815f16a63c7c40f909b16b5056618c85f90751054e14980bd160a2d2c2cf824b1076130c593817f02b22c5c1a7815316a60bac04488d882b30c4424580e302b10a4e05e8b05169618e40078b410b822c5c0bf80e30a5e3282125c0bd02fe42cc650417f817a3f8a074c46b2329034e20a83f4817b02f407480d305d205fc007866d04960a4c7c384010c720bac47a84348497034c200824b02fe26bc05e80d301d20ba43368639001e194c6a185c705de100c27a82eb21b21ff421a824101122cfc2378b1485df2c4c40c8b3c849703a406d8313234203a418980d301b605fc4d780bd05d219b431c800f05d6199c21a861b05562124267835306fe3cec37b8ffc82ff02f406980e9001205fc092c1bf024a037c067876f06b61eb2092c1bf0b5e0494125861b1e91092e0df8125222a186c64b41d38982152a0bfc0d30802003c05e80d301d205fc174866d0c72350c17781d3169a43ac024859109e9074e00780bd01a603a417782e90b5e05fc6a1833505d619b42c9850d03a618842378b4311a6022459f88351566426c0e7842b2315074e2c980090c72188432d87a304961e8c20b81d2866b0024336800f0c422c4c58c8c7b05d628dc46681d7011233e46b942ef801e02f406980e902fe0ba431c82eb001e194c177836f0cb60cd43d187d70e7e14bc062870b16610dbe237894d11a50cd62c9866d0cb61e8c4a684e685df0bbc46641d39066074c55842e98996456a0bfc17f037e0dba0bfc6530e2a3a64859863905d61f5c7cf88d3119a06542378fb681d3034c05e800f052605fc17484011aa63e1c336863901d214ec6a1812b09e90ba60698401017a3a64149817f1f0e19b431c800f0ca643bc82188191a7505fe069817f047a0ef432982e912bd05fe06985af017a0024149866d0c72003c329862105d24504506850d227646942db87c7066a0b5c0bf83d31a76105c4e742d388f6107476842938806034a074cd5307a603a2137cf39049a34aa086ccb5139d03a633686390ca6410c69d8a0d0b262062069c0bd01d204342ee80d309020b4c4b9866d0c4211f40f982cd0fbe003c05e80e9021a1774069848105a618e44b9866d08fa0bac31081d91c9a075c13a826f076a1fd42c380890525161e37c87530c2a0b6472c86a511ad11f6074810d01a612042e343b58ca6177405e80e9021a034c24082d312e61fd4336800f0c42161c0eb823105d61d7c3ae8089076a11f4580895719d62c2a2c3c84f0f320e9c42d884f0652213430f834f0bfd12060b884c901b60c4c75f447d8cda429c5988b511ac22d221dacb1312922c748b8877e821b034c08685dd12e6003c32983b51a3a45042db8d3d1aa619b432986210e0e45021dac0d3021a02f4074800f08ea0d942c3410d8ca6177405e8e990cda043481883b5078b44ec23e83c4876b02f407480d30bba04343298481001e3ea47888d8f0b6e3ce438c83a700b611f41da85c91c7104362ee80bd1d32034c0079031021a3ea41a18f110296363c2db834f19d6179c4ae45879aa611d41a585868bbb102c07444098b2a2152169c7f51a79034e39c8cc901a50a4e31081f305d636d416688930fa21022069c73901a60a4c074866d0c72003c32986211a6e1d1c69e82d303b6073c175878d0f860b7c3ae808902be41443af829d0bba143427d8e5f0856423c58a475d8fae233485388ca8e8f42cc20587668e73034c14980e9017a003c3a3875d1a7a19b431c86530c42231c205894505d2076c4ec89d51e721ddc28785b50aa206d402d872783a20882086cd370cda188417481cf139627244e982df214d034e39c8cc901a60434024884501a61ce40078e4b0526) (ReplayFast.packedGroup 6 0x19148a143d78c3e1b643f843c588ee0d541bf839e876b16d451a437987020cf48eb855e86e30dc42ce859b0b3225c21b8c3711326168c5c443718b3e16844ba436f9e3e15942b8888518da2a6c61288c115d10d6e1ad836b0aca2f7c5fc436b916a309c26a8c0086b70cd42b284d6866b22d462143218b3a168462e43019742446c8b084d518190bd64d38c6f15e6312c5528bd90e6631d2177ce0903f2387a174c993186e2a4c62f8bc718ae1ccc56f41a398e62a844258ca303450a4e14984f484df09bc55042e38c9a1ef42b142d3812e1a44080429390963edc30f4291833646d2137cf1f18e631644448aef04de30aa145c5130d721a04089426f8c46230212ac4ed1c7509468088724815f40b4057424d89960f5a125c60f069108261048176838307040fc81ff1b4d07066cf820f1bfd068e4448bd515de0c84615417f86120d8a097c5ab06b61742092c125025d05b630d834882bf2b34114897a827f08a44c0413b898212cc438412f97de31342709102824b2f9488291028247029c2084119a2424542085c67b08120de442140d78a1e16fc6d584530a9d0336589846b164502f62d48afd096e20b2052c803105d01ce31b846d09e9002e05e8a4b0246002c05e80d710a5002e0528401017a046409280cd0016035c039800f0c421a941808cc910f224143c68db50b6e176c49f828311610336052848100170294200800b017a0334224811900e619b432983c4819b02f408c800b00e6029400780cd08021884092810b0eee057c32988c71e724504125879b036a016c32b850f0b6a1c9c2a840cd814a002c06680728233102c052400b81ae029405e800b02321004529400b8016035c33680bd001e046412a813b10f209bc097413b80163324039412b852201d48af41198256002e06b80bd0ca6046400591b11a75002e05280bd001e002a08cc0a50802035c052866d017a003c329800b02be04645208d3b0c6e11ac27a4119817a165451e400b948218dc00540d780e6029406b8118824b164448641198ca63ce405282f500e7029408c8073017a049424087ec82570c4c09580a4824b12bc33b867b001e188424580e301620d2c09286f10d560b7c022880c824b1fd42ef411980e602f43298119024a34ec2598718824b3a6440584c307a63d5a08cc073014a02f40078653148218dc08c8d3b0982002c40541198276202c25b871880e702f452380a50802003c03986210b2619b40eb8231023202f4092407380e6029405e830310da05c426480db1d7d04be27a8a3f08d62902095c1710992036c38b40738232194c69d80a5001e01cc2008f5680e731fc329834f2276102c0399140824b28f48538a3e82330294007811901c6341430e87f502da0204181865300b60a2c3eb4119814a02f400781191eae048e20080a4823331fc09d815f0916194c31084fb069611d43318a4108261c6473184e12275042e33682ef03b5029605e8653014a042c09181190aba1d6433382ab0a59046608c8f39091e1012091c0a5017a048c092812f0669049608580bd024a1aec0bf41258246042c05280bd001e0ba40718255115a0fc45428fb70d964632091c10b014a02f43298759208612f46a6880a8217029405e81230216046419a80a50246042c09280bd0382003c49f859719222942092c3110249042e09180bd0cda003c310812b027e094440781db039e1e8c16f810b0f3e02f4407893f066a066c2808089116105fe05e8a3e827f02f452280bd014a048c095800f027e28fc188846f148e19b42c98f9109ea06542f8807d018a453a09fc86d062201c406d84cf0d46199c09f816b0d7904ae091812f0149048e05280bd0cda003c329817f0246410c0958d3b0346092c126826f8b2e24fa126c4f5114e18d41a5879b0a2642d2125c6531e7219b4137824d22821e6c2c88ed88347194c79c80a5228a43ba091c17f017a19b4007865318fe410c79c8d3b0b26048c27d8819069618d431b879b0e422902091c65302fe34ec0958f3918fe029405e800f02461e8c32d877b0be218dc3cd8e7d154e29020bfc0a5017a19b40078653034614ec0bf9043148218dc23684f50b2e16448a0826f127d05fe1b584cb02fe43bc06e84a91586126a0d1c0a5017a194c821824b08da068a125cc7f0b26029405e866d001e092c27d84f5069618dc1698a408497029405e800f02461e8c32d863703470f4c52041238f021dac33c8a4721de1434355879f06960654171815e814b02f409180bd04960cd400780bd052602944818c91017a2942052c00f017a0294125829306de19b418881bf0f1201f41a580c506e229940d18a5686e31e241a580bd001e19b451e8a3f0b2a229a1b7c66d0ca6410c79c8f571a76165440c88a70c6a0d2c3cd87211e4d0a4e05280bd0526070643681c1101d0a4e12580a5017a003c32990ef066a3ce47ab824d05261e6c3c787a50ef50cd6522846f147d0bbe2be89ad015a202a12ac6370ca6170c04482548497092c05e80a5001e030c33686211eae16540ee81d704f61b041498f0d10161c641d383c300ce24fa149c6531e7209bc1269141122a1e6a125c0a5017a3c340bfc87906e2057e4d6830d1015029605e80a502473c7477440a5817a003c052817e821702f400786530fae057c044877b151d029605e800f014a042c43686530496)) (q (ReplayFast.packedGroup 6 0xcf61c980c082c713ec0b188ae858f119c060416b870201f2075c3bb10be16d44b1407d803601740168345068e0d2403e90510362184465f839b009d01f6016805d068a0d1c1a4807d01833cd4027407d8032006c1a2874b0b6208e4016805d068e0d242418925069622a419180eb000a3c7c3178467073632fc27d81950182057c1638081067a0314318865d04d61a5c25783df02d601f40fd42c7858e44c408d8f668183439c26d8e0104ca0304311850b0762105432080c50ed2417c04043498032006c3a588a900160c8c871837d1c6e42cc5e1892505ea0cd42b2896306dd0d1e016805d06810d1601680eb02db05b4333424b8a32092c2ac416d8c3a05b2075c05d068e03ac65e805b07ce07dc45740eb805a0cec86e83470742002c00d805d0646438c8248f7506820df40758e271c6e06c486a839d1bf635642948c5881d7002c871837d11662f0c824832304720bd40758e1706de406c2de885f0e9e2ce21a0c4070ccd0176191802d00ba0d04002834510920d242d385e10f210d160168849005a01741a083f7067243741b583450cbe191c2e74345803608ec8568f1f00160d1419c8323000a16cc31790e317863c2c1bf83811eea194418088b3066a128c276853b1c6605ac14e8e250f86148473d834f094e1e5a1b5c05d06930fdc1c085cc86830d04424433595c2318454a8995179214bc61c433383ae0f7c3778231085d09be33b8fad02c905ae78f88a503b61f0c58e8b9f066501760b5826f005a119402e426f805a0dac333416b80ba100c1f985ca8183439c26d8e0104ca10542858cdb0759017602e833500590176016805d0eae05ac687405d805a199c30d90b304de002c8718f1f199e18745c38f9f032a0a74233848f090a22cc5e181650182126c45c841506920d2c02e872f0a1a217a1b5c61d0c360d261a48848866b199c3088fa284df00b4424801507e642cc2f284ee84d74754452885f1a4224c20afc62302bd09965968a4106362aba0fdcbdb17a22f5a0e9c66b1eb5068e1b583348257020c7be407d973e10ea016c07d20a218447d1802d080204aa0d0c5990b3e2e620bbd0af04c900b603e894d034601f4095857720a20aa430d86170c3a06c411e8323056207c4357904d00b60d4c00581a121c6101c1be8dfb1c4e36c40168176834316bc2e4823b04d60f3c2e58389069104ae03e81b120a20aa411e832303460ac40f8800b0256438c02d81d306fa17246fd8db1004a05de02986c903f606840bb81791c0e391470b41d380fa06c482882a9034604ac408412f8b32167c583407d825e102c03e41658016438c075405d839e34042a540298016406c02e90e31e3e0c8c158805f1bee0a742918029048e05e406087cf1296068431f86eb1cbe10640b2412f834609bc0e981b9025e15da0e9c07d08fa074c24b838a8857142c5e5438b93223c7c00585c711660df4871813b03b61f0c2a786dd16c9074e137807d0346207209dc13b176a12dc43040a583a60292137c6a500fa125c13790e700fa11f41c588b3001603aa137c07d08fa34f4137436f9e3e002c311837d21c6073c0ec82df1c9a153c36e8c7317ba0e748538b9c84df09bc1b881a300f601f423e85c70646125c2af819509ae0fb431181cf05be10ac1b78b85073a15841a783b10a16220c5738c2323462a622b0d09917b110ae31181cf05be3a04237869f0bde17ec3e484f508562c5226bce0109ae142c78f846e8abf016c137805f055232fa215c42b069e129c3988b02894f2e4c3e4864314bd09be253862306e2068c03e847d0b8e050c0058f210746073c16f805b081a15740ca857707020e7c1a586d704dd11f6245847c8abb0a6439b447d81c611f2253c49500fb02bc03e41a3836e1b8a0afc6251a62057c5e240af80b63b9c24c8483088a13ec56980a7094d01f605785c7064601f40ca81a7037206dc459805b00163c8411c887d21c603ac7d681cf03b20b7c72681a30a761b5c242834b073e0dfc2bb43f194f20fc22a7c00b16ad152e5ea8b9723b2301229ecc4f181a2e746cc8bdc8a770c042768e15203629e438640eb95c22a5462c82a301d50fb63358671196e20ac563806712a901f61f6805f0552016c110822503de01f406f85e3080e1c7a1f6c07d0a7602bc2e38323001621f487183ed05e914ee762873687db3c8435288b31dc2076c3e1805f055208e403e80df0a760fb438f453b86fa17246fd8e171b96406c1238c93133914be3998c5889372b54819898681d72b840c889948183126c4c040af8b8e0c8c0718f0f0102069c0dc861d0c220aac005811d21c603ac4568d151d3e09cc060852f08f60d54057452f860213b46ae8ddf1ba237240938869111e33fc438411d892204743458e9086530ca430f884f15b2216a1faca790de90e761fa839c809b188c335846f03b60d6c3e1843b009a18f431d8a728a5b0c3c41f4501869e2c6a27dc449115d139e72387ea89af439c4a190e2898f31b462084dd17fd126e5ea819115a1120656c884488fb45b4040446f8c46341a224c08305310fc60ed87c30c2a0fc421acc4709ba301220bc9a7061e222a208c5bb187910267c88e8110461a7c1a78bca87db186c30883ec880f0e0485e43f58c2615ac2b88c5486b70d6c09243d78cb613d43d1876b07ad0fc653c843a87c3261c4c5894b1356) (q (ReplayFast.packedGroup 6 0x18d40af423590ae13d2119c4030149089642d8d8b109d080e1538f890405058e21e8ea0814b008c05281630117119c04540a581120292101c2a703f70c9417240a5804603dc01180a302c63a8c0668be70b8e26440fd819508023c7c05282031f2211bc74084330855080e78f86210406029410ece7f081107ee01180a302c63a8c0668be7132215ec06284010b8e080c0fd850d0a162d4a101c8251e3e188437e81db039e07643bb87c30e821d440d88203043a035c594421d8c421bf40e7874118522174601836315d9080e6388c3117b6223472a8b9a83f7171c78f8621067e02940e7870705be05ac2db85bb22222e320d8cb8f17fa412c5e6416d90b611ac43b41638112008c0b184f90b8e028c78f8991036205b42008eb282db05b427a41b18b8e028c05e89911e3e188427a81d9192218d45c9822f0362319c5758c270e12267a0b1c0231d46058a0d8cc5518be2b8c4cb8f3118b5068e31a863316b105b6648863516b10596285855082c702244c880a51e3e171c01180a309ea03dc412415f9a860e9458a413387561e8a093cabf06122102065c52d12d102be311870081572d741208968811f0d3c66e911080fb2d5c584834f199501e625f8e6480bb05fc59c404d809a392a029c28d043d013651b84810091010e19089a70b322652014c05d12d1008e01486930046016c02181b91aae01e2021c0230816008c20180ab00521a5402d808f06260c4405788b30606215c021800b04de01340d1816d02c616fc4968888808700a418983230622008c02980ab07da1a5402d808f10ae02bc45986850c5e002c1378043034e0b0c03e864d043a1c8203ec2350606076c3e1853a808700a4188802300b60c4c0578695011e215c181832300a602ac1f688b3001609bc0ed87c3046e010c06581370c3614ec02d8f2b00f9032e00383110d0a18bc16280df06e6108c29d404380b6008c11081e100520c4418980af0d2a023c42b83030646014c1f6816300162c240ee827b0e420fd42d980cb026e010c20390108197002c06780df003a0e04125839f0742119c1e1883f00ce0f82055c02906260c44057809b8016438a03ec22501ea359203cceb1197d014e68a90f100f1009e04d86c8804700a4191831106260ac40f8802700b601f40b28497092a057c08284ab001617241be90e31b62374c6f080230156014c36486df0196049c0998dca82cb00a41818313062201f434a805b011e02bc35288b300163b841be81a2811f038c7da848f020a053c837407d80b600a4188807d092a10342ae82c920e501f6014868d1d2e1a94013834b06220c4c18183771166023c0ca800b1dc221f403e8b5c811f00a4188813e804f00a41888313015e016c0b285c900520c8c00590e306fa389c6d880271ac60c443498e6913223c7c04784f7060607c424a80531c621b34101847108e6113421883f502c5059602d8029011e06c418886850c5e059416184950b123e141cf814f0446117c2a941b186220b2402d81658a820892047c0290d2639a4191831106261a541818165001617244c8837d21c6358c0d180e3011d068e00590e31e3e21f402681db02da1f0c36e816282cb00a43498e6906220c4c34a830302be002c78f899121c6023c17a88b310fa058c39083f082c7002c5b2415f80520c44164813f80b63e14112412583ee089208dc15d15a5023e382808e81d72b84114899480fb3c7c8d78164809b2f544528bdd179e1b9c4c0402d809a3ff2014c0290b1600b202ec3071579013603b8083023500a60168849009a2534026805d0d5200a202ec35711d100a6016832300ba013400d823903460d0478f800b1152103c0af833504de00a41a5833b06720d4c78b8bc3027e03ac09281630a1601f40eb823106320ec42a28e291c2237142c18247134504fe78f83231c6e385c6e58e2d203604fc0b685490dea09244b44029805a0174026800b1152068c00d82390682103c195801503e2100c191815f04de0cd478f8bc300ee06c4075812502c6142c03e81d704622c241a787b51c1e0ec46e18195005106c678f8e271c2e1f2480d813f0c760d3c49886f4834700b4026800b1152438c26d84570806111432f8483102e119c3088265093a02040ca80c504d63c7c23389e9230505b65748163933a31946368c410e662a6a092cbd5179e16fc5ee40eba00a2bda03ec85f0b7e409c4d5404d80fa0d4c02e807d005a006c0b18805068e4374163816d009a06c4174404d80ba01f478f802d0036058c40289910646437411982c702be0d1c0b680eb03f607643a881db0f86002c1be8483067a43740fd8805077a13b40928e2b1c66389470a83e30a8a14a4290872b009a334c6138c0118860cbc7214125824a068c2da8c93185905b640283230d6e38dc0b6835b09da38d20b6c37f090605b48d342c7805a437403e801b02c620144c883471e3e002c8718e0121ce136c28586230906099432082c7082a0b5c07581fb23063db472f42d7805a017403e800b21c60d1c00d8163058e437426d800b21c620142418265082a380432090e70c46142c11983450aca0eec4c88f1f06b613b470c85050caa0b5c72f4345893238f20fdc16b097213a461f84110df505b61e5816c827f2f5409f8ad083630ed45a5416b83f632a465641638362144203ec02d216601f40b5839502c5) (ReplayFast.packedGroup 6 0x2c6213bc66b0b3e18840e7874104ee17f21ddd0a313990ed628582df05e6338434f43ad8f1a3bda047c50b04ee032404743ab83c63eea19bc34f066d022e35f8c91033e022a148c0c90da90a0e14182908747331422987a6811f17d404742c5854e0b121cdc67323090e5e20f9186871314fc3054377870e109a1b7c66d1ac10d8e31e8c208587188c29242798b2624820abcf6b161104ee14191b4811726344bc88bd13050166045836f001f022c862800b011601640ab8653191619b46ab813b04f2193c0078f5105860d2c87783aa8587355c0b8839684f3022c7a8808b1aae25cc0ab8d530016003c1a58d3d00b23cdc07b8389066d01666ab8c8d03c60162045c27901160b0c06a810885870d9413c41a38ca6400c75c81a284f30b0c233837700160d8c02d80f704f10d8e0ab83a285870ddc045800b05860d8a1bbc3770736002c0ab8e4907450dde1cd85ad00163444005800f02ae03dc1a5903106ed0eae3298f37114e400a1cdc36906ae0d8c0ab800b07360e8e07b83888737016c077903504410dae02d806086c7055c8778f1f1dfe002c00780f7104a40c427a41338266196a161d0ff21e601bc06c85028283407c236900281170504045428191ae0bb44ea422789ea324456e41a38ca6322c80f9003034601ca01bc037069105ae20e847b188904b67fb89d88117055c09683ab074a209469e808b001e18841b583892106142411383031e3e076c3bb805b0e6e088414081d106c611ac0b582c30aa22f32113c08b02ae0e940078d3d104a04b41d5836b0712420c284877506d216b431081771a2e089c140839b08d6320c0b58fdf0a620b0c5e9439b87360d8c6448839165232ac2da8af120e90e6e335866d180d0d8e19f8b2906c62c9a1b5cc79074613d41cd8fde834716547b5412d82ae022c09683a5001e0dac0d143ab9fe6166c2c88b0487370cdc1a58774866f188419b87a30cb617b44c443378e7e0cda0d1c3890735022e005808b034603dc5f341a3801e055c04581a312e6215c6a9813f0745068e8f7800a8117055c24a840b01160e941c4805b034604140598ddb21a2099a1d2c0f70015068e73a87368117102c4b981571aa6003c78f81a301150e8e329907c873734f41bb438b85da24ca1c4cf3708d6407a1bbc6531e6e407c6788c9d0f25035630c80d51e850dce4eb893d1e62271a1b1c5b70585039e266801101ce3ff209dc36305da04ea1b7c5ad0f390d8e1b189390b4627aa1b5c34b10fd0d8e2cd859d12690d6e0828353829e03e219bc33703b50d2611d8176868f079419dd03d1755055e19d800a829b3c3c34a915a80c723341758a3e8057055c3f787e100560534031434591ee066c4c1434182ba433a174c2e911b90cf631b8734867715ec19cd10d13490cd60208f04865f1a34040432b865615b45cc8067134d0cae5c8806713390c963f488ed00ce2272174c2e916c10c865c58c1d074e316206fc0cf01be007212fc29b1d1100e601c825e86330c645b885a312fd0c662ce859b12d90c26693872285eb2e3c2cf8c5085d30a0c4b442d786961ac2164c0e31ce10b1e1638871096a2142163c4c3096e2dea162c0230a3d0b0e31087028527066c237427b804623720f5c02303d62b6c8444277869e418a137c1bf231d0946706831100be06ac128426b980a311c2348bd4849306bc124413b8276226c2d188ea849314cc6f842378cde19c44a741b98ada2212052c0a512ee166c4d341b78de6117209dc59d0b362262085cbc1069e2e0203ec4cf04ed008e03e91bb004502ae81e8cd8811320fc1848abc80fb042c0db807d027608dc01180891b6e02aa09dc0e3037102ae09d80aa837309ac04480231b6e15ec0dc8043032a171c124407d880601f2135c04500f90996237850b16ad09264598f21169e04ec5b08e7f1fa108de47a807d80fa06de7518022834f2e745ee8c6d18ea4554627410ba172008a03ec07d01ee008a075c365208d01f601190b9011203ac1d180231b6e3c2c78f85c70d4a2d3c459807d08160c040ed81dd0f8609f429e81b7049101f604480231b6e03ac352807c81d7038c0118ea10d1a357c0118db70af606e45c381951e3e171c044810b034e22cc1d1840b060208dc07581db03ba43543e1827d0a7a06de6d58b5c834f008c2bd810b011236dc0dc8b87036e069c0ca85c71a7e0d2c20582379d3e3c7c5a78623046d042e04480231b6e15ec0dc810a80fb171c78f83a300f9092e311844684932ffc5e78b911b323102123cbf717921a7461c40eb9e422e2c440899501d6094a120c501161103ae0758c5884732ffc5e78469188101f6459807d16c108de73f823387621b5c2858c64821702f4055cb61169e02ac5ab407d969e01f458d40a58b4616745cc4089811236dc01140898d4a0222045c62109ea196c03188730f461e940854089811208cc01180a5046e08e4011808b014908e64128023014a038c2bd81951e3e13e45c380a3052644745be8fb708b108de20e847b01c6058a052c02301ee008c75180a4846b196c3d1873f0ed63edc34f8bfb171a3d045e540a58046028c5c38237032a3c7c2e382350816029211ac8250c42215c11a81d706f608c47c8869f17f601cc61e4237804603dc78f802308aa0c0c153849d170e028c052840b104a2f9c11a415f8c42077427a827d0be2))))) (q (q (q (ReplayFast.packedGroup 6 0xf42734255809a3e84071831108aa065406280a301ee096a063c219006102ae0ef8f22809b03dc055840b009902ae186865319e2407c051900308da137406380ab1e6d031e0518415067902ae2478254809b0134200804d092a0c3480f80c70146194c28e815701d23cdc262840d015602b40e5c31502f703748d040ab8a36193c1f084ad0396403c0f282e51d2a40e2026c30d0146407c31b8653200611b432d87a10e921e8c39f80c7009a05ec13c8f3701560d74673869c82f7132c2478eab0a36104c1b681e508b640e2026c30d0146407c31b8653200611b432d87a30ed6031c213804d02f602b2186c0c7050303bc7d7917d0755097e74d83e3043b3e441f940c7818e06ce0798e508327131412240c781ee028c06386532006407c23688250cb61e847268c8b19e235e42df828082f7322c7d986aa818f2684063412f8d3e2c0c8ca8b14818f031c18a819317ce2094051865b0f461ea43b586c1025e01c41d1859912ce065436c8fb716a504be41280a307ba04bc19b8418818f031c0c980a30806350c1d9859f02f5031e0c98be7104a028c32d87a30ed61cfc10e80c717ce028c32d87a30e7e087420341938366039e6a6819280df01bc07341b384b202b40d281b3048a1a4434a825f051e103c11d8e8884bf09640568195061a0fd212dcf9917ce196c7db87a30e7e2192093c70b218e2c7a069c0d30cb502ae05583750146194c80f90031e6e18dc32d87a30e7e431c10e8cf11922137412d82bb1e5a275a055c7e505da1efa042ca3710d61b54093404d8ca606540518425084e3a8c3578857010a163c5f3851d009a1afa042c3111d460a9c31784d10d2e02ac76d825f010a3b5c1db8004884f194c0ab9003117a3cda212c27901c63e8213cc653032a028c80f900304f2322a1f1c12f0d7d0f7633d86770ce6108a1d1cb431632034c59442b58c462c541f18b0d0a160ad41d18797089e11441ee43a38eee1f0c1d1442397ce04ca20cc82501462f9c4e58411a32a2722204c66f13c50f8e58a849f16190e6e27a86bf057a0e6a19bc82501462f9c32d87a30e7e27941f180e9218e0aec19b43e3962a2c741f18b18843b350c2cc821d13b1101e6a18c7917ce196c3d1873f09ea19c450d82bd155e2acc34e8aac843b20f459488151631031e34f8839018e1afa0d8c62308de073c10e850b0e8206c21d9cd3d015a06544128be70a6a1afa0c9c31500b63c1c2478fcb06ce0d5430c861d08423ffc8be81df0326086c37083f085eb14741d9831f0a16166417a42598b5e132c1af805b091e011404b839701a2186430e836d22fa077c10d82591e350fd605681951d36028c19b8f910b3e1afc1f9cb2708da2d02186ccab04b620e424f830c82a70d2c0a943f1891e03748ce43ed961e12c458843e7839e3b2c23743e38eda1ea43608ef686eb1d0c176837487c3006c67740d781ae1cc2149c5a105250f7e0fc869a86b3132c24783588797188c2d0819f1cb508de31181db0dd2286c0cf8236874b1374835434580b6046a056c059015a2c041a28059015a01221a2c059015a0d1401183cb074a2ee421283cf96a2028c648917f01990f2e2ca80ad00b22d2a1a2c059015a274c5dc88370ba62d2c17688d5001618841d58b4916620dbc5a840ad815a0c0c0058455068900de01b8f76878711b426e876281d318dc074430d939a0c34418434598f202b6005834522fe34f41a2800b015a45fc2bd80c501460e941d4cafb16161b5457c4345817a0e9400580ad1ed60eac4128345014620b457f89c915f62c0c236877b0f461cfc40a8af9091e0ea4583859909ea19bc57e43a98e6e0a3c6fe819f12ad0d160568f6b0016028c1d5840b066f18845858b03160e19ac2cc85bb0e0d0a464168af913922bec2ba80c9231105ee4168af913922bec1488b0a81af0ad423740ad815a3a6c056800b0146035c011845522fe0c4407b8be70b3e0cdc64883450d7d035e05680d7074a05ec5a3846d165905ee00580d7074a167c0bd8add014601cc596417b8016028c2cf80ad074a2c8431b8c1309e9035e056859f0016028c329866b074a05ec06b8d2f00e6407a06bc00b0756167c310866b039e0b7c0ed800b0146035c0398b250d3e0eb40cf8b2911ca256a06bc0ad0b3e002c0518c910c4219ac0ed87c30eee18cc5908b3f01ae2d020bdc9d100e62732056c0bd001605ec1d4917f0146194c6788841075645fc4ee840b16b22d8c5af80ad0f1a24521d4c17b0016167c05180f7163a0cfc19b408f8046167c0518825011e272c58a850b08162c642ba8b0f0cde11bc15a852a811f167c310833708d62734418808f164905ee005817b22fe34f4005817b01ee19ac2cf8621039e1d0416f80a30af6031422a8311004615d41d4827712b2423458b43a991b2429c4664277869e0ea20bdc0bd04ee1314319866b0b3e002c05186530c4232440ed81cf03b2119c3c682df02f6322c7c884fd19ca0ad420589d882f7002c1d5800b014609dc2cf80f7081619ac31081db0f863244233863302f62c945aa8b531fe22cca13bc00b0b3e34f4051866b0c42073c16f82770ca63cdc8538c8a84ef002c1d5800b014634f407b827682f719ac0e782df03b2131428587010d3e0d2c04b841302f60ad43fd89c3139e05fc4e642778cd618842cf81db0f1a102c13b8b151dee) (ReplayFast.packedGroup 6 0x54e1a78fa68263188c36b826b01e504be3308dee81af12e44ce85a1025d013607b802b009a035c01190b91d8e2d141408b5716ca3a3426e8b2a81af42e45b0404da1720132058c19f08dd013607b8061009a008c01581530b3205b40588a1518822fc42b284150c8237bc790850b01ad02c60a9802b01623c84011802b13b612e42cc862303ba09f4285856508de00ac15e813082db1664015862317822ea45e78def17ba02ae32085bb015501d60cf82bd00e9054e0158b60809b013402d82812176112469a414180562c6a099c4150c821cba042cb45163619ec09980850f262812099c2bb02631a74595412f8c463fac11c80f3866617cc2fa872d0761026633585bb02f9013601590b9009a0a040308b6116ae2d1407b8098816300ac5ab40ab89ba074a04ccb2b163645545844085942a287c4fd404d805642e40308241009901d634e8986809b0184063802b004642e4763851d026203dc5e1804d0472151c84d866b181a313c2348bdc809b013433581a7181901365e18623009a075c0e7807504621d047eb8565179e33a451140759786188c0ee833305122f745e08b73074a2ea2030c075081601d4042805b0116038403081928117122c2628d050162107c1b380f30a6d021603a808501c2016c0c981df1f0a088a042c48b098a02c402d840d06ce021411f4075825e022c09980e104b20504147840f015601d4122823b01310506097808b04b2123c7cb802b01ee008c66682811d3e06843118f2103b21d44726837d16ba1dfc18081412016054a030c1a500c1054e1d38c32827f063c0bb4133825e04ca045c13f091e016c022835f07a60e5c045826682a309fc126414196ee2e04562885120d22dea09fcefb134200ac09780231aa614740988e9f0266022c790862303ae08c4070805b091e04fc0ca81cd003603dc133834b0465022e06880e1011504ce02d848f02a10136311804d0e022672098c3710cc209ca097cfcb01e6391c1b38f0681e7077c19d40e9886a31ca026c623009a1c0451140e5833e02f631183e6809b16845ca403d8716225a01cce5307d900ae07b802a805b233423588ce805700ac0798d34805700ac051802d007200f4751840b004634f405681950262188c026816d067e19ac74087ff011e11ac1a78afa811f20bc4ac8af91ed246d2026c0ad032a147419486be807b00ac098802d0072028c026803d1aa602b469e81950d7e195c054808f052102a6205805b0a8242ea01ec0a3005a013401c802b02e202a424a805b020a03bc06c808b104a013402d8171092a0414062840b007a1ffc196833f075219ac15a846b069e1cec592403d904a04c468f87a30ed604bc01e89cb1b162722045c05b011502a601690308117193c0f187bd217602a42ad404d8ca6407c0ab80e91e6d00e601580a300723a8c7cc8be7026202b442b865b032a1afc11287a2807301340ca802b02622f9c051803921de1afa01cc0a3009a0654015867b00710136051842707562094015813117ce028c1ee865b0f461dac097803d009a10441a1404d81460f745f3802b026204cc3be866f08120d3c4f9403d8572067c1cd8958807304c45f3803910c61afa01cc13117ce022c5db863307b900b6015851d0c5a00b424584c50072008c153917f01c611f45728d0501621a34342860f21ee0d040fd4039805a102c016851d005600f401780ad1aa604c4051816f007203140264065994e275a026c0ad032a354c0988623017a3c7c0e7846f1d1e17ec28582c113a900be262817101ba00bc45f403d805a00ac01d8316807302b40ca8e5d017a054a016c02b014600b401182a701ca3e648bf80e3032a171c04086951e3e3acc09884f51f723a02016c62d0056028c28e804d091e050401681c700b600c401c840f00ca054401e81cd00360604133822308820b420a8c10501e617a2032c48f01ba019201cc02b0a3a071c02d81950262028c85d90ef00720fc474d821d0d7d00b60a0802b00590506247802b0a3a1a540a081c7095a016c0e68181062e123c06e8fcb020a05445d54141809a068c4128695060600ac0518653015a3c1c1b3824503620dac0a041a38d2a0c0c24780a30c9e146c78f81a300b6078c07982230ab617146b241b18262196c3d18ebb046d013602686950606194c015851d06e2028c11a80ad1e0e0d2c1b382450362400c80f815708da12ec31b877c8363123c02d81df0362086a11ac04d060600ac28e83710146188c0ca816f104a08d47838fcb0696104c17a82310f52196c78f83f31d02129475e82a1158108d60ca80a304bd06c606e8e750209013602686530056028c28e816f015a0eac7839003203e0d2c31b846d1d6e322a0b7c1c7018f016c7c290ba809b00ac026819500590136015802d091e00ac28e81c700b6013408280f30bd23c1c0b7875b010b077c14c8222809b028c015851d038e016c2478371018a00f406e81cd1aa63a6c00d83e304ce0d2c740866b009900b605680dd099a3c1c7e58f6706ce1084016404d96b2142c34f846f0ee617dc16582c1142e11b4503402b84aa1004051804d1f420c4422a80f70872033c751825b04aa065401e80c5054e18bc24a80850816209428e8925046a00ac19f40858c9e1ef41c08379018e40e2015c66b0a3a2494011802b010a06c212dc255009a0c4422a81ab1f42)) (q (ReplayFast.packedGroup 6 0x4b40268f37097201ca026c065000642e4801802b033a03dc80f846d014618dc32d87a50c42013478681571aa6121c6794073807a04b42ce9003203e11b40518cf121de3242032c0f7000642e401590031d8e25a45a7807300ca0ab44cd8c951636100c0ab85a3010a276c0ee827d0b4a40742348793056e3e2c1a5864105162d5a042c66b19e101ce8018ea509723d4a032d0b90006019458d8c9512d22d842ce900313b63b1c80e8b3908d213540be4065a172000c4b4829705d200ac5a783651e1a013441f81570222019c6588cb302b646d2026c48f1e1a0d942d58091099612b41e48150801f143c1df4003801e00ac59e80bf01ee01940758039010a019400780eb0006028c5f38ecd02c201341134065801e00ac59e400f80e602fc07b8073010a028c00180c7001e2d645038a2f08da03a468f400f818e02140398003014603bc25e84b90976003c0328eeb13e2200406a89e081df19ac0428073009a000c41280a301d62f9c1c640c7810a01cc00188250146031c4b58b2d1e222d8c2ce846d01d62edc11340c7810a01cc00180ef097203ac3f180c7161903be335808500e6000c41280a301d62f9c077804d09e903be5f38d1f0f4239341a182bb0daa2faa074c7a30f020dca007c36106ca218a001c62b0c9e3ebc6688f1903c6144c7818003001d031e23680a309ba1b142dd80eb175d01ce042807301ee00ac0518b51164611b426e8d1f0f560a2427f84bb08062c02039c085014600ac06380f716a2052c0748073097a12ec34c88371a9a2c02039c0730b3a14e45fa846d0ec501ce335862103b601cc5fa83ad17e503a64c98997130a289c4c74085810a42e45a24085810a056405fc5a51a21021607b90b9010a276a001c2e50fb2000c05f82dc810b056407481590c4e03ac85c8ec70109035606a8eee81d30eac7d780ef0fb102161be80e9097202145ec898117522f3c5688bd51af23b0c79840e986fa3b8479081db03ae064c3e182751fde074c6bc84c701d230244c38f3115a903ae247816701d63ab47d781bb0a2606a4812419398e6406c0c98c6c833b235417689d28327143c298417d8cde110a0b0c6370c6a2fb20acd0b9025300ac5a740758e0e17642f985ed0f15017626e84ff0cfa3312026cf871dc500ae0d980f700ba01347d080c5217200ac75180e3168a2cac41f8b1b157a1a7439e91811671013607b805d1d4604a40ce819500ea42e4015887d01960134311851d1e42064c4b4816103e62af4152870f049d01d628e804d025205640ce90b90056017475182a701c601d4276830102fa00cc10a82111aaa36a20ced0b90056017475180cb009a188c28e917f1e42064c4b4887d02c223740f98abd042208347fd4159825200ac02690b911ba15a45ab4129809a05640ca90b90056017475180cb025221f47c88193a17200ac5ae4129832a3a8c153851d01c6020434a812902df0cd403a41299d4a3c84065812882b342e402e8ea3005645fc43e80cb009a23744b4819b1f222d72094c9690b42099203ac64f0e3640fa037c5c906fa388a02ec02b2172276c03790b9009a00ac2058b611ef642e4026802b00de01742058b610b3233c4335815902522c6c2008157097e0d3c03a82b905760c7c07b8771203a09f420a82768253102c5b081711a9a3a640948157203a041c59c8c8b09c20f620acd0b9009a00ac037840b0a3a056206ecd4d005f00ec017407988162d82037d0b900de00ac4ed406f81ee00ac85c8cf5009a33c4335900300ba067480e80dd03422d840b7856916ae01bc58d841508d201e40c9406f862a3f2c03783471c8d06860ce857302dd037602690b919e2407431e802b19ea19ac02e819d0c463fa44b485a102de084455e82a11916143412782290dfe0f2c16f82f71bde03747d2405d81ee013485c8cf10cd600ac41f8623203a322c2c9805d1579067685c802b13b6013485c9003005633d464588dd033a3f1c7c841938806055a0becf210c461fa4464892f11fe249c483859302fd05be85c804d005623720b6c86f0fed05660e38fe9052e0ba46fa40758b3e0d3c03a41539dce27520a0c5990ae618ec2dd83b50f1e176c10283de826718ec31e88fc81e7188c0794131854e3aa4071832e8217136448040d7860a276a054cd390db1021662784b917b90186311859901550136026840b00560214026817516ae2d840308b1b16ca1cec1a780a8810b021402640b18b4202c2054c4011611021614080a880eb188c74081cf057a0b7c3a08158809b0184011802b009a198403a8ec716362d1414782810e6e03dc5ab81950a1602141a7840301ae27b2042c67919b6021206bc50b0cf619d41598b0916560d3c234813280eb03dc026866100c200ac03a828f05021cdc0ca8def1636042c62780d71882142c335824b0b3e100c5c0410b82a60a3c6f78737032a042c2cf8fa6825f41746bc410b8c4603cc2348239181a142c335824a80eb01343308061004600ac0a0812f00ea28544c58c4f0b42067c335862303ae08c409880d78806042a03ac02b00c201340118661028204bc0b680d700ea276a06bc661069e100c0158b0880eb008c06b850b1f5a188c03a866b181a26ac234819f01e501d631181d7039e08c43a08075076105b60158061009a19840a0812f0c4614741d5819502c23c840eb82310262) (ReplayFast.packedGroup 6 0xd601280fd006a03ec04e400b8016293a01ac025064603f401a80db0382045c0508d9f041637ac7928db9095604846eb40a183ea0b640ff8a331b2e095c6d182f90956364204ecde303fe364a01ace0303fe36b2013c3230f76438c3694025804a050c0f640259c9e00d40c48f3906461b6c79f8f9f01ee1eec04e8dad004a079c00980170036062c3d6831104c23dfc74980ef0da500960128e1302f2386c60c8027040d027679c803503120c8c36d809d1832079c009801b0f5a0c4444b409d83ce0284009801b052a0c443d64035806a3ce404e821703ce004c00d87ad0622355204ec0350646027406a8205042203dc10c8db281ef026c6fc40d58646026c70d409d841e085470f4035806a035407b403583da191c01a809d1d220a5c344868d0aad03de07b8109041a081470f4109843237cc1088dfc81ef369c1088db281ab083c10582151c3e085c6fe40b78a1e16fc045c59704520a8c045405f80022662019c033090602dc084810f0c361a4c02f8072816f00cc241836906ae02dc34987ad00e502de1b48033027203c4299400f98de2e640078c2e806700cc1ab80f11cce120c039403381e200cc2418533016e0e540398e671afa3cea067c635019d023679089271156230c495892f1192164418280d480d708b4046806a81df127408a40eb8c4616640ec40e98b6e19dc33d82fd07ca0b342f787cb0c2901f6402836100f9039e20d8faa81bf18fc18d879481af19ac311828281ab18fc18d913d0de9034e00087d6819f190c31d8aa8819b000469d40c9800231fa063c4dd19fa35e205fc00107762caa05bc5332169028e48980a303323fa449d40a3923206644ca409382da21bc404408f8b7618fc726822b19260b640b2401f81c6007c08e408b86360f9203fcfed0535007e30e860f003e020203dc0011a3501ce0008f3880df080410a8d9c80a3024c02a40498002002a020c0010add00c60cf819b137e008c461400586460012016c4911f363dba015c0830535007e3468e908023005c00881cc80071334861400181ee26840018023005601ec14b802d0c9e007c33f868500a21154020821900020ba405180308083193c101401f808200ac016864f00060a9c31786b9068e037c25187870c9e144c153862f03ca1ae405b801f06ee1aca020c003054e0204349802b026e00b43b283571a1900ae0018ea30056038c062806f03660102015c0031d4601bc03981b300563e8460d804911e22d3c051837b132201fa039c00300460a9c09b802d01021a540b7406f9dce00b201ec3210ea900b60018ea3000600f404580bf038601cc01e8003017e022c03d8195018e01bc06480231a7a20940518621018a033419f866b005a0ea43ff808f08d6256c09d8830819b34f4066865b0f461cfc093406f800600f405f81c3011601bc039c0cf049101be001803d00f602fc0638d15032a42e4011829705d217241be8f2100de35446e08073064a0cac0dc40cd9a7a216c4be8c911639031e0458003007a031403d80c9019a028c412840117ce196c3d1873f018d033601e808b000602fc0e190b900f6008c067840104920a5c17485c906fa13b41808e208193022c0718002818f171c78f8d4302be049c58b859712b102fe0458003067200f2055c625236a20fa048c6b50b6e32e2045c003007a0a9c0408693038a04da03fcf9909e901ee18881bf08a9010601588f1169e028c5a88b230daa2c4a01ec03d0156102c0158b4f014620dc59e8b51164612f41e1403d800602ac011802b050a00f47d080c501c604a441b8b511646031c589403d800602ac05f802300f606540158961052e0a1460d808b0082125401e82ef019a2d3a01ec8fb123223cc2358c1b050a1f9c48d891911e6245c09984c1007901060158c1b0116008c03d81c900fe0864020849504cd022e459861f00460a14478808b1f322f9c4c884f480f700ac0118961052e0a142bd910d018a02440648de903d2090c200807a819323ec3f3891b123223cc063c4c10da902462bd80c50056187c478809113220f3a05fc00300460a9c8bf80e301021a5424784ad02c61c6c30782028157192c32f800302ea00ac09888f116a22d2459e8b23169a2c4c02ec46900b9024661c8c5318c2091c5fb8c5d0d421cf2045cc3918a631845fb8c5d008602aa01ec59d07ad000e01e91ed000501662d68517035a040201ec03d005606740ac403d81ee00f4205808b000602440da80588123000c0158091167a12e425e8b1301ce20da048c08b00562c8c0518b3d07862d42045c08b007a2e94001408b807a19840944059a0e2016201ec0031c9200f2042c0d719ea271201ec02b007a2d42038cc5906421b9201ec02b000602140458b1316462d340388281169200f4580846b0b361b42045c085098a00ac0ba800300e2039c04580e1048a06940568b4e810b42e40158b23167a2d3c59880a3116d01c62008003050200ac042831500e235345918b49167a19040ac80a317ce034c589408580060a0485c802b036e09645918b490c822d3c051883717ce2c4c20a86c30192274a001c1b3000501ce4d3888b236a2e62032c3650a9901366348c75185e2e641b78c6e807b00ac24b8b4e800700ac85c800300ca028c0ce803d01ee407c31b804d1336100c04281570b4643bc211404d8006019485c80f72006))) (q (q (ReplayFast.packedGroup 6 0x4015801f05d6060409b801321c600ac0f880011dce07b2009c02b030203f401b8311000207c419180130066007c17581ed1dce0ba46d24013806e00ac01981f10002085c0f38013003604fc3d64037803e04ec4ee863f0066276417589db0056074477389d50ada05644eb402b80020c8c00f802b05b207e4100803303e201bc3ea8e1c805700dc02580b9006607c4000802b064e00dc025801f05d6000403790e3006e012c10a81f1017200cc647802b052e365409d8483092e017c4e684f313a2277426e8e0a806f04ec0f8803700ae01cc241849713ba27344e884dd09da382a02bc057006e007c17580010176120c19190e31c09015e01b8da1003e0bac0008dd901fe03f46f28dcf0646047c70290e3022e040c0604037806e01a400f82eb04220834019813b03e2276c5b085730ada2d940698b570cd6030c02b8cc919a20b1458d89691612199c0554069806604ec034807f8932013c73b86110d1a03f404040379b2a02e401b8033027607c414b802b00be01a64ec856d02a5017e12e8001035606f424183db0e3d00de01b806f003e0bac00090e2806f02e401981f1000201fa019c40b0066007c17586a9169e188c01b8b650c7e19ac0f88001168a017c58d80690626036c7cf8667075e065414e90e3016e2d5c0f581d50a1615a46e68135165612147018433085a337a09ac41509ba139205bc0010c120e1c83d815680d31aa400f82eb107e2af4354801f05d62d145b282ff0269017e00f82eb16ca22a455e813505fe20fa01bc1f10d5201ca019c01f05d604ec01986a913b500ce293801f0d520bac4b48b650b4a00cc3ce8b5716ba02dc55e4033803e1aa417581f1000200dc02f8adb0646438c019806e80bf06bc02f403783e21aa40ab801f05d625a45b2866b08162d144cd889f163600e43338625006e20fc8978fa6803f007c02ec04900d100961b090b50c1a013a00fc0010932017400f81f1092e120c73b804f0d1a184404087b90049017609d8001028a26fc7738499137611144e089bd028226e41c48483092e00e44d889b300ba27420a2c1f100f504fe1888296803f124400f80e30c1e1844608413b827604fc27b82e7000229440008fcf1dce12645248483088a10dc52681410ada291c71d83890f7104fe15881f1092e043a09dc1f1026104d60008a43026a0b9c4e78b3b05d62ce4773849916661bb45988141088a2cda09ac2eb16723e8c0ca82e7139e2cec1758b390c2218343338833026a2cc4137895d0cd612641c4844521922c3c59b813b15f904d61758b390c8e2ccc59d814101931aa459b40ad8a8615e2046c63f18f901c6187816480a727b44048067127501362c88cd6806f11a43b0401d8192051450e401788ee3b92004c3d300121074884801717c61fe435886911afa007401b805302d6016402681350305014e348800906fe059c1f0804d826a09b201bc05b078a005c5f1805b00121a4400e87f901a245f43ed401d803a0e0c00b8be30d161074358847507a607dc0a48908803b11dc00b88270ff1005e00e8355083a442400b80e32229005e74c847707a6005c0b6801d06ca0d2c20e9109027e0004004862d006e063c0c681770d121a447da80fd0292088403940379d3631e478f80ad0c921934231830919f62d5c0b480732136016c02690a1051e058200bc16d003a3a6400b864d00e1005e1b2871d08fe33ec74c847707a6007405682c7083a442420580fd01ea131400b813f000200243168037031e0634344912d1a4a0ff4230826300a60abc79e82e3011901c663c83d3015a0d941a580010c621924163830919f6438c205837d00e246fc1ce416d86aa307c00e841d22123a641e980090d220d2200ec13f06aa1074884862d003a06145b5401d81e219241aa841d221200748be81ab00e505a654a8c39183a318406f8ae0827f0f4c000868317c60ee40024037806e004c09f41678a2a3cea0b2c50b0ad20a4a09dc625027503ae0cf80a8811f0c7415c866b011e03aa0b1c4af012e00e20b0c2631db6087a0afc02302ad056e2b88b5680e33c7c4928cfb015a2d5c1638ccd009a02bc0ec822f00e102c628580b0807f13141a6803e82b316d4287855105e61e3c86d406b86363d12010c02100d5018e000806282af00042e1414b800244ea0a2c001190104ce259903a8263000479f412d806a28b2094c00122b9049e2c984fc823315b408c41218cde05fa08ec7d31ea102de18380b680df01bc6d781ff1c090456353871082230004821410f91a600047358a4482131ad40488928803f124400f410180b601ca07bd12b000228ea077d101145900c6018894a80eb07542ec80750f1e17ac88f40e993ae16fc51840d58a2a040205ac00122cd00c60188a94814318a43178072813b07847dd40698002293a028c399115d011e11480e9032100d6329802780024502012c0db064600d436d802501fa36b2012c323004a00d436d8e03008e009c70d8271012a03ec6f388b111be1f343ee82db01c612ac4668ddd0982051402886c70d9a0b3c0fe816909be415a013c0fb0646009401a86db1c060ac46f3809d00d2009c32987bb09561b4a034cdc700560a5c05a823d0da601a2013c0350db60c8c15880251c06379c04e86db0646371c25586d3004e01a46ba823d1efe0b8204ecf251d8a37e411e82090afd) (ReplayFast.packedGroup 6 0x28e02489c4814301244df409f8092243a04ec049125d026602489a6812b01244b4408d809226aa043c04916c902060248c7480f701245ce40798092303203bc049189d01be0248a3a80db012451840698092252a031c04915490186024883e80b301244474045809223b2021c04912750106024889c80770124455402d8092230a013c04916b9001600e82b1000a00b418a817b004e0332016c5990059009e0008a4f0002438c158814b19ea00140b8801d0c4618fc55e840b004e2d742db91bf011a12fc08391a901690016158817109920014181868d00760334158814b0002293c31f801d12d216848718623092a141c269843b09660152016c40b004d00161588001003a188c7638131000a1ab40a58f2121c6009c021817b019a4684062802d00aa12cc0ed81cf0f861d046498133154e0102016c001026205c426482d501b2103405d84011f9100160028001026205c426484950a0e13ac1a24005800205c4264802d008a3de48d083cd000900b60b884c91ef2468404f83d501b201da00ec0d300460072012c059092e01645908025007212f40168830804b016403180011482004c467805900d22cb431f806116522c8401189cd0c4e15942dd8b231f4612643068025210a25cc4ad830b1dfa074a034cb2100d22c940308b29165a13b477e85bb0b9238fa034cee700b1018e7738b2480c31aa402cc15f017d003e0078fc4808b003c34b401f803e12347cd8778803f10046a6805500020d7c26583d3091e01140718097018a104c00f858f0b5616bc0248ea51aa633ec33781dd03b207cc0e782870e260b2c02c806300c201a4160829f01ed01a6018819f0a463eac4c34061817a039403080310c8a261a031c9d1101227148348a0480c3073c16f81d9017a039401889a3053e049a02ccc59143a22045708c631329007e024804501c6276c2478403003e1014098401f89960d7c247809700b201140718d4d0c4e100475280e102a20e846a9841300aa0f4c02181111cc2135400f4059808a038c00083d30092276c7ec8049157a01546a68401008a038c1ac835f00b2012400e8ea518f2132c247809708260e5c068866f054201cc201917d004e02742958b5680bf004c36d405580c6120c031805507122cec58f802b00d200e45978469018e018c3548b37167616dc59a40559676018c02a8b3100be124c59986690816134c7468b3680bf01840008b31139e018c064806309322c7c59d8b2f0c7a290c311866b00aa050c0168b33005615d401c805e80ab0154034c061092e04a202ac0630d522cbc59a8833097a018c02a80690c4e2cdc02687c31676138c2418b1e80d301844e7406382520186011801311a10156009810d00462342007c00f0c5218bc080400f8002003c205909500d100d601a8fd6807b004c46d40218aca056a007c021001e18a4317873700e5008601e806101420654031806d1ace18bc0098c99001e351404a80550d8e1ca431586290c5a150c39083311ada0e7c6b48467092a00e43018111004e007406680bf19760f042eb802106a20c3c0794063802600f40308c99001e351404a80550d9e084c05080010726427c1118d6b0302155432c8d6f0baa02b4031406d8002003c3db822280c30284000800f115e0e440368600807b02841a586290c5e00f4030840102220124314862f0c5a0334315801d004e01bc6c6856516ae1c8430080bf072611a46c2406f8c5218bc31680cd004e003c03187210c0202fc1c984691a9617546c140638c520df201ec00f0446060401e85b3069618a4316862f000207bc1cf84950e42119c01c8111017e031c0a540618c5618a4316862f003a03341a780b4807b003c111818100021552007c0a100c201bc1fe80870c5618a431683ff07d601e469a8f3d0c02012401e8b571cf20c04031837d0aca003a03cc629070a0fdc024830106fa3622037c06f092a102c206868f0d0e0a641a0828c80df000403080698c5218b43178069017e03340a584690092438c3a640698c5218bc088406180c201a403086051b0e03d41fc84a080d3181c1e340638c5217241be8d8c80c301a403786290c5e01845ab90950296009c2dd806280df18a4317806116ae42542b2802680c318a4317804100c201a631586290c5e0072030d0950ace0184031c4791b19018684a86290c5e00d42dd814a807f01ec051401b80362c24265835f007e0b244b4403f80362c241e98b2b115220fc0618b4f0c462d942d081211671006e454883f01862d3c311802311ba19c400d89690336094c1148b5c8037030c5a7801b168a22a4044859f1d4a188c5b2831100122cac1b18665149d006e4548489080200fc00d82a900c209444b4406181862d3c584883f16ca008c46e80d700f1012e664804a80bf142c14f8197058614ac13e82bf0d39015e011892f03363182025cba500e500ae0008a3f00562c6400988cd0046272c0668b1d1dce120c24b8499162a2c3401c8b11009e18340258b13063a0ae4030404b892e2c442418b0d004645d40158b19004a421457c831906860262015c6a91636018c354802a806f41148a98517022610fc09c40338c9a1c841c38fc30eb500ae01180cc803f0ac405f4013802600dc01581f10002393c84481e6802707c4000802b006e18bc34280130c3a18443c1401383e2000401581e7006e)) (q (ReplayFast.packedGroup 6 0xac00f809702562162003c02d005200bc02d8007110e007c8ed8122800f00b401780050052000c008805b0016001c1c7839107d2099c0918019002a12a4076835a800f000c014802d005e00c402d839f001a04ac00380f8801b029c1fd800c802300bc7c2802d000600c4005873700220d4a018c02d0042007401780050c1a1a2408990851f0a0142001cee5000500be2228002805b3e5c0014029828e000a013c499000500860278002802f120c001400b8002000c2418323001601fc001400b8006126435480270026008400d8029023611e400b8055001638d2014c0030932006c07d814f014e0d6c0b982ab0ccd009e77380028047004c46f40218002008c02f401d9cee000a00dc4970005005e01180910212248a005c0230016042c47c400b80461354270891080130e2400140058286000e001800b000a030c5128072800704040028003003e02ea001c0ab012a0014001802500160ef42d18087001223bc00b80548013009c0648005000600940048086802f102c05b80e10cde006c0ec87511c9a073c0028003081601dc05b8be9002e3b4a00dc0050006002c205807709da189c05f806d00a6006c66187451d5d006e0028003081601dc07f8e87004d005e33780050006009c3888581000202e2005c021000a005c0e580050006009404380d1001602ec25d80d3003a167c311801b010a00b200bc01d001602ec2cf8087000a000c012862301a600a400b80d1097600b61b1805c802f005c010c01d001602ec2cf8055003a188c0028003004a0184043812101a5005e06e80048017007c002c021019203dc0698027000a021c2db862501ea022402687c300d60172002c001000900260838054800b002415880cd0042002403780d30136001431380c9010e02540238026800b026c01080090562021431380170192002c043863f000a02ec25f802c800b01f400282b1010a189c00b80390c7e00b68df85b7004d0086205805d002e040464a8087010a034c06880df00a9005e00b802100260364064804b003a167c0224021802e100c01e80230156000400b8403227d005e2c88026801f0d2c0864009820202aa001c0170002107400f800908ee003c01680c300ca0d9400185b920ca09a4779809302c60314284819501fe036406d8079004100b601682f102ba003c20583ff09e100b600b802d08ee1ebc00480cb005a00bc0ca814c805f11dc01687af005e005c00e80ff0a16007c00480e5083a0b5c07a824b0cd60122016c02d005f005c07f80231d32052c0078001002e002401180e101ea007c072801d0c4602ac33581d91c9a102c77a805509b236ac0134021804e0284021806d014603a4045400f8012007c00b80a5001e0314010847512a60d2c00e803301fe00c401180e1010202d401780f48067008400b87f500e6008483c83870c9a13147e18244804311dc010864d070e00cc1b2811c8067003c01080e301fa0bc4004801f006200cc1f581248063003c071802d802e01ca010c00f002e002400f80a508ee000407f8021005a0074142850b006a1ebc07a908b006e00c4079803b0b7600fc02080c1023201a201fc7c5061e02b201dc0f5013a02340388058806f19ac0338cc68063033c00e850b0c460764237822b00ae00c402a803700f616ec0b28098806f3e4c0e984d9013d00d600b801d0c4600fc0e380e105f6346474c823101ea075a016c021002e03fc00780c508ee002400f8001083a030c1b280032186058c049869100aa00dc3138035005a065416980d523b900b61608013053e00b201bc093014a04b401d80a10ada03bc03a4021801e11dc01090c31d5a1a4487e8036806b19bc00b8009003e02940c340218046005c00480e119f6007407f800f018a007c05284770002107405780810696058c0e78e8f004200d40968d4900c5008605280ff003a03840408cfb03ae1b0401080a922a216ec04680b100d902be00b801d01fe003c0628009003e029404080b51d3203d2040c66b0bee023404080eb00d9003e00b8009003e029423b841d0b7216347e6801d069603d402a866f001e008c04980af01fe02d6285824b213600d2057c71d07de0bc2007c47700aa19bc00b841d1f9a03d42c6834b0b72002400f80a50196003c00e80ff050a02ba007c4770b0a1a0c2c68367000210741c3860901e2003a02bc0570119011602280b48173031c07380bc8153030405c8103017e0c2c00080a9053e031a03dc8db0b76027203cc62700de112a033c07b00b2019c046407781ae01dc26a8078816f12c425a80b680971aa4025410d88d20432084c5430211022e183808a821b12e40974107874e138408a40f5820e03d2022c0230089041e00f802b09820182037c2a1053e01ba081c0bf033e0302080c01302010126009809c800b01240024101809209ea00dc0490035015e024805680a701240294031809200c2077c04901dd03a602480e881ff01245ab40858092021207bc0491635024e024809281eb0124163408980920222065c0490195029602480a481e7012420b4029809200a2072c04904e503860248ec681b7012479040d980923c2a06bc0491d81034e0248abc81a301245a240c980922d82063c04914bd03060248976817f01244f640bd80922dda05dc049161102e60248b98816f01245c040ad80921fa2055c04913b5) (q (ReplayFast.packedGroup 3 0x225c00c810f112a236c2ce84dd1d1a00440048017007245cc8e74001800200bc0058007000a0064009800d11b616ec00780110052043c00a84b100a9005600c856500260052007c00b0006001c012800d001216b4010802900561834087800f0225006600988d6802f002c0018007004a0024014802b08d2043a00ac8a1002622c404788d68023004c46a400d8046001e0068429003a1a34345802d0036005c003802f0016016c569810502aa02cc095801107a204f48684011805e006c0958083001a10a40168017000e0014005805b020a055413388af1bb646a414c400d8042183c00e868b005a006c00b8007005e) (ReplayFast.packedGroup 0 0x138029005e00140008003001a001c0058013004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31625 : (runProg 6 (evenMask 217) (s31625,get4 s31625 0) p31625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h75 h76 h87 h93 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s31625 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4943,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z979 28),Z5383,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5810 u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u121 Z2949 121),(R Z7586 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),Z5045,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5483 u109 109),Z1182,Z1182⟩,⟨(R u76 Z2275 76),Z5910,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z5164 u127 127),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨Z1472,(R (R Z5602 u32 32) u96 96),Z1472,Z1472⟩,⟨(R Z2477 u64 64),Z6320,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3531⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1794 100),Z5736,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2731,Z6672,Z2731,Z2731⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4966 u32 32) u93 93) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5409,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u121 Z2119 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7731,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5075 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5504 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2308,(R Z6024 u116 116),Z2308,Z2308⟩,(R Z3232 u64 64)⟩,⟨⟨Z654,Z5185,Z654,Z654⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R Z5618 u32 32) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨Z2563,Z6416,Z2563,Z2563⟩,Z3610⟩,⟨⟨Z885,(R Z5307 u117 117),Z885,Z885⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R Z6816 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,(R (R Z5434 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z430 65),Z5099,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,(R (R Z5534 u93 93) u109 109),Z1313,Z1313⟩,⟨(R u62 Z2367 62),Z6080,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3335⟩,⟨⟨Z704,Z5211,Z704,Z704⟩,⟨(R u65 Z1698 65),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),Z6492,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3710⟩,⟨⟨Z909,(R Z5326 u127 127),Z909,Z909⟩,⟨(R Z1945 u40 40),Z5772,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2839,Z6991,Z2839,Z2839⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5019,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R Z5463 u127 127),Z1116,Z1116⟩,⟨(R u75 Z2233 75),(R Z5862 u127 127),(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u76 Z481 76),Z5138,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u75 Z1386 75),(R Z5575 u93 93),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2413,Z6244,Z2413,Z2413⟩,Z3443⟩,⟨⟨Z773,(R (R Z5241 u32 32) u96 96),Z773,Z773⟩,⟨(R u100 Z1750 100),(R (R Z5650 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2664 u116 116),(R Z6596 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3759⟩,⟨⟨Z947,Z5364,Z947,Z947⟩,⟨(R u7 Z1995 7),(R Z5791 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u104 Z2912 104),Z7369,(R u104 Z2912 104),(R u104 Z2912 104)⟩,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4950,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,(R Z5390 u109 109),Z983,Z983⟩,⟨(R u104 Z2072 104),Z5814,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2953 121),(R Z7628 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R Z5052 u117 117),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R Z1206 u32 32),(R Z5490 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2279 100),Z5956,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3201 126)⟩,⟨⟨Z606,(R (R Z5171 u109 109) u127 127),Z606,Z606⟩,⟨(R u62 Z1510 62),(R (R Z5606 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2507,(R Z6344 u116 116),Z2507,Z2507⟩,Z3550⟩,⟨⟨(R u65 Z849 65),(R Z5294 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z5740,Z1803,Z1803⟩,⟨Z2741,Z6706,Z2741,Z2741⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4975 u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R Z5413 u117 117),Z1032,Z1032⟩,⟨Z2136,(R (R Z5832 u109 109) u117 117),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7776,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5081,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1270 121),(R Z5508 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2318,Z6044,Z2318,Z2318⟩,(R u126 Z3301 126)⟩,⟨⟨Z663,(R (R Z5189 u117 117) u127 127),Z663,Z663⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5622 u32 32) u96 96),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2576,Z6440,Z2576,Z2576⟩,Z3642⟩,⟨⟨Z894,(R Z5311 u127 127),Z894,Z894⟩,⟨Z1885,Z5759,Z1885,Z1885⟩,⟨(R u126 Z2813 126),Z6836,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1084,(R (R Z5438 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2187,(R (R Z5849 u117 117) u127 127),Z2187,Z2187⟩,(R u121 Z3047 121)⟩,⟨⟨Z459,(R Z5113 u93 93),Z459,Z459⟩,⟨Z1331,(R (R Z5543 u93 93) u109 109),Z1331,Z1331⟩,⟨(R u126 Z2390 126),(R Z6096 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3352⟩,⟨⟨(R u7 Z719 7),Z5219,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R (R Z5638 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2621,Z6512,Z2621,Z2621⟩,Z3716⟩,⟨⟨Z913,(R (R Z5341 u32 32) u96 96),Z913,Z913⟩,⟨(R u104 Z1951 104),Z5777,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7006,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨Z268,Z5027,Z268,Z268⟩,⟨Z1126,Z5468,Z1126,Z1126⟩,⟨Z2243,Z5866,Z2243,Z2243⟩,Z3124⟩,⟨⟨Z485,(R Z5144 u117 117),Z485,Z485⟩,⟨(R u28 Z1398 28),(R Z5579 u93 93),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2427,Z6264,Z2427,Z2427⟩,Z3472⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5245 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1754 100),Z5710,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2670,Z6606,Z2670,Z2670⟩,Z3775⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5369 u117 117),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5795 u109 109) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z2926 u116 116),Z7490,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4957,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z988 28),Z5398,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 Z2080 104),(R Z5818 u109 109),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2957 121),Z7653,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5057,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,(R Z5495 u117 117),Z1224,Z1224⟩,⟨(R u76 Z2284 76),Z5980,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3207 126)⟩,⟨⟨Z623,(R Z5177 u127 127),Z623,Z623⟩,⟨(R u126 Z1544 126),(R (R Z5610 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2525 57),Z6360,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3570⟩,⟨⟨(R u65 Z856 65),(R Z5299 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5745,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u62 Z2774 62),Z6775,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4982 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5417 u127 127),Z1049,Z1049⟩,⟨Z2147,(R (R Z5836 u109 109) u127 127),Z2147,Z2147⟩,⟨Z3018,Z7793,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5089 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z1288,Z1288⟩,⟨(R u62 Z2351 62),Z6057,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3317⟩,⟨⟨Z677,Z5193,Z677,Z677⟩,⟨(R u1 Z1672 1),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,Z6457,Z2584,Z2584⟩,Z3651⟩,⟨⟨Z901,Z5317,Z901,Z901⟩,⟨Z1895,(R (R Z5764 u109 109) u117 117),Z1895,Z1895⟩,⟨(R Z2821 u117 117),Z6855,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3873⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5010,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1100,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1100,Z1100⟩,⟨Z2191,Z5854,Z2191,Z2191⟩,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1339,(R Z5549 u93 93),Z1339,Z1339⟩,⟨(R Z2396 u109 109),Z6116,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3372⟩,⟨⟨(R u71 Z739 71),(R Z5230 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u36 36),(R (R (R Z5642 u32 32) u96 96) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2635,Z6529,Z2635,Z2635⟩,Z3733⟩,⟨⟨Z917,(R (R Z5345 u32 32) u96 96),Z917,Z917⟩,⟨(R u104 Z1963 104),(R Z5782 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2878,Z7142,Z2878,Z2878⟩,Z4301⟩⟩,⟨⟨⟨Z293,(R Z5034 u109 109),Z293,Z293⟩,⟨(R u7 Z1135 7),Z5474,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5870 u117 117) u127 127),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 (R u75 Z523 75) 76),Z5150,(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨Z1450,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1450,Z1450⟩,⟨(R (R Z2451 u109 109) u127 127),Z6284,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3495⟩,⟨⟨(R u76 Z797 76),Z5262,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1758,Z5714,Z1758,Z1758⟩,⟨Z2677,Z6628,Z2677,Z2677⟩,Z3782⟩,⟨⟨Z970,Z5373,Z970,Z970⟩,⟨(R u71 Z2018 71),Z5800,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z7513,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4961,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,(R Z5404 u117 117),Z999,Z999⟩,⟨(R u57 Z2093 57),(R (R Z5822 u109 109) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),Z7686,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z5062,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5500,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5998,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3228⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5181,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1553,(R (R Z5614 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z6395 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3594⟩,⟨⟨Z875,(R Z5303 u117 117),Z875,Z875⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5750,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u62 Z2783 62),(R Z6804 u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4986 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5428 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2160,Z5841,Z2160,Z2160⟩,⟨(R u57 Z3022 57),(R Z7842 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5094 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1299 28),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2360 62),Z6068,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3323⟩,⟨⟨Z700,Z5205,Z700,Z700⟩,⟨(R u65 Z1689 65),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),Z6472,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3675⟩,⟨⟨Z905,Z5321,Z905,Z905⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5768,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2828,Z6967,Z2828,Z2828⟩,Z3877⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5015,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1105,Z5458,Z1105,Z1105⟩,⟨(R Z2212 u11 11),(R Z5858 u117 117),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5123 u32 32) u96 96) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1346 28),(R (R Z5561 u93 93) u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2404,Z6160,Z2404,Z2404⟩,Z3385⟩,⟨⟨(R u71 Z746 71),(R (R Z5237 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1743,Z1743⟩,⟨(R Z2660 u116 116),Z6580,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3739⟩,⟨⟨Z940,(R (R Z5349 u32 32) u96 96),Z940,Z940⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,⟨(R (R Z2899 u40 40) u64 64),(R Z7330 u116 116),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩,(R (R (R Z4467 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5038 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1145 7),Z5479,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2271,Z5894,Z2271,Z2271⟩,(R u62 Z3192 62)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5158,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1461,(R (R Z5598 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2455,Z6300,Z2455,Z2455⟩,Z3519⟩,⟨⟨(R u1 Z817 1),(R Z5267 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),(R Z5725 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2691 u36 36),Z6652,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3787⟩,⟨⟨(R u28 Z975 28),Z5379,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2023 71),(R Z5806 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z7535,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4944 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,Z5387,Z980,Z980⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5811 u117 117),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u121 Z2950 121),Z7601,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5048,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,(R (R Z5487 u109 109) u127 127),Z1195,Z1195⟩,⟨(R u100 Z2276 100),Z5918,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z5166 u109 109),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨Z1500,(R (R Z5603 u32 32) u96 96),Z1500,Z1500⟩,⟨(R (R Z2480 u40 40) u64 64),Z6324,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3534⟩,⟨⟨(R u65 Z843 65),(R Z5276 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1796 100),(R Z5737 u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2735,(R Z6694 u116 116),Z2735,Z2735⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4968 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5410,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2123 121),(R Z5829 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7732 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5078,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1248 57),(R (R Z5505 u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6028,Z2310,Z2310⟩,(R Z3233 u64 64)⟩,⟨⟨Z655,(R Z5186 u127 127),Z655,Z655⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R Z5619 u32 32) u96 96),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2564,Z6420,Z2564,Z2564⟩,Z3613⟩,⟨⟨Z887,(R Z5308 u117 117),Z887,Z887⟩,⟨Z1874,Z5755,Z1874,Z1874⟩,⟨(R u62 Z2792 62),Z6825,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3859⟩⟩,⟨⟨⟨Z87,Z5002,Z87,Z87⟩,⟨Z1079,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1079,Z1079⟩,⟨Z2183,(R Z5846 u127 127),Z2183,Z2183⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z431 65),Z5100,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1319,(R Z5535 u93 93),Z1319,Z1319⟩,⟨(R u62 Z2368 62),Z6089,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3337⟩,⟨⟨Z705,Z5216,Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5635 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,Z3712⟩,⟨⟨Z910,(R (R (R Z5327 u32 32) u93 93) u96 96),Z910,Z910⟩,⟨(R Z1948 u40 40),(R Z5773 u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2850,Z7001,Z2850,Z2850⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5020 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,Z5464,Z1123,Z1123⟩,⟨(R u75 Z2235 75),(R Z5863 u117 117),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u76 Z482 76),(R Z5140 u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u75 Z1387 75),(R (R Z5576 u93 93) u127 127),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2418,Z6248,Z2418,Z2418⟩,Z3456⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5242 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1751 100),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2665,Z6597,Z2665,Z2665⟩,Z3760⟩,⟨⟨Z952,(R Z5365 u109 109),Z952,Z952⟩,⟨(R u7 Z1996 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2914 104),Z7419,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4913 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4953 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),(R Z5392 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5815 u127 127),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u121 Z2954 121),(R Z7630 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,Z5054,Z334,Z334⟩,⟨(R Z1207 u32 32),Z5491,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u76 Z2281 76),Z5968,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3202 126)⟩,⟨⟨Z609,Z5172,Z609,Z609⟩,⟨(R u62 Z1518 62),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2509 57),Z6348,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3559⟩,⟨⟨(R u65 Z851 65),Z5296,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z5741,Z1805,Z1805⟩,⟨Z2743,Z6708,Z2743,Z2743⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4978 u93 93) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z5414 u117 117) u127 127),Z1044,Z1044⟩,⟨Z2138,(R (R Z5833 u109 109) u117 117),Z2138,Z2138⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7779,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z5086,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2319,Z6048,Z2319,Z2319⟩,(R u126 Z3302 126)⟩,⟨⟨Z666,Z5190,Z666,Z666⟩,⟨Z1659,(R (R Z5623 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2579,(R Z6444 u116 116),Z2579,Z2579⟩,Z3644⟩,⟨⟨Z895,(R Z5312 u127 127),Z895,Z895⟩,⟨Z1888,(R Z5761 u109 109),Z1888,Z1888⟩,⟨(R u126 Z2815 126),(R Z6837 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3863⟩⟩,⟨⟨⟨Z141,Z5007,Z141,Z141⟩,⟨Z1087,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1087,Z1087⟩,⟨Z2188,Z5850,Z2188,Z2188⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z461 u12 12),(R (R Z5116 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1336 u92 92),(R Z5544 u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u126 Z2391 126),Z6100,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3353⟩,⟨⟨(R u7 Z720 7),Z5220,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1712,Z1712⟩,⟨Z2623,Z6518,Z2623,Z2623⟩,Z3719⟩,⟨⟨Z914,(R (R Z5342 u32 32) u96 96),Z914,Z914⟩,⟨(R u104 Z1953 104),(R Z5779 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7008,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z3886⟩⟩,⟨⟨⟨Z269,(R Z5029 u109 109),Z269,Z269⟩,⟨Z1127,(R Z5469 u117 117),Z1127,Z1127⟩,⟨Z2245,(R Z5867 u127 127),Z2245,Z2245⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z486,Z5145,Z486,Z486⟩,⟨(R u28 Z1403 28),(R (R Z5580 u93 93) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2434,Z6268,Z2434,Z2434⟩,Z3488⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1755,Z5711,Z1755,Z1755⟩,⟨Z2671,Z6614,Z2671,Z2671⟩,Z3776⟩,⟨⟨(R Z967 u67 67),Z5370,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5796,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2935 57),Z7497,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4958 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5400,Z989,Z989⟩,⟨Z2083,(R (R Z5819 u109 109) u117 117),Z2083,Z2083⟩,⟨(R u121 Z2958 121),Z7656,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z5058,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1227,Z5496,Z1227,Z1227⟩,⟨(R u100 Z2285 100),Z5984,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3208 126)⟩,⟨⟨Z625,Z5178,Z625,Z625⟩,⟨(R u126 Z1545 126),(R (R Z5611 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2535 121),Z6376,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3589⟩,⟨⟨Z859,Z5300,Z859,Z859⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5746 u127 127),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u62 Z2777 62),Z6789,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z5418 u32 32) u93 93) u96 96),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2151,(R (R Z5837 u109 109) u127 127),Z2151,Z2151⟩,⟨(R u57 Z3019 57),(R Z7794 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z5091,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u28 Z1289 28),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u62 Z2354 62),Z6059,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3318⟩,⟨⟨Z692,(R (R Z5195 u32 32) u96 96),Z692,Z692⟩,⟨(R u1 Z1675 1),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2585,Z6460,Z2585,Z2585⟩,Z3663⟩,⟨⟨Z902,Z5318,Z902,Z902⟩,⟨Z1897,(R Z5765 u109 109),Z1897,Z1897⟩,⟨Z2825,(R Z6879 u116 116),Z2825,Z2825⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5011 u127 127),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1101,Z5454,Z1101,Z1101⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,Z3071⟩,⟨⟨Z472,(R (R Z5120 u32 32) u96 96),Z472,Z472⟩,⟨(R Z1340 u92 92),(R (R Z5551 u93 93) u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2401,Z6124,Z2401,Z2401⟩,Z3375⟩,⟨⟨(R u71 Z740 71),(R Z5232 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1739 100),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2655,Z6532,Z2655,Z2655⟩,Z3735⟩,⟨⟨Z921,(R (R Z5346 u32 32) u96 96),Z921,Z921⟩,⟨(R u104 Z1965 104),(R Z5783 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2879,Z7144,Z2879,Z2879⟩,Z4303⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5035 u109 109) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1137 7),Z5476,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z5871 u117 117) u127 127),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 (R u75 Z525 75) 76),Z5151,(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨Z1455,(R Z5584 u93 93),Z1455,Z1455⟩,⟨(R Z2452 u127 127),(R Z6288 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3498⟩,⟨⟨(R Z808 u96 96),(R Z5264 u117 117),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨Z2679,Z6632,Z2679,Z2679⟩,Z3783⟩,⟨⟨Z971,(R Z5374 u109 109),Z971,Z971⟩,⟨(R u71 Z2019 71),Z5802,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z7518,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4962 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1017 u92 92),Z5405,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2095 57),(R (R Z5824 u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z7701,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z5070,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5501,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2299,Z6004,Z2299,Z2299⟩,Z3229⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z5182 u127 127),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1566,(R (R Z5615 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z6400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3595⟩,⟨⟨Z877,Z5304,Z877,Z877⟩,⟨(R u100 Z1859 100),(R Z5751 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2786 62),Z6807,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5429 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2161,(R Z5842 u127 127),Z2161,Z2161⟩,⟨(R u57 Z3029 57),(R Z7849 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5095,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u28 Z1300 28),(R (R (R Z5518 u32 32) u93 93) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2362 62),Z6070,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3326⟩,⟨⟨Z701,Z5206,Z701,Z701⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z6480,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3677⟩,⟨⟨Z906,Z5322,Z906,Z906⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5769,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z2830,Z6973,Z2830,Z2830⟩,Z3878⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z5016,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1108,Z5459,Z1108,Z1108⟩,⟨(R Z2213 u11 11),(R (R Z5859 u117 117) u127 127),(R Z2213 u11 11),(R Z2213 u11 11)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u76 Z478 76),(R (R Z5124 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1350 28),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2405,Z6168,Z2405,Z2405⟩,Z3386⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5238 u32 32) u96 96),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1744,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1744,Z1744⟩,⟨(R Z2661 u116 116),Z6588,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3753⟩,⟨⟨Z942,(R (R Z5350 u32 32) u96 96),Z942,Z942⟩,⟨(R u7 Z1990 7),(R Z5787 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2900 u64 64),Z7349,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5039,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1146 7),(R Z5480 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2272 76),Z5898,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u76 (R u75 Z573 75) 76),Z5159,(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨Z1464,(R (R Z5599 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2458,Z6304,Z2458,Z2458⟩,Z3521⟩,⟨⟨(R u1 Z823 1),Z5271,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u36 36),(R Z5730 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2722,Z6660,Z2722,Z2722⟩,Z3789⟩,⟨⟨Z976,Z5380,Z976,Z976⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5807 u117 117),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u57 Z2946 57),Z7538,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4939 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4945,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z981 28),Z5388,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5812 u117 117),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u121 Z2951 121),(R Z7603 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),Z5049,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u32 32),Z5488,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5942,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u126 Z3199 126)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5168 u109 109) u117 117),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u62 Z1507 62),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u104 Z2489 104),Z6328,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3545⟩,⟨⟨(R u65 Z845 65),Z5279,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1797 100),Z5738,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2738,Z6698,Z2738,Z2738⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4971 u93 93) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5411 u127 127),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2125 121),(R Z5830 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7773,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z5079,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1256,Z5506,Z1256,Z1256⟩,⟨Z2313,Z6032,Z2313,Z2313⟩,(R Z3234 u64 64)⟩,⟨⟨Z656,(R Z5187 u117 117),Z656,Z656⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R Z5620 u32 32) u96 96),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2566,Z6424,Z2566,Z2566⟩,Z3620⟩,⟨⟨Z891,(R (R Z5309 u117 117) u127 127),Z891,Z891⟩,⟨Z1876,Z5756,Z1876,Z1876⟩,⟨(R u126 Z2809 126),Z6830,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5004 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1081,(R (R Z5436 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2185,(R Z5847 u117 117),Z2185,Z2185⟩,(R u57 Z3034 57)⟩,⟨⟨Z440,(R Z5101 u127 127),Z440,Z440⟩,⟨Z1320,(R Z5540 u93 93),Z1320,Z1320⟩,⟨(R u126 Z2386 126),Z6092,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3341⟩,⟨⟨(R u7 Z707 7),Z5217,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R (R Z5636 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6502,Z2619,Z2619⟩,Z3713⟩,⟨⟨Z911,(R Z5338 u93 93),Z911,Z911⟩,⟨Z1949,(R Z5775 u117 117),Z1949,Z1949⟩,⟨Z2857,Z7002,Z2857,Z2857⟩,Z3883⟩⟩,⟨⟨⟨Z247,(R Z5025 u117 117),Z247,Z247⟩,⟨Z1124,Z5466,Z1124,Z1124⟩,⟨Z2236,(R Z5864 u117 117),Z2236,Z2236⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z483,Z5141,Z483,Z483⟩,⟨(R Z1389 u92 92),(R (R Z5577 u93 93) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2423,Z6252,Z2423,Z2423⟩,Z3458⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5243 u32 32) u96 96) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1752 100),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2667,Z6600,Z2667,Z2667⟩,Z3762⟩,⟨⟨Z958,Z5366,Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z5793 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u104 Z2920 104),(R Z7421 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4955,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z985 28),(R Z5394 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5816 u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u121 Z2955 121),(R Z7641 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5055 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1220,(R Z5493 u127 127),Z1220,Z1220⟩,⟨(R u100 Z2282 100),Z5972,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3203 126)⟩,⟨⟨Z620,Z5173,Z620,Z620⟩,⟨(R u62 Z1519 62),(R (R Z5608 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2512 57),Z6352,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩,⟨⟨(R u65 Z853 65),(R Z5297 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,(R Z5743 u117 117),Z1808,Z1808⟩,⟨Z2744,(R Z6710 u116 116),Z2744,Z2744⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4980 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,Z5415,Z1046,Z1046⟩,⟨Z2140,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7781,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z5087 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z6052,Z2320,Z2320⟩,(R u126 Z3304 126)⟩,⟨⟨Z675,(R Z5191 u127 127),Z675,Z675⟩,⟨(R u1 Z1663 1),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6448,Z2581,Z2581⟩,Z3645⟩,⟨⟨Z897,(R (R Z5314 u32 32) u96 96),Z897,Z897⟩,⟨Z1893,(R Z5762 u109 109),Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z6852,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5008 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1088,(R (R Z5440 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2189,(R Z5851 u127 127),Z2189,Z2189⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z467 76),(R (R Z5117 u32 32) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1337 u92 92),(R Z5545 u93 93),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u126 Z2393 126),Z6108,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3355⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5222 u32 32) u93 93) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,(R (R Z5640 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2632,Z6524,Z2632,Z2632⟩,Z3722⟩,⟨⟨Z915,(R (R Z5343 u32 32) u96 96),Z915,Z915⟩,⟨(R u104 Z1954 104),Z5780,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7098,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R Z5030 u109 109),Z270,Z270⟩,⟨Z1128,Z5470,Z1128,Z1128⟩,⟨Z2248,(R Z5868 u127 127),Z2248,Z2248⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z491,Z5146,Z491,Z491⟩,⟨(R u28 Z1409 28),(R (R Z5581 u93 93) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6272,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3489⟩,⟨⟨(R u76 Z791 76),Z5258,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1756,Z5712,Z1756,Z1756⟩,⟨Z2673,(R Z6622 u116 116),Z2673,Z2673⟩,Z3778⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5371,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5797,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2938 57),(R Z7499 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4924 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4959,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z990 28),Z5401,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u57 Z2086 57),(R Z5820 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z7657,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5059 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5497,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5988,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5179 u117 117),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u126 Z1546 126),(R (R Z5612 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z6380,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩,⟨⟨Z864,Z5301,Z864,Z864⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5747 u117 117),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u62 Z2780 62),Z6793,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4984 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5425 u93 93),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2157,Z5838,Z2157,Z2157⟩,⟨(R u57 Z3020 57),Z7795,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z5092,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1290 28),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 Z2356 62),Z6060,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3319⟩,⟨⟨Z696,Z5197,Z696,Z696⟩,⟨(R u1 Z1677 1),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2586,Z6464,Z2586,Z2586⟩,Z3665⟩,⟨⟨Z903,(R Z5319 u109 109),Z903,Z903⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5766 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2826,Z6928,Z2826,Z2826⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5013 u109 109),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1102,(R Z5456 u109 109),Z1102,Z1102⟩,⟨Z2200,(R Z5856 u127 127),Z2200,Z2200⟩,(R u28 Z3080 28)⟩,⟨⟨Z473,(R (R Z5121 u32 32) u96 96),Z473,Z473⟩,⟨Z1341,(R Z5557 u93 93),Z1341,Z1341⟩,⟨Z2402,Z6136,Z2402,Z2402⟩,Z3382⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5234 u93 93) u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u100 Z1740 100),(R (R Z5644 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2658,Z6572,Z2658,Z2658⟩,Z3737⟩,⟨⟨Z926,(R (R Z5347 u32 32) u96 96),Z926,Z926⟩,⟨(R u104 Z1966 104),(R Z5784 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2885,(R Z7150 u116 116),Z2885,Z2885⟩,(R (R (R Z4369 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5036,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1139 7),(R Z5477 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2269,(R Z5872 u127 127),Z2269,Z2269⟩,(R u62 Z3183 62)⟩,⟨⟨(R u76 (R u75 Z526 75) 76),(R Z5153 u117 117),(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨Z1458,(R (R Z5585 u93 93) u127 127),Z1458,Z1458⟩,⟨(R (R Z2453 u109 109) u127 127),Z6292,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3501⟩,⟨⟨Z811,Z5265,Z811,Z811⟩,⟨Z1765,(R Z5716 u127 127),Z1765,Z1765⟩,⟨Z2681,Z6644,Z2681,Z2681⟩,Z3784⟩,⟨⟨(R u28 Z972 28),Z5375,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2021 71),Z5804,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2943 57),(R Z7520 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4963,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5406,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u121 Z2112 121),(R Z5826 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),(R Z7703 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z5071,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5502 u127 127),Z1235,Z1235⟩,⟨Z2304,Z6008,Z2304,Z2304⟩,Z3230⟩,⟨⟨Z652,(R Z5183 u117 117),Z652,Z652⟩,⟨(R Z1574 u32 32),(R (R (R Z5616 u32 32) u96 96) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2560,Z6404,Z2560,Z2560⟩,Z3596⟩,⟨⟨Z879,Z5305,Z879,Z879⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5752 u127 127),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u62 Z2787 62),Z6809,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4988 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5432 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2162,(R Z5843 u117 117),Z2162,Z2162⟩,⟨(R u57 Z3030 57),(R Z7851 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z5097,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u28 Z1302 28),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2364 62),Z6072,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3327⟩,⟨⟨Z702,(R Z5207 u127 127),Z702,Z702⟩,⟨(R u65 Z1694 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),Z6484,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3707⟩,⟨⟨Z907,Z5324,Z907,Z907⟩,⟨Z1924,(R Z5770 u117 117),Z1924,Z1924⟩,⟨Z2833,(R Z6980 u116 116),Z2833,Z2833⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,Z5461,Z1113,Z1113⟩,⟨(R u75 Z2222 75),Z5860,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3103⟩,⟨⟨(R u76 Z479 76),(R (R Z5125 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u75 Z1379 75),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2407,Z6236,Z2407,Z2407⟩,Z3388⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1746,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1746,Z1746⟩,⟨(R Z2662 u116 116),Z6589,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3754⟩,⟨⟨Z943,(R (R (R Z5351 u32 32) u96 96) u127 127),Z943,Z943⟩,⟨(R u7 Z1992 7),(R Z5788 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2902 u40 40) u64 64),Z7366,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩,(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5040,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5481 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2273 100),Z5902,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z5160,(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1469,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1469,Z1469⟩,⟨Z2461,Z6308,Z2461,Z2461⟩,Z3522⟩,⟨⟨(R u1 Z828 1),(R Z5273 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,Z5732,Z1791,Z1791⟩,⟨Z2725,Z6664,Z2725,Z2725⟩,Z3799⟩,⟨⟨Z977,(R Z5381 u127 127),Z977,Z977⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5808,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u57 Z2947 57),(R Z7562 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4949,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R Z5389 u127 127),Z982,Z982⟩,⟨(R u104 Z2070 104),(R (R Z5813 u117 117) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2952 121),Z7604,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5050 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1205,Z5489,Z1205,Z1205⟩,⟨(R u76 Z2278 76),Z5950,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3200 126)⟩,⟨⟨Z599,(R Z5170 u109 109),Z599,Z599⟩,⟨(R u62 Z1509 62),(R (R Z5605 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2503,Z6340,Z2503,Z2503⟩,Z3547⟩,⟨⟨(R u65 Z847 65),Z5283,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1799 100),(R Z5739 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2740,(R Z6704 u116 116),Z2740,Z2740⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4974 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5412 u117 117),Z1023,Z1023⟩,⟨(R Z2131 u109 109),(R (R Z5831 u109 109) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7775,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5080 u109 109),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1265 121),(R Z5507 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2316,Z6040,Z2316,Z2316⟩,(R Z3235 u64 64)⟩,⟨⟨Z657,(R Z5188 u117 117),Z657,Z657⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2572,Z6428,Z2572,Z2572⟩,Z3632⟩,⟨⟨Z892,Z5310,Z892,Z892⟩,⟨Z1879,Z5758,Z1879,Z1879⟩,⟨(R u126 Z2812 126),Z6835,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5437 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2186,(R Z5848 u117 117),Z2186,Z2186⟩,(R u121 Z3046 121)⟩,⟨⟨Z447,(R (R (R Z5102 u32 32) u93 93) u96 96),Z447,Z447⟩,⟨Z1322,(R (R Z5541 u93 93) u127 127),Z1322,Z1322⟩,⟨(R u126 Z2388 126),(R Z6095 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3351⟩,⟨⟨(R u7 Z713 7),(R Z5218 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6508,Z2620,Z2620⟩,Z3715⟩,⟨⟨Z912,(R (R Z5339 u93 93) u127 127),Z912,Z912⟩,⟨(R Z1950 u40 40),Z5776,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7005,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z3884⟩⟩,⟨⟨⟨Z267,Z5026,Z267,Z267⟩,⟨Z1125,Z5467,Z1125,Z1125⟩,⟨Z2242,(R (R Z5865 u117 117) u127 127),Z2242,Z2242⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z484,Z5142,Z484,Z484⟩,⟨(R u28 Z1396 28),(R Z5578 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2425,Z6260,Z2425,Z2425⟩,Z3469⟩,⟨⟨(R Z782 u32 32),(R (R Z5244 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1753 100),(R Z5709 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2668,Z6602,Z2668,Z2668⟩,Z3763⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5368,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5794 u109 109),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u104 Z2924 104),Z7457,(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4956,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z987 28),(R (R Z5396 u109 109) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5817 u109 109),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u121 Z2956 121),Z7652,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5056 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1221,Z5494,Z1221,Z1221⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5976,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u126 Z3205 126)⟩,⟨⟨Z621,Z5176,Z621,Z621⟩,⟨(R u62 Z1520 62),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2518 57),Z6356,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩,⟨⟨(R u65 Z854 65),Z5298,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u67 67),Z5744,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2772,(R Z6712 u116 116),Z2772,Z2772⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4981 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1047,(R Z5416 u127 127),Z1047,Z1047⟩,⟨Z2145,(R Z5835 u109 109),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7791,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5088 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2348,Z6056,Z2348,Z2348⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z676,(R Z5192 u127 127),Z676,Z676⟩,⟨(R u1 Z1666 1),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,Z6452,Z2582,Z2582⟩,Z3649⟩,⟨⟨Z899,Z5316,Z899,Z899⟩,⟨Z1894,(R Z5763 u109 109),Z1894,Z1894⟩,⟨(R u126 Z2818 126),(R Z6854 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5009,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1098,(R (R Z5441 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2190,(R Z5852 u127 127),Z2190,Z2190⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z469 76),(R (R Z5118 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1338 u92 92),(R Z5548 u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u126 Z2394 126),Z6112,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3357⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5227 u93 93) u109 109),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1729,(R (R Z5641 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2634,(R Z6528 u116 116),Z2634,Z2634⟩,Z3729⟩,⟨⟨Z916,(R (R (R Z5344 u32 32) u96 96) u109 109),Z916,Z916⟩,⟨Z1959,Z5781,Z1959,Z1959⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7105 u116 116),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4245⟩⟩,⟨⟨⟨Z290,(R Z5031 u109 109),Z290,Z290⟩,⟨(R u7 Z1132 7),(R Z5472 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R Z5869 u117 117),Z2254,Z2254⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z5148,(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨Z1449,(R (R Z5582 u93 93) u117 117),Z1449,Z1449⟩,⟨(R (R Z2450 u109 109) u127 127),Z6280,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3491⟩,⟨⟨(R u76 Z795 76),Z5261,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1757,(R Z5713 u117 117),Z1757,Z1757⟩,⟨Z2675,Z6626,Z2675,Z2675⟩,Z3780⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5372 u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u71 Z2016 71),Z5799,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z7510 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4960,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R Z5402 u127 127),Z997,Z997⟩,⟨(R u57 Z2089 57),(R Z5821 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),Z7659,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5060 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5499 u117 117),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u76 Z2287 76),Z5996,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3210 126)⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z5180,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R (R Z5613 u32 32) u96 96) u117 117),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u121 Z2542 121),Z6392,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3593⟩,⟨⟨Z868,(R Z5302 u127 127),Z868,Z868⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5748 u117 117),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u62 Z2781 62),Z6802,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4985 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5426 u93 93),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2159,Z5840,Z2159,Z2159⟩,⟨(R u57 Z3021 57),(R Z7796 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),Z5093,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1291 28),(R (R (R Z5516 u32 32) u93 93) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2358 62),Z6067,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3322⟩,⟨⟨Z699,(R Z5204 u117 117),Z699,Z699⟩,⟨(R u1 Z1678 1),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2605,Z6468,Z2605,Z2605⟩,Z3672⟩,⟨⟨Z904,Z5320,Z904,Z904⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R Z5767 u109 109) u127 127),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z2827,(R Z6957 u116 116),Z2827,Z2827⟩,Z3876⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5014,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1103,Z5457,Z1103,Z1103⟩,⟨Z2206,(R Z5857 u117 117),Z2206,Z2206⟩,(R u28 Z3081 28)⟩,⟨⟨Z476,(R (R Z5122 u32 32) u96 96),Z476,Z476⟩,⟨(R u28 Z1342 28),(R (R Z5559 u93 93) u109 109),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2403,Z6144,Z2403,Z2403⟩,Z3384⟩,⟨⟨(R u71 Z745 71),(R (R Z5236 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1741 100),(R (R Z5645 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2659,Z6576,Z2659,Z2659⟩,Z3738⟩,⟨⟨Z938,(R (R (R Z5348 u32 32) u96 96) u117 117),Z938,Z938⟩,⟨Z1975,(R (R Z5785 u117 117) u127 127),Z1975,Z1975⟩,⟨Z2891,Z7328,Z2891,Z2891⟩,(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5037,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1143 7),Z5478,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2270 100),Z5878,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R Z5156 u127 127),(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨Z1459,(R (R Z5586 u93 93) u127 127),Z1459,Z1459⟩,⟨Z2454,Z6296,Z2454,Z2454⟩,Z3505⟩,⟨⟨(R u1 Z814 1),Z5266,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),Z5723,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,(R Z6648 u116 116),Z2684,Z2684⟩,Z3786⟩,⟨⟨Z973,Z5377,Z973,Z973⟩,⟨(R u71 Z2022 71),Z5805,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z7531,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4965 u127 127),Z35,Z35⟩,⟨(R Z1019 u116 116),(R Z5408 u117 117),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u121 Z2117 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2964 121),(R Z7728 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5074 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5503 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2306,Z6020,Z2306,Z2306⟩,Z3231⟩,⟨⟨Z653,Z5184,Z653,Z653⟩,⟨(R Z1577 u32 32),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2561,Z6408,Z2561,Z2561⟩,Z3609⟩,⟨⟨Z882,(R Z5306 u127 127),Z882,Z882⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5753 u109 109),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 Z2789 62),Z6814,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4989 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5433 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2171,Z5844,Z2171,Z2171⟩,⟨(R u57 Z3031 57),(R Z7852 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5098 u117 117),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1305,(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),Z1305,Z1305⟩,⟨(R u62 Z2365 62),Z6076,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3333⟩,⟨⟨Z703,(R (R Z5209 u32 32) u96 96),Z703,Z703⟩,⟨(R u65 Z1695 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,(R Z6488 u116 116),Z2611,Z2611⟩,Z3708⟩,⟨⟨Z908,Z5325,Z908,Z908⟩,⟨Z1931,Z5771,Z1931,Z1931⟩,⟨Z2836,(R Z6990 u116 116),Z2836,Z2836⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5018,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5462,Z1114,Z1114⟩,⟨(R u75 Z2230 75),(R Z5861 u127 127),(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u75 Z1384 75),(R Z5574 u93 93),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2409,Z6240,Z2409,Z2409⟩,Z3413⟩,⟨⟨Z758,(R (R Z5240 u32 32) u96 96),Z758,Z758⟩,⟨(R u100 Z1749 100),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2663 u116 116),Z6592,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3756⟩,⟨⟨Z945,Z5363,Z945,Z945⟩,⟨(R u7 Z1993 7),(R Z5790 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2904 u40 40) u64 64),Z7367,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩,Z4910⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5043 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5482 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2274,Z5906,Z2274,Z2274⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 (R u75 Z577 75) 76),Z5163,(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1470,(R (R Z5601 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R Z2475 u40 40) u64 64),Z6316,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3530⟩,⟨⟨(R u1 Z830 1),Z5274,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1793 100),(R Z5734 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2729,(R Z6668 u116 116),Z2729,Z2729⟩,Z3801⟩,⟨⟨(R u28 Z978 28),(R Z5382 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5809,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u57 Z2948 57),Z7584,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4942⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31625 ok31625)
