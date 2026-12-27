import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s22668 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486529186987256873000) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 1103475376589717516) (lf 125906229436579) (lf 125906229436579)) (lf 114912724033677) (lf 1859763)) (node (node (lf 95118293049477) (lf 8855392017465150701620) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944578930204834) (lf 1103500668712976446) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 121510330671253) (lf 3162391)) (node (node (lf 117110136283283) (lf 9150620988537844842550) (lf 117110136283283) (lf 117110136283283)) (lf 1098977826827436180) (lf 53332690001951) (lf 3441009)) (node (node (lf 1279039888305635348) (lf 8486529212276024311894) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 14295802051) (lf 16577781927) (lf 7896017197248293535772))) (node (node (node (lf 1409359877) (lf 1026922981165400108) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855876) (lf 1103486372243030036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13893198023) (lf 16577650871)) (node (node (lf 1433735) (lf 1053965470187388980) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 792708308187611144) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 122609976533143) (lf 3260709)) (node (node (lf 10671546515) (lf 1008923976758198358) (lf 10671546515) (lf 10671546515)) (lf 9076653868811560468630) (lf 53332690018337) (lf 128653330538524)) (node (node (lf 6375596059) (lf 9150621011627589025888) (lf 6375596059) (lf 6375596059)) (lf 1630279) (lf 15772442795) (lf 9150611967044938924060))) (node (node (node (lf 188423) (lf 981884786404933684) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 1103496268250480666) (lf 57727112241189) (lf 57727112241189)) (lf 132505178595533) (lf 2105591)) (node (node (lf 11879456905) (lf 1008908583326974006) (lf 11879456905) (lf 11879456905)) (node (lf 7583703087) (lf 6125039689778361270292) (lf 7583703087) (lf 7583703087)) (lf 15101272279) (lf 3342663)) (node (node (lf 14563942549) (lf 1117019163908309094) (lf 14563942549) (lf 14563942549)) (lf 104466155389082) (lf 9445746397715736690848) (lf 954863185621057590)) (node (node (lf 123705863954589) (lf 16443015204) (lf 123705863954589) (lf 123705863954589)) (lf 14027366537) (lf 1974507) (lf 1053941280125911080))) (node (node (node (lf 1187977) (lf 1116994974249844788) (lf 1187977) (lf 1187977)) (node (lf 96768366002340) (lf 1103489671851704356) (lf 96768366002340) (lf 96768366002340)) (lf 14698586323) (lf 3482023)) (node (node (lf 14161207443) (lf 1053959972763385910) (lf 14161207443) (lf 14161207443)) (node (lf 1080961228892078224) (lf 7969786166841337839658) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 999920078253801626) (lf 3440993)) (node (node (lf 120407060603027) (lf 1026940576035799124) (lf 120407060603027) (lf 120407060603027)) (lf 5033746499) (lf 130307497681061) (lf 1117015861950873696)) (node (node (lf 15235080355) (lf 1103486371437723656) (lf 15235080355) (lf 15235080355)) (lf 129207314768067) (lf 202317723664464) (lf 9150503887250951602216)))) (node (node (node (node (lf 1106053) (lf 9150620980841263448104) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 1103492968776024076) (lf 99517145063557) (lf 99517145063557)) (lf 8707800064226900869260) (lf 2007269)) (node (node (lf 774704907479523460) (lf 8412679166894570913844) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131661) (lf 1103503967650562116) (lf 26941055131661) (lf 26941055131661)) (lf 9003002017000365523092) (lf 3293463)) (node (node (lf 12147925125) (lf 954875283671515212) (lf 12147925125) (lf 12147925125)) (lf 4228309015) (lf 15101321431) (lf 3375481)) (node (node (lf 86322065875085) (lf 1117021364810612822) (lf 86322065875085) (lf 86322065875085)) (lf 125908377182403) (lf 66527500755045) (lf 8412535038512355262492))) (node (node (node (lf 2483200005) (lf 9150539918246993887276) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707747) (lf 114359142055956) (lf 100616656707747) (lf 100616656707747)) (lf 1695943) (lf 141303956299993)) (node (node (lf 1695919) (lf 1053967669210677300) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 6125012663782550487052) (lf 4228243495) (lf 4228243495)) (lf 9076770979996205891734) (lf 3244331)) (node (node (lf 14429708439) (lf 15705260218) (lf 14429708439) (lf 14429708439)) (lf 450601) (lf 1585320401457315872) (lf 954855489039663144)) (node (node (lf 12819112095) (lf 8855473108646722584676) (lf 12819112095) (lf 12819112095)) (lf 15503777987) (lf 16175177963) (lf 6641602578033813061672))) (node (node (node (lf 1237127) (lf 1053942380442861620) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 1103489671583268896) (lf 57727112241161) (lf 57727112241161)) (lf 15101206733) (lf 2023647)) (node (node (lf 14027202705) (lf 1053954475205165110) (lf 14027202705) (lf 14027202705)) (node (lf 7583703081) (lf 747680008495218710) (lf 7583703081) (lf 7583703081)) (lf 15101272277) (lf 3342673)) (node (node (lf 972865490509791368) (lf 8486466156383682871372) (lf 972865490509791368) (lf 972865490509791368)) (lf 105015911309471) (lf 15369789635) (lf 1116992772206690358)) (node (node (lf 123705863938193) (lf 16443441240) (lf 123705863938193) (lf 123705863938193)) (lf 972891882010476680) (lf 16175128783) (lf 7822239234749645635624))) (node (node (node (lf 221195) (lf 8265060178308352278580) (lf 221195) (lf 221195)) (node (lf 96768365985928) (lf 1103500666968145956) (lf 96768365985928) (lf 96768365985928)) (lf 14430134467) (lf 3227913)) (node (node (lf 1220629) (lf 1080983769551077430) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 14832853205) (lf 3539297)) (node (node (lf 120409073901723) (lf 8855446078252865290324) (lf 120409073901723) (lf 120409073901723)) (lf 15235326147) (lf 1099008066820260004) (lf 1117024658043895920)) (node (node (lf 1351717) (lf 1103500665089097736) (lf 1351717) (lf 1351717)) (lf 1053962173263995074) (lf 16174948529) (lf 8486457129393218813992)))) (node (node (node (node (lf 1204359) (lf 6715425585324827770924) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 134699570495500) (lf 125906229502117) (lf 125906229502117)) (lf 1695823) (lf 16712130791)) (node (node (lf 918828892453707908) (lf 9150548929844295155764) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1351106279510409228) (lf 1103503968455868496) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 52232641372183) (lf 3326235)) (node (node (lf 117108525670533) (lf 1080976073238118476) (lf 117108525670533) (lf 117108525670533)) (lf 100617327796375) (lf 14967070935) (lf 3473785)) (node (node (lf 990879889489084556) (lf 1117018066544164964) (lf 990879889489084556) (lf 990879889489084556)) (lf 15369674949) (lf 66527500754985) (lf 954865386053599260))) (node (node (node (lf 11074084997) (lf 9150611975841031946284) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360931) (lf 1103469879702585366) (lf 100617059360931) (lf 100617059360931)) (lf 62128917192781) (lf 140754200461528)) (node (node (lf 2214731785) (lf 8855473082258443518004) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 7674566187574735667212) (lf 1450159) (lf 1450159)) (lf 53332287348821) (lf 3506485)) (node (node (lf 7896026205551422750854) (lf 1080987068354396256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120606761) (lf 123710025113761) (lf 819754097288069172)) (node (node (lf 14966579355) (lf 1080992568865325158) (lf 14966579355) (lf 14966579355)) (lf 127008023044291) (lf 16175177957) (lf 837768498012127272))) (node (node (node (lf 9740061023700435124228) (lf 954865387664212020) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670217) (lf 1103500666699710496) (lf 3288670217) (lf 3288670217)) (lf 123709085556881) (lf 140753998954686)) (node (node (lf 1812111379) (lf 8265096208204882935862) (lf 1812111379) (lf 1812111379)) (node (lf 97318390276241) (lf 972865487422292000) (lf 97318390276241) (lf 97318390276241)) (lf 2040025) (lf 3473749)) (node (node (lf 118757994430600) (lf 9150593979034708475980) (lf 118757994430600) (lf 118757994430600)) (lf 12819292335) (lf 15772442819) (lf 128657088634964)) (node (node (lf 2885984291) (lf 1103463281693196296) (lf 2885984291) (lf 2885984291)) (lf 118761216049288) (lf 1925351) (lf 1053942379637555240))) (node (node (node (lf 80999653353768227677749252) (lf 8855355988668131672116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 1103500667102363686) (lf 129204361732267) (lf 129204361732267)) (lf 8043744303020015894674) (lf 3195149)) (node (node (lf 46732801122309) (lf 8855446061760190873654) (lf 46732801122309) (lf 46732801122309)) (lf 12550824099) (lf 15101305037) (lf 3457381)) (node (node (lf 981886983952629915) (lf 9150611997831264501844) (lf 981886983952629915) (lf 981886983952629915)) (lf 14161633475) (lf 1892455) (lf 8412471988117571960860)) (node (node (lf 55528894341157) (lf 9127657480) (lf 55528894341157) (lf 55528894341157)) (lf 44535388921869) (lf 2023669) (lf 8412679160297501147176)))) (node (node (node (node (lf 1597587) (lf 8412535047308448284716) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 1103472078591655956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14027448523) (lf 2023639)) (node (node (lf 1302673) (lf 128657491656756) (lf 1302673) (lf 1302673)) (node (lf 130303739125925) (lf 14496366680) (lf 130303739125925) (lf 130303739125925)) (lf 119311441748119) (lf 3244321)) (node (node (lf 1237015) (lf 1008922877246570580) (lf 1237015) (lf 1237015)) (lf 1107989974220161190) (lf 14967038111) (lf 3219847)) (node (node (lf 2214846491) (lf 1117024663613931632) (lf 2214846491) (lf 2214846491)) (lf 117111747289221) (lf 66528037642281) (lf 9150503880653881835548))) (node (node (node (lf 11074183301) (lf 837769598329077812) (lf 11074183301) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 134700241584150) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12396716465226540220432) (lf 2007277)) (node (node (lf 10805715085) (lf 9150666023434607001652) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 792710507210866700) (lf 12819226791) (lf 12819226791)) (lf 123709622509781) (lf 3440961)) (node (node (lf 10805764233) (lf 1080989267377651812) (lf 10805764233) (lf 10805764233)) (lf 105015911211163) (lf 9445746397716005191888) (lf 128654941151284)) (node (node (lf 1318945) (lf 16442818572) (lf 1318945) (lf 1318945)) (lf 13356277897) (lf 15906676909) (lf 981883686087983144))) (node (node (node (lf 11342520453) (lf 1026922981702271028) (lf 11342520453) (lf 11342520453)) (node (lf 92919941079177) (lf 1103473179177041956) (lf 92919941079177) (lf 92919941079177)) (lf 16174948497) (lf 17249018097)) (node (node (lf 12013707411) (lf 9150539923744552026166) (lf 12013707411) (lf 12013707411)) (node (lf 797232803100295312) (lf 792723701350400036) (lf 797232803100295312) (lf 797232803100295312)) (lf 122610245001371) (lf 3408215)) (node (node (lf 87421711769747) (lf 9150666036628746534988) (lf 87421711769747) (lf 87421711769747)) (lf 401441) (lf 57731139018789) (lf 1117010364392734806)) (node (node (lf 12013838499) (lf 1103469878763061256) (lf 12013838499) (lf 12013838499)) (lf 129206375243971) (lf 1892527) (lf 128655344074792))) (node (node (node (lf 112709673787525) (lf 8265096207105371308084) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167055019) (lf 114361021104176) (lf 129205167055019) (lf 129205167055019)) (lf 186922882998292) (lf 3244303)) (node (node (lf 12147925139) (lf 8855464076158700388406) (lf 12147925139) (lf 12147925139)) (lf 169328347742228) (lf 14832738461) (lf 3408231)) (node (node (lf 18143888236565) (lf 1117012568717590614) (lf 18143888236565) (lf 18143888236565)) (lf 55531042021443) (lf 1612345848116068390) (lf 9150359765465805717532)) (node (node (lf 99517145063587) (lf 1103469879031496716) (lf 99517145063587) (lf 99517145063587)) (lf 1495237412451287052) (lf 2023651) (lf 1117012565630582824))))) (node (node (node (node (node (lf 286725) (lf 8855464068462118993960) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 96766418878476) (lf 99517413531813) (lf 99517413531813)) (lf 130306155323533) (lf 1728691)) (node (node (lf 112710479093893) (lf 9150539922645040398388) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053944579064422562) (lf 134702925938750) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9003002018649834406084) (lf 3211543)) (node (node (lf 10537312389) (lf 1080992565644099638) (lf 10537312389) (lf 10537312389)) (lf 134152566636692) (lf 123710025195735) (lf 3457393)) (node (node (lf 1279039888305586188) (lf 8855464093750886432854) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 15369543875) (lf 15503777959) (lf 8412526031313100505116))) (node (node (node (lf 2483101701) (lf 128655344107564) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1103489670777962516) (lf 1368103) (lf 1368103)) (lf 14966972619) (lf 2039929)) (node (node (lf 1695879) (lf 8855446060660679245876) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 972852293282758664) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9076798002144061571270) (lf 3162407)) (node (node (lf 12282159251) (lf 1117010367815286870) (lf 12282159251) (lf 12282159251)) (lf 450613) (lf 53332689952801) (lf 1116978478555529244)) (node (node (lf 6375596055) (lf 1117021365481701472) (lf 6375596055) (lf 6375596055)) (lf 12027736546106338197510) (lf 15772246187) (lf 9150620974244193681436))) (node (node (node (lf 319495) (lf 8264961099116549947444) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 1103500666297057306) (lf 3288670247) (lf 3288670247)) (lf 15101206735) (lf 2105567)) (node (node (lf 14026940553) (lf 1026922981836488758) (lf 14026940553) (lf 14026940553)) (node (lf 3288703017) (lf 7305631310497920057364) (lf 3288703017) (lf 3288703017)) (lf 16711885015) (lf 3440973)) (node (node (lf 14563844233) (lf 136355146842232) (lf 14563844233) (lf 14563844233)) (lf 102816283967642) (lf 9445746396616225063072) (lf 1008906381149601846)) (node (node (lf 15100813471) (lf 16443113520) (lf 15100813471) (lf 15100813471)) (lf 14564237449) (lf 16175161551) (lf 8855247895680004816936))) (node (node (node (lf 11342585993) (lf 7822338320538517733428) (lf 11342585993) (lf 11342585993)) (node (lf 792726454291169416) (lf 1103490771363348516) (lf 792726454291169416) (lf 792726454291169416)) (lf 14295916739) (lf 3514795)) (node (node (lf 12013756563) (lf 8855401025763917086774) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 972874283515314224) (lf 12282405043) (lf 12282405043)) (lf 990912328639266970) (lf 3473761)) (node (node (lf 120409073885339) (lf 1035947775290556500) (lf 120409073885339) (lf 120409073885339)) (lf 13356277955) (lf 125909316706469) (lf 128658296594534)) (node (node (lf 12013887651) (lf 1103489669972656136) (lf 12013887651) (lf 12013887651)) (lf 981897982156300482) (lf 202317723664432) (lf 7896161319033439420456)))) (node (node (node (node (lf 1204357) (lf 1080992564704575528) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 1103496267310956556) (lf 125906229469349) (lf 125906229469349)) (lf 8707854109071898132620) (lf 2007253)) (node (node (lf 918820095555379332) (lf 8486466143189543338036) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741897609229) (lf 1103496271203270726) (lf 24741897609229) (lf 24741897609229)) (lf 9003002018649834291348) (lf 3326231)) (node (node (lf 14295408773) (lf 119860459159628) (lf 14295408773) (lf 14295408773)) (lf 3691307031) (lf 123710025162911) (lf 3408249)) (node (node (lf 88521223348365) (lf 9150666042126304673878) (lf 88521223348365) (lf 88521223348365)) (lf 14295867589) (lf 57731273498665) (lf 1053942378832248860))) (node (node (node (lf 4630814725) (lf 9150548925446248644652) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 1103500665894404116) (lf 100617059377319) (lf 100617059377319)) (lf 1827023) (lf 140754200477940)) (node (node (lf 927837191354318982) (lf 8855464075059188760628) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 7305604284502109274124) (lf 11879702699) (lf 11879702699)) (lf 9076798002144061472918) (lf 3440941)) (node (node (lf 14429905047) (lf 136354073100408) (lf 14429905047) (lf 14429905047)) (lf 991287) (lf 1585320401054597152) (lf 963862688294420520)) (node (node (lf 14966595743) (lf 9150621013826612281444) (lf 14966595743) (lf 14966595743)) (lf 14430101703) (lf 15906726117) (lf 981879288041406504))) (node (node (node (lf 1368199) (lf 8855256909476329340980) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 1103490771094913056) (lf 2751766537) (lf 2751766537)) (lf 16174948557) (lf 2023615)) (node (node (lf 7674638256168252833928) (lf 9150503894947532996662) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318524526761) (lf 855766399552307222) (lf 97318524526761) (lf 97318524526761)) (lf 1777877) (lf 3375445)) (node (node (lf 118757994446996) (lf 9150548943038434689100) (lf 118757994446996) (lf 118757994446996)) (lf 12819325111) (lf 15369789603) (lf 136351925198968)) (node (node (lf 15100813457) (lf 16443490398) (lf 15100813457) (lf 15100813457)) (lf 114362498449544) (lf 16175128751) (lf 7896026211044618059816))) (node (node (node (lf 352267) (lf 8412634130898297126964) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1103503965503078436) (lf 1400875) (lf 1400875)) (lf 14430134419) (lf 3260681)) (node (node (lf 46731190509587) (lf 1117012566570106934) (lf 46731190509587) (lf 46731190509587)) (lf 12550856883) (lf 14832853197) (lf 3375461)) (node (node (lf 120409073868947) (lf 9150593983432754987092) (lf 120409073868947) (lf 120409073868947)) (lf 13624729795) (lf 1099004218327990436) (lf 6641584557038233780252)) (node (node (lf 55528894275619) (lf 118756383326216) (lf 55528894275619) (lf 55528894275619)) (lf 1053962173398212802) (lf 132507057660081) (lf 8855392010868080934952)))) (node (node (node (node (lf 1335431) (lf 8412526040109193527340) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 9396092940) (lf 125905692565637) (lf 125905692565637)) (lf 5436465227) (lf 16712130775)) (node (node (lf 253969) (lf 1008926175378800692) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 134704133898320) (lf 97318390292645) (lf 97318390292645)) (lf 1540282755513507910) (lf 3391773)) (node (node (lf 117110136348821) (lf 1117004870257147980) (lf 117110136348821) (lf 117110136348821)) (lf 105015642742935) (lf 14967070927) (lf 3506553)) (node (node (lf 990878240020267148) (lf 1080990369036763238) (lf 990878240020267148) (lf 990878240020267148)) (lf 14295801989) (lf 66528037642341) (lf 1026922980091658268))) (node (node (node (lf 10000375941) (lf 9150620983040286703660) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 1103472078725873686) (lf 127005875298467) (lf 127005875298467)) (lf 62128917192721) (lf 2105589)) (node (node (lf 5435957257) (lf 9150620987438333214772) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 7969732107153134878732) (lf 11745452199) (lf 11745452199)) (lf 66526426882133) (lf 3522869)) (node (node (lf 10805764245) (lf 1117015865373425760) (lf 10805764245) (lf 10805764245)) (lf 991273) (lf 123709890896033) (lf 102266662084660)) (node (node (lf 12819095703) (lf 1117021365884354662) (lf 12819095703) (lf 12819095703)) (lf 8486466157489704943750) (lf 16175177933) (lf 7527082322370501181480))) (node (node (node (lf 1188959098322862084) (lf 963872586918969396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7046832169) (lf 1103503965234642976) (lf 7046832169) (lf 7046832169)) (lf 132505178579089) (lf 2105593)) (node (node (lf 1812127763) (lf 8412670160794827784246) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833321) (lf 747687705076613156) (lf 132503030833321) (lf 132503030833321)) (lf 121510733439179) (lf 3490133)) (node (node (lf 1269787) (lf 9150611993433217990732) (lf 1269787) (lf 1269787)) (lf 12819292319) (lf 15772442787) (lf 1117009264881107028)) (node (node (lf 2886000675) (lf 1103464381204840456) (lf 2886000675) (lf 2886000675)) (lf 1663051) (lf 1925327) (lf 9150404808059149271080))) (node (node (node (lf 81000833945388945089052676) (lf 9150503893848021368884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 1103496269324222506) (lf 102815948431523) (lf 102815948431523)) (lf 1744981) (lf 3244301)) (node (node (lf 10182836931262867980292) (lf 9150593966940080570422) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550824083) (lf 15101304989) (lf 3506533)) (node (node (lf 981886983818403986) (lf 9150621005030519259220) (lf 981886983818403986) (lf 981886983818403986)) (lf 15235375299) (lf 57731273252903) (lf 8486258964412544385052)) (node (node (lf 88253503491431971867082756) (lf 1103463281961631756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 42336231399437) (lf 2007267) (lf 8855401018067335692328)))) (node (node (node (node (lf 1597603) (lf 1053942379905990700) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 1103473178103300116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027448519) (lf 2023607)) (node (node (lf 1433745) (lf 1117012566435889204) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 134705073422430) (lf 97318390243469) (lf 97318390243469)) (lf 122610110881991) (lf 3277089)) (node (node (lf 10256632915856606773254) (lf 128657089052756) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1107989974220161174) (lf 8265145767599913156766) (lf 3416479)) (node (node (lf 2214846487) (lf 8486529217773582450784) (lf 2214846487) (lf 2214846487)) (lf 125907840311429) (lf 15906726091) (lf 9150548916650155622428))) (node (node (node (lf 13221666949) (lf 7527091336166825705524) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707362447494) (lf 1103469879971020826) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12396716473473078771728) (lf 2007261)) (node (node (lf 11879456909) (lf 918836590779400246) (lf 11879456909) (lf 11879456909)) (node (lf 1433767) (lf 972854492306014220) (lf 1433767) (lf 1433767)) (lf 14564384981) (lf 3522881)) (node (node (lf 14563942551) (lf 1117018064396681316) (lf 14563942551) (lf 14563942551)) (lf 102816351084699) (lf 8302034753247350751392) (lf 128654940471307)) (node (node (lf 6509830173) (lf 16442900502) (lf 6509830173) (lf 6509830173)) (lf 14027382921) (lf 15906480301) (lf 8264952085320225423400))) (node (node (node (lf 1122437) (lf 1035930180957028404) (lf 1122437) (lf 1122437)) (node (lf 97318121824393) (lf 1103475378200330276) (lf 97318121824393) (lf 97318121824393)) (lf 132506252353681) (lf 17249018081)) (node (node (lf 14161191059) (lf 981902378725457974) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328744) (lf 972867686445547556) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 120410684874907) (lf 3424599)) (node (node (lf 102815008792731) (lf 8412679184486756958292) (lf 102815008792731) (lf 102815008792731)) (lf 175926021586976) (lf 195720049893444) (lf 1026943869403299936)) (node (node (lf 15235063971) (lf 1103472077786349576) (lf 15235063971) (lf 15235063971)) (lf 129207314784459) (lf 1080992568866095278) (lf 1116994973444538408))) (node (node (node (lf 95118293082253) (lf 8412670159695316156468) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 1103500667773452336) (lf 129205167022243) (lf 129205167022243)) (lf 186922681532436) (lf 3260687)) (node (node (lf 14295408787) (lf 9150611981338590085174) (lf 14295408787) (lf 14295408787)) (lf 99517816152213) (lf 8265136760400524181660) (lf 3457383)) (node (node (lf 18143888236557) (lf 8412724221582542372950) (lf 18143888236557) (lf 18143888236557)) (lf 55531042086981) (lf 196819494158374) (lf 6715425576528734748700)) (node (node (lf 125905424130211) (lf 87970325725196) (lf 125905424130211) (lf 125905424130211)) (lf 114912724082885) (lf 2023635) (lf 8412724196293774934056))))) (node (node (node (node (node (lf 286739) (lf 9150611973642008690728) (lf 286739) (lf 286739)) (node (lf 95119098552453) (lf 1103486371706159116) (lf 95119098552453) (lf 95119098552453)) (lf 8707854109071898132676) (lf 1108019663920054450)) (node (node (lf 112711552835717) (lf 981902378591240244) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 1103492972534120516) (lf 1417261) (lf 1417261)) (lf 9003002018649834406036) (lf 3227927)) (node (node (lf 12147990677) (lf 1117021362663129142) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 15101321435) (lf 3482023)) (node (node (lf 88521223397525) (lf 9150611998930776129622) (lf 88521223397525) (lf 88521223397525)) (lf 117111747289283) (lf 1108012517094375590) (lf 1053941279320604700))) (node (node (node (lf 4630585349) (lf 1116994973712973868) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 1103492969312894996) (lf 56628540153895) (lf 56628540153895)) (lf 1695947) (lf 8121032793)) (node (node (lf 1433759) (lf 9150593965840568942644) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 6124985642184786214924) (lf 3154468903) (lf 3154468903)) (lf 8191327264458147414166) (lf 3309863)) (node (node (lf 14429642899) (lf 123159933567072) (lf 14429642899) (lf 14429642899)) (lf 3691421737) (lf 53332287299617) (lf 810740300963545128)) (node (node (lf 10805829787) (lf 9150666047623862812768) (lf 10805829787) (lf 10805829787)) (lf 13893165251) (lf 129207851638955) (lf 1117021360918298652))) (node (node (node (lf 581639) (lf 8412535051706494795828) (lf 581639) (lf 581639)) (node (lf 2751782921) (lf 1103472079396962336) (lf 2751782921) (lf 2751782921)) (lf 16174948559) (lf 2105535)) (node (node (lf 11879587985) (lf 128655344189494) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 7674566191972782178324) (lf 62125695672361) (lf 62125695672361)) (lf 1777879) (lf 3457357)) (node (node (lf 14563942537) (lf 1117024661466447984) (lf 14563942537) (lf 14563942537)) (lf 855786745484361882) (lf 15504023779) (lf 1026920779659116598)) (node (node (lf 10805813393) (lf 16443228222) (lf 10805813393) (lf 10805813393)) (lf 14564335753) (lf 16175161519) (lf 9150395800859894513704))) (node (node (node (lf 1384585) (lf 7896125296833490157620) (lf 1384585) (lf 1384585)) (node (lf 92919873962120) (lf 1103492970386636836) (lf 92919873962120) (lf 92919873962120)) (lf 14295916691) (lf 3178761)) (node (node (lf 14161240211) (lf 9150548930943806783542) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 999919527894007962) (lf 3490145)) (node (node (lf 102815008776339) (lf 1117012568583372884) (lf 102815008776339) (lf 102815008776339)) (lf 13624713411) (lf 130307497435301) (lf 1117019160485757030)) (node (node (lf 15235113123) (lf 1103490769484300296) (lf 15235113123) (lf 15235113123)) (lf 1053955576194228418) (lf 1657386792259289136) (lf 8265096200508301541416)))) (node (node (node (node (lf 1335429) (lf 1117021361723605032) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 114358605185036) (lf 125905424130181) (lf 125905424130181)) (lf 8707854107422429315212) (lf 2007221)) (node (node (lf 918828891648401540) (lf 1053959972629168180) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 1103496271471706186) (lf 26941055082509) (lf 26941055082509)) (lf 1761367) (lf 3162395)) (node (node (lf 14295670933) (lf 1026932877709574220) (lf 14295670933) (lf 14295670933)) (lf 34638307581975) (lf 15101321423) (lf 3424633)) (node (node (lf 720662262378037388) (lf 1117015867520909408) (lf 720662262378037388) (lf 720662262378037388)) (lf 15369609413) (lf 66528037642343) (lf 8855256896282189807644))) (node (node (node (lf 9463472261) (lf 1117012565899018284) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 1103503964429336596) (lf 127005338443943) (lf 127005338443943)) (lf 1712209) (lf 1153058410315284696)) (node (node (lf 1140957193) (lf 9150611980239078457396) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 6125039685380314759180) (lf 11879702695) (lf 11879702695)) (lf 9076798001593970114710) (lf 3522861)) (node (node (lf 100615985488019) (lf 1026943872825852000) (lf 100615985488019) (lf 100615985488019)) (lf 434217) (lf 123710025212113) (lf 1008898684568207400)) (node (node (lf 10671579287) (lf 1117021365750136932) (lf 10671579287) (lf 10671579287)) (lf 15503843527) (lf 15906726093) (lf 9150359772062875484200))) (node (node (node (lf 1630343) (lf 9150404814656219037748) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 1103496268653133856) (lf 7046766629) (lf 7046766629)) (lf 14027432081) (lf 16577716415)) (node (node (lf 1204243) (lf 7896161326730020814902) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 6125039693076896153626) (lf 132503030849709) (lf 132503030849709)) (lf 1843417) (lf 3391829)) (node (node (lf 118757323341960) (lf 1117012568046501964) (lf 118757323341960) (lf 118757323341960)) (lf 12819325103) (lf 15504007363) (lf 1008922873824018516)) (node (node (lf 1008894837821505680) (lf 2007144) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 118760544960648) (lf 1974479) (lf 8412535045109425029160))) (node (node (node (lf 1155085) (lf 8486421107193269551156) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 134701181108260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14698569923) (lf 3293449)) (node (node (lf 46732801122323) (lf 8412724203990356328502) (lf 46732801122323) (lf 46732801122323)) (lf 12282388643) (lf 14832853149) (lf 3391845)) (node (node (lf 837756402579759250) (lf 8486529211176512684116) (lf 837756402579759250) (lf 837756402579759250)) (lf 14161600707) (lf 9003074083391570215076) (lf 6715371533333206204444)) (node (node (lf 55528357437477) (lf 1103503963624030216) (lf 55528357437477) (lf 55528357437477)) (lf 1679437) (lf 141303419117745) (lf 9150539916047970631720)))) (node (node (node (node (lf 1597575) (lf 1053941280394346540) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1103469879568367636) (lf 125906229436549) (lf 125906229436549)) (lf 5436465223) (lf 16712130743)) (node (node (lf 81605370723245044590002182) (lf 1026940573888315444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1103503968992739416) (lf 97318390292621) (lf 97318390292621)) (lf 1540282755513507862) (lf 3440925)) (node (node (lf 117110136283269) (lf 963886880972783700) (lf 117110136283269) (lf 117110136283269)) (lf 135802505322647) (lf 14967070879) (lf 3539321)) (node (node (lf 990879889489035404) (lf 1117019166055792742) (lf 990879889489035404) (lf 990879889489035404)) (lf 15369543813) (lf 62129454227497) (lf 128655343976476))) (node (node (node (lf 11074117765) (lf 1117021361992040492) (lf 11074117765) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 91269531746326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12396716473473078771788) (lf 2105581)) (node (node (lf 5436088337) (lf 1080992565509881908) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 7969759128750899150860) (lf 12819226795) (lf 12819226795)) (lf 66526963769431) (lf 3350935)) (node (node (lf 10134659209) (lf 1035953271103864932) (lf 10134659209) (lf 10134659209)) (lf 105015911276715) (lf 123709622460577) (lf 1008905281637974068)) (node (node (lf 14966579351) (lf 9150666050922397696102) (lf 14966579351) (lf 14966579351)) (lf 14027382981) (lf 16175177901) (lf 7822230227550390878248))) (node (node (node (lf 1188972292462395396) (lf 119859251150900) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7046766601) (lf 134700912672800) (lf 7046766601) (lf 7046766601)) (lf 16175079633) (lf 2105585)) (node (node (lf 10134659219) (lf 1053958873251741750) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 7969759141945038684196) (lf 132503030833297) (lf 132503030833297)) (lf 121510733373595) (lf 3539285)) (node (node (lf 10404098780955983101962) (lf 9150621000632472748108) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 860289795624386718) (lf 8634112179769926238370) (lf 1008923973335646294)) (node (node (lf 11208532131) (lf 82472499068936) (lf 11208532131) (lf 11208532131)) (lf 120410416455883) (lf 1925295) (lf 1026922980896964648))) (node (node (node (lf 81000834017446539126980612) (lf 7896161325630509187124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1103500667370799146) (lf 129204227498147) (lf 129204227498147)) (lf 48933972254741) (lf 3162383)) (node (node (lf 10182981059645083369476) (lf 8486529194683838267446) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 6863008549520194945170) (lf 14832804045) (lf 3539301)) (node (node (lf 981886983952621714) (lf 1117021364676395092) (lf 981886983952621714) (lf 981886983952621714)) (lf 8338874188302428700867) (lf 196819561537606) (lf 8855193845887406506012)) (node (node (lf 88255274378863047984037892) (lf 1103464381473275916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535388872717) (lf 2007251) (lf 9150548923247225389096)))) (node (node (node (node (lf 873787397950718084) (lf 9150404810258172526636) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 1103475377126588436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14966989007) (lf 16577781975)) (node (node (lf 1695889) (lf 8412724202890844700724) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 6494001586253917896712) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 119311441649815) (lf 3178789)) (node (node (lf 10256777031044682629126) (lf 1080980471284629588) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1107986125593821334) (lf 1843297) (lf 3383707)) (node (node (lf 2080595991) (lf 8855464099248444571744) (lf 2080595991) (lf 2080595991)) (lf 125908377182341) (lf 15906726059) (lf 9150593952646429409308))) (node (node (node (lf 13221798021) (lf 7822239241346715402292) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1103472078994309146) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14027448525) (lf 1941725)) (node (node (lf 14026940557) (lf 954865387798429750) (lf 14026940557) (lf 14026940557)) (node (lf 1564847) (lf 6125012668180596998164) (lf 1564847) (lf 1564847)) (lf 14564384981) (lf 3547567)) (node (node (lf 14563860617) (lf 128658297012326) (lf 14563860617) (lf 14563860617)) (lf 104466155454634) (lf 9445746397716005191840) (lf 1116991672695062580)) (node (node (lf 10625756950164884652048) (lf 16442933274) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14564253833) (lf 8855504637150434525356) (lf 8412526037910170271784))) (node (node (node (lf 11342520453) (lf 128655344173108) (lf 11342520453) (lf 11342520453)) (node (lf 97318121808009) (lf 96768029491236) (lf 97318121808009) (lf 97318121808009)) (lf 8855446076609906966672) (lf 17248952545)) (node (node (lf 10403111059) (lf 8265105215404137693238) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 792724800862027814) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 999920078253867210) (lf 3318163)) (node (node (lf 120407194837147) (lf 8855401042256591503444) (lf 120407194837147) (lf 120407194837147)) (lf 1597507) (lf 195720049893412) (lf 1035951068658057312)) (node (node (lf 11476983971) (lf 1103473177297993736) (lf 11476983971) (lf 11476983971)) (lf 120410416439491) (lf 1974385) (lf 8412634124301227360296))) (node (node (node (lf 112710479126669) (lf 8486457135990288580660) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199746654370) (lf 118759067680816) (lf 837765199746654370) (lf 837765199746654370)) (lf 1531272257522401300) (lf 3195157)) (node (node (lf 99516339626131) (lf 1053968768856539190) (lf 99516339626131) (lf 99516339626131)) (lf 134152566751396) (lf 1826911) (lf 3285391)) (node (node (lf 15944730714125) (lf 8855446079352376918102) (lf 15944730714125) (lf 15944730714125)) (lf 55531042021381) (lf 15504007367) (lf 7527082315773431414812)) (node (node (lf 99517413499043) (lf 1103472078054785036) (lf 99517413499043) (lf 99517413499043)) (lf 114912724082829) (lf 2023603) (lf 8486511172588747358248))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855473075661373751336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 1103489670241091596) (lf 125905692598437) (lf 125905692598437)) (lf 8117504253868195217548) (lf 2040053)) (node (node (lf 112711552966797) (lf 8265105214304626065460) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 1103496271069052996) (lf 26941055131685) (lf 26941055131685)) (lf 9002984002601856041108) (lf 3277079)) (node (node (lf 14295474325) (lf 9150666024534118629430) (lf 14295474325) (lf 14295474325)) (lf 4228309031) (lf 123710025162959) (lf 3252619)) (node (node (lf 88521223397517) (lf 9150621006130030886998) (lf 88521223397517) (lf 88521223397517)) (lf 125907840311491) (lf 62129454243941) (lf 9150395794262824747036))) (node (node (node (lf 4630618117) (lf 9150503889449974857772) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 1103496267847827476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14966972615) (lf 206716307046488)) (node (node (lf 1695903) (lf 8486529193584326639668) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 7305577262904345001996) (lf 4228243499) (lf 4228243499)) (lf 9076798002144061571222) (lf 3162411)) (node (node (lf 12282224791) (lf 125358956822628) (lf 12282224791) (lf 12282224791)) (lf 8120623157) (lf 1585320401457315920) (lf 819747500218302504)) (node (node (lf 10805829783) (lf 1053968771943546980) (lf 10805829783) (lf 10805829783)) (lf 14430036163) (lf 1062978719843958954) (lf 9150666010240467468316))) (node (node (node (lf 1122439) (lf 8486322028001467220020) (lf 1122439) (lf 1122439)) (node (lf 7046766631) (lf 96767761055776) (lf 7046766631) (lf 7046766631)) (lf 132506252353743) (lf 17248805055)) (node (node (lf 14027071633) (lf 1116994974384062518) (lf 14027071633) (lf 14027071633)) (node (lf 7583703085) (lf 8191075026037589147668) (lf 7583703085) (lf 7583703085)) (lf 15101272277) (lf 3244369)) (node (node (lf 87970997764232) (lf 9150539935839179931724) (lf 87970997764232) (lf 87970997764232)) (lf 1564735) (lf 15772459235) (lf 128655075369014)) (node (node (lf 15100813469) (lf 16443277380) (lf 15100813469) (lf 15100813469)) (lf 118761216065732) (lf 1974503) (lf 837769597523771432))) (node (node (node (lf 106507) (lf 981896881033019444) (lf 106507) (lf 106507)) (node (lf 96768366002312) (lf 1103496268921569316) (lf 96768366002312) (lf 96768366002312)) (lf 14698602707) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 128657491673142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 15101305051) (lf 3514795)) (node (node (lf 120407194820755) (lf 8412724220483030745172) (lf 120407194820755) (lf 120407194820755)) (lf 14161584323) (lf 1099008066820260036) (lf 136355146424440)) (node (node (lf 8338730055520019054755) (lf 1103496267042521096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1053962173398221003) (lf 17248952497) (lf 8412670153098246389800)))) (node (node (node (node (lf 1597573) (lf 9150666016837537234984) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 1103503963892465676) (lf 99517413499013) (lf 99517413499013)) (lf 8707854109071898083468) (lf 2040055)) (node (node (lf 918828892453732493) (lf 8855401024664405458996) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1351106279510458404) (lf 1103500669920936016) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 48934106488855) (lf 3195163)) (node (node (lf 99516339626117) (lf 128656552181836) (lf 99516339626117) (lf 99516339626117)) (lf 105015642841239) (lf 15101321375) (lf 3449251)) (node (node (lf 990879889489084564) (lf 1035953273251348580) (lf 990879889489084564) (lf 990879889489084564)) (lf 13758931077) (lf 62129454243881) (lf 9150404801462079504412))) (node (node (node (lf 10000343173) (lf 8486529189186280128556) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 122055723565076) (lf 127005875314855) (lf 127005875314855)) (lf 62128917192783) (lf 136905708437720)) (node (node (lf 5435957261) (lf 1053968768722321460) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 7305631306099873546252) (lf 12819243183) (lf 12819243183)) (lf 1777753) (lf 3473717)) (node (node (lf 118209782145171) (lf 128657894359136) (lf 118209782145171) (lf 118209782145171)) (lf 991285) (lf 141302345490641) (lf 1116985075625295912)) (node (node (lf 12819095707) (lf 9150666049822886068324) (lf 12819095707) (lf 12819095707)) (lf 15503909063) (lf 15906726061) (lf 6715425583125804515368))) (node (node (node (lf 1122313) (lf 918836590645182516) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 114359947362336) (lf 57727112224777) (lf 57727112224777)) (lf 132506252353741) (lf 1827007)) (node (node (lf 1543675923) (lf 981901279213813814) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 7305631313796454940698) (lf 132503030849705) (lf 132503030849705)) (lf 16711950553) (lf 3424597)) (node (node (lf 118757994446984) (lf 8486511192379956658252) (lf 118757994446984) (lf 118757994446984)) (lf 12819325087) (lf 15504007331) (lf 1026937272333533268)) (node (node (lf 1335331) (lf 1103458883646619656) (lf 1335331) (lf 1335331)) (lf 118761216065672) (lf 1974447) (lf 8486322021404397453352))) (node (node (node (lf 42334217805837) (lf 1053954475070947380) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 1103496269055787046) (lf 102816082665643) (lf 102816082665643)) (lf 14698569875) (lf 3326217)) (node (node (lf 46732801187861) (lf 1053965470321606710) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 15101305045) (lf 3424613)) (node (node (lf 981871590655615122) (lf 8855464092651374805076) (lf 981871590655615122) (lf 981871590655615122)) (lf 15235342531) (lf 1099008066820014244) (lf 7895963154052764991516)) (node (node (lf 55528894308389) (lf 134699302060040) (lf 55528894308389) (lf 55528894308389)) (lf 44535388921925) (lf 1153054011597390000) (lf 8265105207707556298792)))) (node (node (node (node (lf 1335443) (lf 9150395803058917769260) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 87970862596116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6376005711) (lf 2023655)) (node (node (lf 1187975) (lf 1035947773143072820) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 134704670769240) (lf 95119232770189) (lf 95119232770189)) (lf 1540279456911376406) (lf 3522845)) (node (node (lf 7822230220957683957892) (lf 119860996030548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855784546461073558) (lf 14967038159) (lf 3187075)) (node (node (lf 1302559) (lf 136355147104376) (lf 1302559) (lf 1302559)) (lf 125908377247941) (lf 66527500738601) (lf 1116994972639232028))) (node (node (node (lf 13221601413) (lf 9150666019036560490540) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1103496267982045206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12396644407632502292496) (lf 2105565)) (node (node (lf 9731940489) (lf 1117021362528911412) (lf 9731940489) (lf 9731940489)) (node (lf 1433771) (lf 7969786150348663422988) (lf 1433771) (lf 1433771)) (lf 66526963769429) (lf 3408193)) (node (node (lf 14563860629) (lf 128658162794596) (lf 14563860629) (lf 14563860629)) (lf 105015911276699) (lf 141302345375905) (lf 128654940471303)) (node (node (lf 14966841503) (lf 1117024664687673456) (lf 14966841503) (lf 14966841503)) (lf 14564253893) (lf 15906676941) (lf 7896017203845363302440))) (node (node (node (lf 1188972292932182022) (lf 1008908583192756276) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318121824421) (lf 10738270240) (lf 97318121824421) (lf 97318121824421)) (lf 15101206673) (lf 2105569)) (node (node (lf 10403094675) (lf 8855392018564662329398) (lf 10403094675) (lf 10403094675)) (node (lf 132503030800529) (lf 7969786163542802956324) (lf 132503030800529) (lf 132503030800529)) (lf 122610245066907) (lf 3359063)) (node (node (lf 10404098780955983101962) (lf 1117021364139524172) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 516129) (lf 1876069) (lf 1026938371845161046)) (node (node (lf 11476967587) (lf 1103466580228128776) (lf 11476967587) (lf 11476967587)) (lf 120410282221763) (lf 1892559) (lf 1035930180151722024))) (node (node (node (lf 86321394720901) (lf 981901279079596084) (lf 86321394720901) (lf 86321394720901)) (node (lf 129205167038635) (lf 1103496269726875696) (lf 129205167038635) (lf 129205167038635)) (lf 186922882998340) (lf 3211535)) (node (node (lf 10537312403) (lf 1053967669344895030) (lf 10537312403) (lf 10537312403)) (lf 3557072917) (lf 14832803997) (lf 3359079)) (node (node (lf 1286173) (lf 9150666041026793046100) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 196819561537574) (lf 9150341751067296202780)) (node (node (lf 95119098552483) (lf 1103466580496564236) (lf 95119098552483) (lf 95119098552483)) (lf 1495239061920104516) (lf 2007219) (lf 1026940573083009064)))) (node (node (node (node (lf 872488965) (lf 119859251085356) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 96766955749396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1712335) (lf 16577781943)) (node (node (lf 1302663) (lf 8486511179185817124916) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 747672311913824264) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 118211661586583) (lf 3195173)) (node (node (lf 10256777044238822162438) (lf 1117009268303659092) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1107989974220062870) (lf 53332690018385) (lf 819740903148535836)) (node (node (lf 4228112411) (lf 9150612004428334268512) (lf 4228112411) (lf 4228112411)) (lf 8412670172895966150788) (lf 15772442827) (lf 8486529180390187106332))) (node (node (node (lf 73735) (lf 7896026217641687826484) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 1103489671180615706) (lf 1384489) (lf 1384489)) (lf 123709085573325) (lf 140753864851676)) (node (node (lf 10805715081) (lf 119859251167286) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 7305604288900155785236) (lf 1450033) (lf 1450033)) (lf 15101272279) (lf 3162439)) (node (node (lf 10805747849) (lf 1080990366889279590) (lf 10805747849) (lf 10805747849)) (lf 104466155454618) (lf 9445746397716005126304) (lf 102266796302390)) (node (node (lf 10805829789) (lf 16442982432) (lf 10805829789) (lf 10805829789)) (lf 14564335813) (lf 16175161575) (lf 8486313014205142695976))) (node (node (node (lf 11342585993) (lf 1080966177230815284) (lf 11342585993) (lf 11342585993)) (node (lf 792726454291169416) (lf 1103486373316771876) (lf 792726454291169416) (lf 792726454291169416)) (lf 14430150867) (lf 3195139)) (node (node (lf 12013723795) (lf 8412679167994082541622) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026295952) (lf 855775195645329446) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 999920078253867162) (lf 3408225)) (node (node (lf 102814874558611) (lf 9150548947436481200212) (lf 102814874558611) (lf 102814874558611)) (lf 4765294659) (lf 195719848296484) (lf 128657893941344)) (node (node (lf 12013854883) (lf 1103475376321282056) (lf 12013854883) (lf 12013854883)) (lf 129207314800843) (lf 62129454063665) (lf 8855355982071061905448))) (node (node (node (lf 112711552868493) (lf 1053958873117524020) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053937981860438178) (lf 11812012080) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117112149942421) (lf 3277077)) (node (node (lf 117108525670547) (lf 8855473083357955145782) (lf 117108525670547) (lf 117108525670547)) (lf 134152566751380) (lf 53332690001999) (lf 3408241)) (node (node (lf 18143888187405) (lf 9150593984532266614870) (lf 18143888187405) (lf 18143888187405)) (lf 13758931139) (lf 15504007335) (lf 7822230220953321111580)) (node (node (lf 125905692565667) (lf 1103473177566429196) (lf 125905692565667) (lf 125905692565667)) (lf 112713566560397) (lf 1859795) (lf 9150593959243499175976))))))
set_option maxRecDepth 524288 in
private def p22668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e21285da978b02e40554bc389d6138a5cec0c717392f060d580c716f92efe306860904392ef62798194977700b40454bb988ce13725dbc1ad01ba05b25dac5bb0819135e26b89688a83133429dc5410c6e14ea5d9c605161a00742a4821e80eb035c0d2818502d9009e057802707ea01d25c7c5ab171d03960b6817101ca13725c8c55317212ec63518042975f0abc16e4b4786de0db430242a780d60a9c5a34bad8bd20b725d5c3c502952ea617182fc974f03440144ba5809206cc0554057848a015a5d1c6190cae14243284073803e0fd40298b6300e52e862d685a6973f151c2b34b8985620b622f6c049171117ae2f685eb0c7d2e7629881cc961306dc5844b9b8976117c0f045c38b8602aa5c9c6550c7d0c5606a813081e706cc0248b92805300a417b80f2861f0c54187860496130af45844b998b52169a5abc52503792cfe586821a95f7169c2a38553043d1c761b183b28e372c3410f471986be0112387c41b07651c161c685668dfb112c2f746fb8b5a18fa06fc01701be0bfc10f46f7817a2d5a377c5af053d0da61b483670c091916322863e8dcf194c316431f857a0d5218bc3170bfa0c7a299c66900a1089e084853280e3105c113406780ce01c2352c0c515f50e8e03386a480a300fc0284055807e015203ac06700e909b6035826c82af01a40ab4045808a0e8a08ec0410239047e020811e8237010408d407380ce01ca1fbc43107ed1b6e38786da8d7b1c3c37746938e361a4a35dc6bd0d751ace35e86b28d5b1af435646978d7a1a5a372c6e70dc91b4e37386d28de31c1437d46c58e0a1b12364c7050de11ad638e86f68d3f1ad4364469b8dfa1a6a003c719000d197e38c869e800f197c003404380862cfa5a4c0d300822d22595c4f7165505560cc815496bb012c5ae4b178c0e2c5a318c6070c6115a63048568860318341804235809608d211ec04b047908e60258238846f012c11b423b809608ea242c60b090904c602481308acf18242b3456f8c1215ba2b5c6090ad515b6304856c8917182c24544878c16121a241c60b09051226305848885ff183417f43038c1a0c0a17ec60d05f918ae303862a962318345884ae580962b925cbc4f1172b195c31f4b93857a2d320aac06901a205e40aa4b918aa200725c7c5470b4d0ece02683b28e2f112c202468d8e2e1a325c6c019073d2e2e00b81749713069c0554b8780360e7a5c2c12301cd2e0e0ea821a97030ebc25448e991d20cac4cc4b7f899a150a5bec41d01552dee21480aa96f311542a14b77818202aa33fc6fd0cfd2dd622a85ee96e702f40ca4b71899a14e25b7c0bd011d2db605e8088967f0a9459f4b6b855602aa5b4c2d501552d1601b808a8dbb012c15680aa861b00d40484003861a000a354c44d01551a9600f80748d1319a43544361882600fc1b04687856e0a0a33bc6690d8d015e01f805680a700fc029466d807e009402942278a4610ea001c03f0cda1b743528227000a000c5a2466d807e19b43448686812b001c04a86770cbd1b0635a86c0968f02545a3815496cf00e40ea821680e300fc056807096cb026416c407180e2014c5b1c6690ce52d8605d829b05b12d4e05d829b16a52d7e0ee82b305052d7615682348cc7198c369470d8e1e1c32366c71b0d992d6e05e85ee96b308ac18c4b4b81722d2a5abc40101192d3620f80aa8e0f02dc5a646a78e2e1a9a334c7070cd119c638c867096ab02f45a9c03501112d460fb8260969f00dc0464b4d805a022233cc67901290d861b083a28d0f0144000811a8cf719ec04a46858e0e1a1233dc67b0d0e046a5a5c18b16751a0638b86808ceb025433a86649693067408d46a38e2e1a8a347c7190d1d1afe38b86be968f1a3c33bc7190ced2d1608d805116871a0438b86648cfb1c6433e469d8d3a2d060e881f385ee00a40f9422185720c7210cc219001a088259fc1d3044d2cf606e81748ceb1c5c33a4b3b8066022259cc04b0572075411a470380960ae40ea82368cc319843814b37801e006c10b41e18c160e2c27a848283bf077c0f086048cc7198c3894b3582560c72599c1050c5f18343174b3188b202aa317c2e305fd130e30384c30c5d2cbe30a8b2e90270cbc4094b2f8c0e18ba596cb0d00392cae0e28107031d2ca6305845f097a13dc0838484964f182c172810d05fd2c9634a86cf8e1e1b3a308c6070c2218aa365c6cb0daf1c7436b4b2383ca0adc13f4b21856a09f258fc2b304fd2c762d684eb07b6101258dc70d0e1e1b8258cc6090ace18f42414b178ca618aa0ecc1d903ae0d0a58ac33f0686075c589c2b504fd12ae1b584aa8cb710841b583ea8c63196c31846878dfa1a1a588c2e505f92c3e051801c961b07640ed8604961717bc1588b09885602aa583c0db08e12c16278840a960717e42ff84a6960306ac28d4aff89e2103a57ec097013e0732316c6070c1e18b257dc2df15f302940e64537818a0b72299c0f903fa0072255c42107c5129625585fb094914be29b85330c7d14b6297852d0c7d2bde10a820100392bd62dd85f515e713e431f4af183ba09f2376c71b0dd92bbe278863e95db180c2fd822f06392bae30185fb035a06bc18d497d8886115c055496981ca05ba4aec95d12d212cc4be495d896a12dc4ae4ae988c6119400e4ae7858e1792572c1dd056608f2147c2c7051d) (q (ReplayFast.packedGroup 6 0x189a3a8c4db0c823134343472189d6103c1eb816b04e61d44139816b09d6103c1bb815307ae0e3c68f801d012e344439c872101de34340dd8ac70a3e2b123a8c38f0ea134360778d0c95372a546928a9a9a53194430b8ce29a4f00340058283014a05b2692c09b01320a0c00b816c9a4725d419388d49a43183c3284d1f81ae045a68ec8b71a370cac4244d1990960cac45c4a9b87aa13ac54d4d0d88fa1b5434b8c438376060254dca2f086d2a562758339086d285e52a8a9b0a462a4a1fec4eb07aa0f5c1fe808500fe285c3af892f145309bc0b480aa942f285c514891a94a72a5428f852514a528be15a8c43035e00440554a2982d609cc3a8c7510039285e6868a2902d6035c0b381cd142d28a608b8d1902da069450bc79501de28bc5148523142d346613781690156073439080ef1a2f06ec50b4d0d89b6343400b816b0d0d345625b84b11121344e39e832b0e612a565288523152934460d281cc9a1b310c68684369a1f0ccc3e04d0d8c82313439c801c886f18fc2f88650854f02cc21b419f833e0a9a06fc0d501bd33460598cd0993b18e464e4d0b88ce2faa684c02100a102562d7809498f713ac63d4c818c163202201c0bd08052b761578adc98b3195c62c4b758cba2dd237ec5b30df901ce057807280e302d40384067803e019a263c4ef098d340e2768d0299ef13a467b4cbf836232fa659c4f9196512e630c84b89a0f161c2ae4b9d83562e721d1c0ad07452c8e172833c89af06c426b45a18b422c8a578c2b315e1341601a821e97cb1094140c3e707ca006c1b88be50501340e0b184e09a0318f467fc16319fb137c301834299f710941f24cf98bfa0cf267bc163199933d617583188c5b13443164cf3898a1292678c2ad047533be00b800b043908e60ea823899db187c18e86010b0933ae2a385ab0ad133a6301831c99cf0b9419f4ce5862a0542671c425056e168c2ed4ce18c32119c28884a2984714446114cdf8cae194266ec039022d1b2e66d84b30d9524d62c9858d1269269e2c9858d134d336e259849699b313bc2424cd78192031429d4cd581760a6c16e47dd86661f72669c97306f62552668c52508752eee05b8bba999f075c10d4ccd88c2137a665c60506d233262a7801c998f12dc62a4b1f83ba2c7a662c0b100a1330e0ea823c812b09dc14e406980d2034c0ce809499831b3436f852a997f13640b74cbd88e2181208ec1a30922047265dc4eb081532e6026800900262efc5314cb78c420c8265ac04d009618742c24c9782c6325a653c61b194d2b3e2a28568955f17fc2fc84a8855306ec39140038552000a555caab159e05f45574aab82fe05e45554cb38b76021c2074cb187da0e7a657c5b10acd32b62dc863e995718546514ca989da058c0c74ca7809601241a582eb064132963078b169947012c02482e306393286026804b193f15142c24c9d977e0a8264dc5ff0c06079a64cc283192f0bac19f453389da065221bc4370a661b1a64ac00f002a006c574848699270ffc648c36507c5323e0ef8234991b11a4645c3730c09322604b836500760072643cbd50c0930fe25f8539187e25f25eac4250b3e0dcc1f244b98a12195c25c853908be2f542514c85809202aa641cc130e15320622f8c7f8c421812387c3cd0e1e0f4263ec1a9187931ee1ed840c98f315142b34c778c42128a63ac2e902020c02639c5bb010e0a7a638c383072a00725c6c00b171931be01b80908e031af43804c6d80ca09a2635c6d308ed31a62d8863e98cf01940a64c6589f2102a631c4cb09093186032814e8d5f1b2435746cb8d9611e262fc6b30da9317600f805098b71b242ad4c598a1214f262bc01f00a62d8c1d146638cc611e262ac6270e16314e376855c98a30acc0ee8236989f0ab40ea8257046d313631981e383c607943024c4b81921172624c1090605311e24f836d0765311605d82950119310e0d7833902d92b760628aa1835202aa54fc0c504a306ac055424583ae09f2121c2431542091456e424384a6090c1288a9e98830e9c00e4c3f809201342524c3d856a02aa201c403011a16d422e4c3b807a007261cc54d186f187c3024c3580fe0a7a619c1ad01ba04c2618c1af06720ad41aa4c2f86722c82170c0bb01190b6e170809b05b530b627c8087032918c63188c2d0f8a16544564c2d8b32164c3de463191721f0c2cb88aa899f133c3184c2b896211e2614c6b50dd5309e08282fe984b185432c862a9847119c26f4c2181ae05b260fc5470722159a60ec4610905306e2d4863e9833196431f4c178b6217ba60ac4e908c21212609c6ed0ab530463668476981f11842444c0d85ca0c02605c2e505fd3026275808702c6064a603c2e317f13016310831a9807031429c81ab16152de632e8b78980301940a84bff88be12125fec2e30601131e263848297f70e5c2b64bf98c4204ac18d4bf784222c425fac27706852fce27583db09b92fc62768be497df01941e84bed87ae13725f5c62102562fa626284a697cf188409584bd094d2f960b184de97c7152c2a4801c97c312dc23c847701d20ddc0ca840f037210b42954bdf88c213725eec5fb09b92da61668b6897b7173c05541c9839207040554bd982260c025ebc2bd0bb52f561da848297a709dc19e4bd1856e2f3e0eb827e979b044c1814bcb8c9a0cfa5e4c45b0155) (ReplayFast.packedGroup 6 0x31ca514c32d0ff118b603283ce88f70ccc3dc43f99a8210941f54281850218d431c863d0b660fe46b8862d1a4621fa1fcc2810b6616c42da863d0c7218d41e985c71ae218b454a83f914520cbc4ab89ad08f620d21fcc3f90f092a5631e8be51a0118b63078d210b9a0f945ea837109be0cdc302447d88aa1502227c47d0de50ff60b4834f09be17ec3284281850213ac64383fd089e18b240ac32f0f1d18b614083fd102a19546b88a950caa18b240ac6551ae2171c1ea8739109235a4690834d069e02ac2298225915e212440a88a90bde0b5c10c87c119e207b42c5822515a535a619588b69acf12dc44f4d1d856217ba227c4eb071a113c2b3856f02c6180458a4bb38c3e0c72227c38d0896103c2b387070c02113c0268bb29a1b1c1c1e844db89b618125d9c609071a103c2b3856f0bfe17e401a8bb299ff0b5c0554cfb82c63432645c4671863188409584a6963f0adc19e481b85ae0b3c055478b875e128a361cb1f19e90a0632a8cfb050235c46188cfb10fe0a061fe82810caa35c4361881b06461e2a40dc785050313b467f85cd05011b0e32a8d7107fa1b0c0778d1d1ace0c8c645881a9acf0c8c4644d1d864623da23dc37b00de11ea361c5c707a60fe64378815115222bc1bd806f07f21b0c35e86cf0ab6162445b86e7095e11da67dcd4119f533fe2768cfe991707c41bd86b105f131361b88c8a88f703bc1fc86c30d9e11ea5adc4b3096e25ea32cc32b102118a621280aa89ab187c67a44d3806a022a1fec3fd1ad2134c6c08c4d0cb218a426a83430c020bc468e85cd07ca00545b480ab16b60a7a68ec099014e0f94007836501160a7c15082d30ace087241ec83d1ace220a41ec32f10791abe35782f8989b134c32a8cf91ae2313468e4d83864623ca6b2c5890c4d343e687832f1ac9360604d80a9059a0f9414f800f011535866b087869aff0b4c103829c9afb0d1c15f835a88fb1b4c23e4d7b8caa35c46bcc32f1a3535de19188ca97772eec1514d75865a1f826b9c3330f6534ae6388566990f11bc0b584de89a70ff432a8d7109a62a5468e46b19a561ac2269c6550c0e183c6908629066a134c6434d718696186c3284d6f86f611da6b6c36b08420f926b5c603067d35a6276816309be33f4237837104e60f9458780810206064a6b3c32311b1359619687fe9ac70c8c4754b938f8a0ca4426475f82ba0ff40518b930c6e33e41a785cd0ebd33e667c8650972730640ae8d63068617dc5c94d6387fa05bc00c85cd07d535861968776986b0cf40d7816e8ebf0af461a43fd89d618a41ea815d18320ff41a6875f186b2da461a80aa964b2c946154d5f8c321812626c32f189935761f58419081d356e07d8b849ab314a458dcb1b0c4d355e3298d208ebf1d7c39c4d55899607826a9c32d101d354619987b49a9f003c10e4d4d865623da6a5c32b1205028e00a80a29a9311a400e4cf3825633ca6a3c0e9185920f6195883c9a7b0cac4204c3d837e02aa051c0a307d52f8627c870b0e261b343728be082bb057461e8d3c9a8b11ec6a1c6d30de534f621282b71a7935061b98d3f86ca159a69ec28300360faa69dc58d0c4d34e62ff85f9094534de1c68c789a6b081c2b44d33863634c60d680dd02dd34be191890690870cac4214c4d869628ba61ecc3d02ba313444c4d2d8376060a695c6d308f534a6103856e987b057461e4d2581920b7a68fc349063530f63038653084a30f268bc01d05e6344e23586049a1f1eec19988a4989b0cbc4cb4af595ea313261ec3eb06e20dcc3078605066a1942618c32311a930661a783fc945328a43d24c098646239257ac32d065e2032497c3330f7918a63038c18886f197429f43fd8caa10da0aec3fd010e2bd46928c3107ae0f54275808715ea30240ae84db0c5224ba618c3d707aa13ac0438af5186230260c9819109be11bc60482a303ae00e468b4c09981203140df8b6a9863347c57a8c09010e0f5426d815d1a260ad46188c3d0506186c0eb81e30546181c1688c4d9a1e22da314c6070c7e30241558b6b050603140608c4d0c5218543098d2799ca053a689c0871a52344c692c2a303ae1a1a689c653116e30245b582d11a1d302600980a105052bd604384eb07aa0f5c0b182731812064426f80db026617ec3018af5067e3494025831d0ca6344c19783230e91349600e8add00720a8a68fc3d507ae349c68f808709d6064c0c884df01b6040c68b81bf1a49349e1eb83d51a3e021c0b0815d1a4a0a0c68b82ab054600f42258cb29a4b004c0eb8b690545347e275816309be195457a4d0d89be19162fa863e87fb0ff432284eb1a1a137a660c4b101de06ec6608c2a9a2f0a0c050801c9a1b21742fd8d0d0ca624ba686c32f0c56250a322c4eb09be180c2fa8645067d2b1e1978a9b864623ea54ac32f145f0c8c4824a2986561e2a1cdc39b042615b2227c44b071a0f2a1fec44f07f924be19789428ecf0cbc4d7475f865e1d9a227c65707aa2a546928a2f089d1d4619987c2889f13ac1ea8d29056e113c141853f00261c860d280aa87fb1c84497872107aa0ff43af875087fb09cc0b5872107fa13ac1eb840f0ebe0e3c00e472187fa2a6c3908d271a3e246c692885d0f2a03bc3ca8d111a2d1c860b4872107aa113451480091a3e012402381cd028d1d462268a288e431c843a84ac58e16))) (q (ReplayFast.packedGroup 6 0x337c2878130920704c417482fe91cf1d1c32b84cd1cae150a470c0c716991d1e6c288e111ce337c0d48657057a0d5472b8747039602ac20f85390282302c70348e78a0a239a228c2b708a20d04071816e91c31d1c47089030386072c5ed48fd89923362470c5fb0c32183c482861711fa1634470870b0dda17f4199832f0fa2212417e81e90416341c47b48e18c4e12bc470832f19b204344244e59858e0d6a5edc5cd17b5395e27388e69cab080c5884e5385622a7a728c5050a7d393e0dd852891c3235425988e09b2b019409584c50299328617782ed0c3e32842a28df718e2365471141c18cba14e42a181c11615393630f822f025e0c72689ce231a25392e091831c9c9304ac61886031809363605b808c871315241c48566851702640e2828a908736344214e47862e095c2b48e458c0217e418d4e438452079a347c68f0ccd39060a182669c7f187c2c240ff9b3a03fa71ec129029d03fe27b8ae901fe007271dc5bf0b960a0a6e3c54b156535d600e815f1b4530e63108dc697170a8415182cd05052b866ba887295af28a444d4ad5842e2ade0ea8df4956b0b8c61c4ab38b6215a2146cb8b04f90a2e0ba8190851306dc19f4287850e2b8455b828b15ad0a1e1448287051a2ad2144cab305122b5269fc1611a7d31fe2338c7e96cb02945b242d9855e0b6271cc36500390dc61b883e29c6f01240d980e11a9204c2718c60305fd11a63048e310c12344c2344e35825637d46028e33857208da718c2e318fd03fe70d80ff02be039c09d818e9c5f0cb43fa4d51865e3542716c31d1c5703843024d138c42344a3d4c32f0f5138a62b4860105f903f607e801c9c4f0b9c174801c9c470bb471146f7806e1bda712c1b5029d388e177801c9c430aec11b4e1f865e34823d8c32f06661ec263acc7506020b9c00e415982b203dc0df818c9c3b188423582ef0c09386e27b8ae9003a03fc2424e19832a064c0df81749c2f021c6324d9782560c5a54ec1050605094e3018318848f1fb419688828487090c12a8253048e2a726c4c0d901b6181261ec1c518792ed627c8bb49a7f11bc26f4cfd8f5e2e4a2f3c2770bce058c2768cfd0c9e0d022f3c5470b5e09dc2d384250bce34fc1f14b939b2e2e4a2f3c5470b5e09dc2d3808709f236241cd8c7307b20a8415885e7040e07fc16f8097018a00740af81908f5f0cbc3d74e1580120054023804d073e0f32709c3a7079d38462c485931161383e0b184e29c1b20cc0f888b29c1707c40f787ac9c13071c2a141c98a72150c28681c89793111c5e44e07865e2122702cdf905f9380e2668b7898b313cc26081c718b1379641b81f111712dfe032862b899a0f42148cde50521185630a862a963f11245bf462b8cae18aa228c34d163d10fe228843f0155380625a895a98c7041c6314cc98a9a332238bc5b307161c5a6ffcd23003937f60b1833e97ff08a45ff4dfb965221fa5ffc06504c912ee25d8bfe9bf307e4104801c9bef187c117854d075216123e4c32b0f9137d63108b349be70cbc44e484586560cbc4224df1865e21ea6f7cd831149196619786589a7b0cbc69e4ded80ca0f32697cd2f117135de6bb88729ac7358c44d4deb8696361a6f3c6551bcd1ff62c485970ff937a62e6851a9bcf16cc57947ab83de1eaa58bc615162d3746163835b1ba2377c1474de58d5a1bd26f1c38b1b1d378628b83ab09491aa621e86a896f701345bd4471803611c26efc1e9162137765a383b29bb70ddc6574c8f8576323a6ecc32b0e8521066e688409baf312c06480a905b911a62348af69bab075c5884dd384162c426e8c34704d62c8a6e7c4691abd37361728c269b97108c1f34dc9841615aa6e3c4690c09370e3678dc308f1371658a8b109b8703a417f4841994a21026e0cdb11b7f00dc0c94613858e178a261c613098536f62db8704945f0e342024841945e22dc4208163145e360468d4a2f9082058c1978d81145d36ee21183e49b6f03a46d848419b6e226c19586c3108136e621684fd0a4d36de19786c31ac536d62a2856a9b6716c456746c58d8a1b426d8c18f032602e40464cb7825632da61bc6090a8a30da6d7c20d0add36b61c3856c8f5f0cac19987ae9b5710741eac3d5080936a66ce833c9b4f0124023814c965713dc0838b2b169e064a6d2c5990b2222c26d1cd9d067d368622f8d5e9b3f0e446c74d9d85e20bcc00e4d9b838a065405b81488d870bac1a5861b0d8536662db85669b2f0c8c19687d29abb35742064d95841a15aa2d0c33d0b4218126c9c6030bf60d2c18d4d9186ca0f926c7c4f7020e132c2454d8d865e360a6c5c2bb0b0934de2db8d369b1318242db8af29b0f0bac3614d85994a24126c0c2eb06960cfa6bdc2eb06960cf26b4c40f0e0e0f2a6aac18502dd35062d8856e8d871b0c19e4d238c3e153c3024d2186661eda589c34316260cfa3d5c1f10f553406300833c99e3152c0fd8568999711846aa4c6b8a9607fc2b44c19864620721fcc61f19950a062748461007a00e4244422583e220a20aec2eb0689028e14083f90caa35c42e382810146306469085cd069a0d3c1f380ab0b66057422982250646239a60cc2811af6265a3afcc6b0de50fe62d883f882bb16cc14080a30ebe057460c8be58b9a2da2569c32f11511d7e27c875e952b0dec60944d5845e13520aec75f02ba) (q (ReplayFast.packedGroup 6 0xc96394858b0b2e165407485f10c66181c31c860d0bea0c943b48d1d0bde1fa4459876501de1e8c2858b73075610ac2514b738c7630f405580bb03291fa62f98cb519ca172403087e88ed318242f985f10c0e17d43b4858f075e339425484a30b0a0184094842b057602aa192c7290b16165c2ca80e90c7618242f985f10c0e18342fa83250ed2163c31883af01de12a425185850f4e04a420e82bb187a2dcc055432581d21824303860b0c1a111422c844b1c2a1fa445980ef0f460c94285c5f10bea04a40df84a70a1612a2192c6070c1a22cc2fb80ab05760af465b832512011fa62f885f5075e12a409485cb0155108621087e892df10ac15d8c85016e30f40ca40b7817a02dc1e747e98c0e1824306874f865a22b2285c63b1b3618cc31c814915520eec0d88b0a884312bc39484b70b2216643a787e9009a12bc2c886090c66181c3058639075e10842c7896f1d12142c58547e9895e18ec30486330c0e182c1d7842112de14e23a7c5f50be212bc25184a9036a18242f9874f0fd210746428d8b12df1824303860b084211542c747e988b2115c4ce474f836a012431d86090c6618e41e781390a8626740308b0a8e5318242f886330c0e182c31c85f50e521fa44b8874f0b2216644b68e8b1d1e25ba3f4c5f10c66181c30586390bea162c2cb859512e61d4c74889768e5318242f886330c0e182c31c85f50e521f9c3f685930b121fac3f48e91875e3a3e25484a3036a10ac2e580ab1d1b11642f780c1079d3a2e304860b075e25b24adc6090c16256c2cb87e29d1318ec31984570b43072c2a143218c3e0c8226bc27704f6086a19dc33b09ae1682743c07b05453a162168ae689ab0d2c26a4e8398262b12740c5b904222b3a73fc2070b7215a21cbc4f5072e120a689cd130039394e2158e529a070f6c6814e7d8c321464328428983620a221fcce2307f1356e23082eb02d6356a73dc45f1cf3188409584a89b1b139c279816e97cf18f414f402d805a3632561c45f17cd136e26d8342958316dc2b74abf89ee1222554c63b031d05e60bf817915512af61eb837484a717ec1294aa7815a0142552c22f04c126d627a848a935714e4063853c935326a451d817f13ed26a60be817913f105ee0bd8aa690032004552417b958605ec55f4801957a05ec560458f9002163c402880f0b0e2022400c9a91356200c2c68800935716242c98806935316442cb85991351163e4da89af0b1e26aa4dac58b0b2a26d273bc02300a5323e64785849ceb078c13e4e73835e0ce40724e7181c204c26c8c4191b2139be0d8816c9cdb158c72d42178062087410b85b90acd2d5e05a8b569cd72d4c14a81e68567077415982348843266c4b684b713550dae210836b076539a61ed8bc29ccf139c28284de9ccb0aec11d483b86560cbc41d4e638256053a730c03d170e087a72fc4130871397625184a9036a02ac22c8063079d396e01e821e9caf389c00e80f905fd39460328ce4876315341d88584956f0b8c55b8e349bb3164c62a462b88aa18aa6b2c10d0996121a69ac1130c5d0dce2ff84df09c60dcc6dd4ab58c1a2ad2676c4f5081d33361058ba899570f8426e46c5807a38e21fbc4b107ee1b1423b4ca78092368c06e801c9947240419188b288372f0420d84a298c709e41378840983f06940b64bf184b2075411a4b7d804203440bc80b10d1f055c34780528187030c02381b716f92f2e2d785471a6928d62d58c1e8ec313a46664733994a1ccc19783230e92329c3a547338e661cc41958ca50e791cce65387328ebb03a4654475b8bfa17ec0b18bcb17e11d5627b8c628e9b132c60a4743872232ba2bcc619009a0124233874c891f123c3aa85790e8618846518e5c8e9b144425647358b822102247c74d0e6a123c3ae85791ca11d36247875d009a012c676874d0e85123e3ad8a350e8632ac396804b008e123c132475b994a1d84655872d0096011c2c4875b1aca1cd410582649acb28d43a18ced994a0c9c3b04a35994a1d84655872d0142025c025804704ce099451a82dd0406395a51ac04b19561cb4023826504ce002400982d3146a1b2c10f4a35994a32ac396820b1cb51b2e025804905c6186c18e4579994a0cac3b0448f83d21b2c652876119561cb418583270e6a082c3ad855d0dd61b2435a87110af2123c6b2474d809233b2365cca50ec2395c72f8ca50ec21b2c0a08e611bb11b2e3658e5f095e28d4652876119561cb40258049008e051c074810d0e9a11e4369871304ca0cac31382fb0e8615cc18e861f0eb91b2e6528761065632943b087430d96395c730c049008e051c5998afc8d9732943b080e9065e1cd408686cb0e99397e0248047029e053472e810515f939766528e5b8ec2395e1978734946b012c0248a348cc7198c3134e518e86187c6514cab86660cb419487610e6a32ac3a14e0f8b063882703c62f04392ed60438bb49a7f13b4707471789ea1c5a1cdc5bb073534a62dc8d2897f716dc5fd4c7b8b5a31ea635c4ed1a7d30762dc8c6a8cf713a460e44b989de12e2204c0410cf5101e204863d080d361608f8b4396860152672c3af098a0f3a66cc65709ce39425a6c20305f9239e2b38cf118e11d1e2678905065e0ccc42487d1099a239c20f874708aa01945a6814f0c2e186467280a50bb52d360328457029e054407980f91746) (ReplayFast.packedGroup 6 0x262c44889850fe20c8c4728769023e261a3b4c58713991cf631980510c7217bc20e807701d2181c306873d0ed213145478a7b029a177c0958d2e8ed301dc3b484c5151d172e2e588828ed310740288077098a019453d85df0ed11cf603b84c5152d1076197805101d218cc31c860d06660cac20e85ef08eb223c3e18d9510951076197805100ee09542628a8f14f6177c54b42558c12183470f888900ca09a40e0c1e91bb105261118576823f08bc18e813904cd03c6304860d1112164c447407d8c6618e42f7405180ee014407884c505ee29a40a48a8f152e03143048607083a01f409c825d0e7a163a03ec14908ea2a5c06289e900fa095456e86dd150229c4183847513d201f40598d0916d619945d88a7481e3014406280770382047c0788a970292394420e87b38c1218343c5ce11114e1634455473d8be617c42fa8cb5075e394c256411f80ee0144303860d023e22e426286070c121834456873d0be217d454b85871166394c3c5411f80a203140788149083903c6262805081db0dec3d940518c0e183407688911a4208fc303860d01da224406280f1027605143fe8a93147227bc06780210166014433286810656047a3fec60d0c0e224430488890b26162444785c7111503c6306860711221824444807701d218cc31c8a970b261624447888b1a3a172403285ed029903b603b86070c160bdc3f8832f12be03b4078832311ca272411f85f10bee04ec0a2831d04ae28cc6c289da8fe3181c3b7c32f1c5d172e1bd88728383031407484c5017f17c4303860d0bee33f459a804b17f2172c0e081490c0e183467e81cd025602fc0a641c18be217dc303860d0bea071467e812b17f22cd461884a90572109c0e047658c1a1d943b78d0f096e38ba3b7c6070c1618343b788748f3725c40f787ec8ee7181c3068cfc8edf345444347658c0e182c30687e312be0cc443a45258a4a343a3abc52514cd1cb6304860b0c1a259c3f281ef10f11cae16986fc816f18ec31980b7015514862578a53149a14842928a9087ff0ffc1cf440188022d1203bc07713991ca631d86330c0e18e44918cfb12f11656303860d0b29172e2e585f10bee17d423a8c31166a141c15c80aa8b9718ec31981c3036e14f22cac8910c0e182c4af850b81de1e6a20ec6330c72347423a85f10bea2c2c0558429094508b605386330c72107458541c1987a02ac0d88aa8829317c42fa81ab034e129a05bc507187d01de28581c10be617c403b80b7075e08b42c240b781d207042858d950c0e183405b8625194502de07481c10a16365403b86070c4a02dc2c38149120e17144824149838201dc074850b1b2a02dc2c386070c1a0c8c45c85c5116d02de30386090c1a2a6c4564077895e142c0e0806500fa189403b407d8be217d41d584a3083a0f3a03bc1c100ca12bc285847501d218ec30486070c16183405b8971115a03bc3d08c3d032a0524094859501560e9c05e807d00ee0e7c1e840b7895e142c23a81c10b9602da23ac5f10bea012402684a8816f12bc2f886330c7217d405b8429074e1cac253812908ea1ca45988cff0bdd11d62f884af0bea129c09480e90c76181c23a858701561cb406380bd08b206543d3472d80ca0f4431986070c7202ac3968757187a03142f787a68eaf18ec303819501960b5c3d3472d8c1218cc303860b0c7200dc05d839f0bde01f43d344758be212bc2fa84a7025203a431d86090c66181c30589730f4611d40558c3f187a065403b807d1342294c05e839f150d1cae05b806501d212840a647298c0e182c30687290b0e25dc07788b88e53181c305860d12e603bc45940b780ca03a42f885f50952128c1e78125025210742ca88e10bea17c425186070156397405b851102de26a43d185870f4d165661e85948b97142c25785f50be20ebc25481290382019467285f3196a03a447081508b2b18ec0ca80b70155142e0e084af01d21824303860b0c1a1894448895f130a1d64077879b00ca05440df850b1316161c4c38595187a0eb447083ce8b2b181c30688910be217dc11682bd06323022285c60700ca05443ac84210b9e30f2210c44508520f3a1ddc2cf0456099a192c63b0c6618e428541c1895e181c30581c108ea1ca41dd41c1895e18ec30486070c72183419284210b2a1cac3db87f50fe203bc25b85930ede1fbc0e087f28b2b182430385cb130a162c2ca89870b8e262a0e0ce8908aa07022e5c4af0c7618243198639096e16642cb897b13061d5c285c45516ea300c5bc44218c0e182c1ddc95b12bd0c962578729064a142c25b83bb0e521824303860d084203bc31887bd0b9616243df44218c121dc42c985890eea172c3b943bb8c7618cc1dd8e090c121cb43fd84210ff90eee07485f10bea0eec25480490c12181c210858f08aa1ff43fd43bb8c7618243198765038e14f425083bb02911d963fd83af0ff9142e19284af0e5203a430486330c0e18e430687c50e5e03bc3bb87650b1e142c6c58cb71a3a2e4c1da89c6972717c4303860d0bea12a40958b929b1717c431986390bea02741d584451616128a65bc6330c722dcc4b7c0ab0fd311642f747658c0e12bc394860d0f8a03bc3bb872f084303a431d85f30be217d41d784a909461614094896e864b12bc19284208b9717c41d785f5094610ac25481b50c6618e42e58e8d1909)))) (q (q (ReplayFast.packedGroup 6 0x193c53540458826199433786bf0d3e334421c8a6907da0edc0498a6306c229b42b88573046e2962012c5e905a60b3414285dd06ee009408e80cd0536299c02986690cde1b1c02281ef14c90116169829b00a619943468a67000e182c30682cd0bba1b0434f807114d6108c06980451966021408b8cbf1432055451e4045808a29b2069c4d901a628f2022c3e309560f9c00d835d14c616fc11b8415008a15cc52c40d38332182c306805316fa19943358a190d1a1a6c019811702ee2d5c0ab8a6901a604dc51940cd850a0b3416985e9023a00941bb80070c76182c30685b50bba103c0668a0b13fa0a4c4e380530cde1a7c0388a0f085607bc50483e309b227dc0c8819916fa33744f941ef87de397a066c007050a00940f780cd14cd07be012860b0c1a014c033866702ee05fc3388cdd004e289a08ec025148a29345b089f9019b009c51c8672815f0cbc3df40938c12182c0068b86800f0b3400b82d30be217dc00380d50c1a181c67e831d0b8e08da003c007009e17dc2fa80930242039c0d28146812718341698607015e0b4c066860d0c1233bc00381ef00222da4222809308220064005860b0bba10d45338a1914660084214805314c6199433786810d3e047421c8a6b07da108c1cf8a6507de298221ac2d3019a18343048cef000e07bc0088b69088a024c21a80070046104402780190016182430585dd0852014c337869f08720fb439e4435800e0b4c066860d0c1233bc0f7801116d2111404982d50b6a28dc21a86650d0210a4545811d14f62a4221ace77000d024e303860d050a024c05980b1015a289c5268a0b02760a5451b8a7319fa0c1408d868114ce092c34e41ef800e013c16981ee83eb02cc21d867700a507be3068607015e05320d1c6070c1618340d181ef096212d444141ef8346181c3068a830e59068e304860703461cb4259899f03de1ffa0d1c6090c0e182c25884b50f3506762f885f70c0e18344d4400785a60b54003860d0022181c16685e9033a1724055812103ea068c67e41f58242172400880170be217dc5ae81f5064a0c6c00886070c1a2c2456e835f8482148468742418c0e18345478a531a1d07d609085f10bee17d40a1831b035e039a0d1c5f10bee0c720cec2d3059a005c11b87730be217dc18e86070c1a02be0918cfc800f001c2f489e680572b7418d40078c1618240038b8d07da067416a82d30ee6048c4e98305019a00442ee8e5313da105c0d1811b0d161a7c21c8435015e147c4e789e9010e05045384007833a0b4c3b9812313a60104182860d0c1233bc4ed80cd0022005c14289e3005627bc2ac8e5313da068c08d86830ce2197c01389cf052a277c03581d1000e07d41af824113ca383c4ee419d93b202d41698773060a0b5406682cd0bba14fc06a80d701ee274c4eb819d02361a2c34f8a8113da03dc54d80d5016a00442f885f70c0e183421c8411015606dc554c31b19f92a6e00c800b0c12182c1f6839f0116278c1fa89ce8a7f10b416982d50b6a29ec4ec842d0c7618cc29f89ed0a462a5e303860d1a1d2a0e25988a49503105c00c800b0c12182c038843907da022c1cf89f907ea292253dc0110bee18cc2fa8b0b036a29de0d880e694e300442fb85f5139a069c0d280e6947319a402949cd839a133419249c998a2313c15049c78036003c64e49c3860a33f24d4c31d19f9260e0b48ce692ff0d0c0d7833c92f7070c29d495f838614f2071c0e302d90ed61da856692b70e34560488f886214aa445c4b308f1212e2798b948ffb16ec57947f1845e099a3dbcc2b0f031b3436f8e4e8ed305f4556417b955605ea39ec39f07951ca623384e48c73080c54e45f381f6049425e814c8b2b00642368bc31cde13721d1c3a304e636a21d1c01d02d6368a157c01904ee0bcc5c78343084a05ac1f1425b84ee025412bc2a10176022a12ac203053903c65888c0b0072135a03ec4b500ed0146078832f01e20bdc03b8607065a09545348051098a1fd2028c05101d203c419683a300fa0abc077825704aa0bdc522835714be299c03b8a690c76065405d860704b61d64266897f08eb148c5848a6a84ab01f402880e901e20cb41d18255055f181c305860d12be096c123425581d218ec077825704aa065212bc0e90c0e165412d877684ab18242f885f70c1a2d4c14d80bb0432341420e806504ae004c0a38319024e0abc66a8b73045a1ca203ec05100ee03a430385f304aa1314266859512fe01f44c58431129630b441582c713850e8e078832300a203a4303860d11ca107467e40f180a2181c30680f10746224212dc5f10bee2cd4095825b028d095653d835914a103c603b80e90c1a03c431c8333065601f412a84748c7301441d1c0e90c0e183420e83a28be729341ac8a76883b131460040f180a203a431c8151098a01440748639028e0124199832b083a18242f985f10bee1834444883f024e1cf418c82af0ed203c42c482d7111602ac21485848ed30cac306883f0be217dc0288333083a03a431c81470e7a0c641578151099a221c09386091112012403b826514aa07a40dd8dd90f02223c2e68b728e7b0cac306883f0c12222411783131116162452a8357150518e61998065083b03a4303860d0f6e0e8e67e812b098a052a08fcb630745014620e80510c1217c42fb86330c0e18e430685ef0e7a) (q (ReplayFast.packedGroup 6 0xb543b98241024e08b45b4403f800617c42fb86070c1a0b4c16a8aa9037200fa029c6070c1a343c01287568087012c58483c71862009a01fc6330c76150c02586070c1a2c241af40238372008c0a740278852009a014c6090c1a075410e40279c1e160c00d83b280430084687402380920b4c0008773024e2da40dc86070c1a27a400284450a4a279a001c00305a60124303860d19fa049c5f240218c0e182c306807700fa12c41234005809218ec31985430a7a111c0da8b6880070b4c0ce40018c1a182c0038003000a004c14a80010c0e0b4c16a82cd050a33f41258021027617b40d3812b004605dc0c381c7004a29d45158a4303a207cc5d3867f0d41008e208824b004618ec31981cd0a3a111c29c8427004e2d141f68055054e199c32f803e804f013c1e440218c1a181c67e85f10bee0c6c18e81a90b9a1b72009c18b02390016002863b1c05001600182950002008c02780070c0e182c30682d305aa0a142ee8cfd0496343c002811d0042051c024812716d2104422280550cce19bc33e865f0d3e00fc059843907da2d140dd8a1500262922002c2d30c1a181c67e83050002092c00182950046013c1428177004e00140a38189005228ec5188b43169100a61258023137633143328681169226f2002c24b004604dc02a86650cce1a8c33e865f008628740f980050051010e182824b03a2010c0f98a1b142a0c4c1ab8a20807f29cc5a08a26804f0b4c30686071a1e000467e804f029e0124093812b16d2009401385e9151d009e2158a52804b181c0d187648043181c306876b065e1dda001c0031371004e304860d03e60bdc00287bd01da03d2001c0030166000401180530cce19c42da81e90542181c30682d3050a315c033802707da0fc40bb824b0042004c17b87c50f8209dc3d840218c1a16d40f482a1000e18ec30585f5022e003c01d80251509004e142806702ee000c0598c5707e20fb4000802300a6199c33880270b6a07a415080070c76182c30685f5144628941b28024800716d400081e90542001c305860d05a60a140018013022e003c01d8021015a315c1f6863b0c1618342fa85e900e200962d1803e80431824303860d140e28441278559100a007e19787bc802705dc033806a8007000c2f48a26800716d400081e905420b4c16a82850006013c2f885f70c0e183467e82f7049611143928b6b024e00ac0a340038c0e182c3068a0b00ce05dc0bf817d149a290468882f700a2092c3e287b5099a12cc5474001803e02cc1698021004a0a4c4e38001059a177402b80b10006281c336866f0d3e10e42088417082a283c65c8a9e8007015c01080250c121834169803d043a07544ff85b5003e10b431d860b0526271c1cf840b002602cc00082d5059a109450885ed16d22b7412489f5032e000c50240b18c12182c1f680b1007a0e7a058c3ed085a013c50383ef141210941e583d107ca13142df83b280af007c1698021004a0a4c4e3860d0002013c003860b05aa0a1402b80b107ea019c0bb8cdd144605f451f862b1a2102c60598c5680af02cc304860b007a015a00fc2d30042009414989c70c12182c142801f007a0e7c1f6844b1416028e0568c5680e32a1c1f98a8c803f00840358285015a315c010801f00d717a4505401f87da0b4c01080250526271c0038285003e01ac03883f30bd22a1a038c5e9151901ae31d860b0c1a17d401f817700cd007e00f8293050a16fc62785e914de2a4c53981d3054a09241368689154d00fe1f28dbb07d2029c051816d09bd0096012802113fa007c05680530cde1a7c142806702ee315c1f680010c12182c16a85dd07e20fd45328a6106ca00fc1cf8a630076105450c843b02fa14746888a3c807f013401089fd003e00042ee83b714d2394c53584170a3e07d2010c0d300e20a6c00082cd007e05dc0c3818b147a286401080d1009a10a40298bc50cca065c3468156807f034c02680b100e20a6c14a8a5b00d6000401f80070c16183416982cd023a286401080cd001a10a47298e0f178a29ac52c8053032e105c1528674819b0b5404580d3009a02c4038829b0002001c2ee80cd082e394c53540d3816210b4038829b0002013c00382d50bba298c06983ca823b00cc08b40d3882a0a6c304860b006e03341cf8b45002a05dc0c3818b1ca628f450c8a6b01a200840d0868e819b182c30683ed010e10e408b86c7143219a4010805281630a6c0124071853602cc012c5e914cd000616982cd000202c40568a4516c227e2000c0250bd2182430582d3059a0a140008a67150e2d84149803d1416271c02bccb118ad000601280070c1618341428001019a015c5248a0700ce05dc0bf8cdd1445015e1698293138e18243058285007a0e7c1f6805718ae27e202bc6090c1a0b4c01e821d03aa073c009860b0526271c1cf83ed000e0a1402b8cdd18ae28044ff89f3054a008402986650d4e09b202bc6090c160b4c4e3839f07da18ec14281770322019c4ff80710d8e19a402b40718bba01c421c8a0f082206c45b440cd8c1618345228a6113fa019c0bb817f1432011601d811680030094304860b0536298401b800106ca0ffa000c0250536298401b829514b60b4c522803f000e182c30682cd0bba2994209804500a600040108a19022e06240bb8a3d033e066452f80cd0d22055a066c69f00e2) (ReplayFast.packedGroup 6 0xf422e2c4d107a1170e26283af0791034643f888d0872228425b86230e722bd4195884901a214a436f86e10d9a1c3436d888b08ee189c24a849301d20ddc08c83a100ca051c1e580c70b860eec225844510de02ac0aa81a91152391465745c3916a06242c9861f045e327c45440d18872228443f81b903761e142e2862901a2170a314c4b70cc622643ae885c8b8b10e445081bb0f0a18a42e685c48c530cac424861b03ea21722e2c5c50b851726030807b0195171639c8b690b6a19543118af50656212403283bb12dd170e420885c8b4711642acc3d10e3a0f3a248c491116914fe69d8627092222ba292c4610ea9148e0858393090d148611981e68a3f39c418a84848a3b0e0424144d9820e054221cc4390a0a2262255c61b1b020bac1a58d3289330d341a040d1916a16643e088b50312164c06844398cae10e2248c5931a6e22a221dc609195910e6266843b087214e429e89ab0e7211d620f80cc8877355c328843b116d034606888a888d3350c2ad444780ca2bd221dc61b1a35109e2f78427161510e62738898886b16442f782d70f81109e16b8af487eb0fd4572833c88433464191832f120d105e72b81090c5d10561c68cae8827394c2f7441189ea120a1ffc27b03cd0fee0b18b1281270c6c18e82b901250fd615c823c87e70b8c23443f18b5a2bca1f7c32d0f590fae2888c8a80ef16ac03b43e982562cdc0e78e2315a90f9e2888d0a878b14442338bf2877b18bc5d4810917050ee62588d6e876f195430c8735063d05ce30082ef05da31c465740f58a8e04e42db807718f6075c01a829701e9001e0038c77025e31020b6c16d02e606c426e43618172023a1afc40f09d60fac203431f863e19421aec1910066063a0c9c039006a064a1aac1a9039a026c1aa434981b63522189c2e3156a37fa0efc3a70c42117c30583930772388c2f98df503be00720aecbe304220572182c21118e90b5606b816e859b035c0d2816e854f11bc2368af6854b13145c04295908637ba148c5a705421094649428d803609b615b827c84ab005c005821a84a30a442ae424f8b5e09dc150424d88621782124cd8d172909062628dec847716cc32e8aee845b239c6788be318e236ba0fac12705d6347a0f9c5c50b8507be713830083c7180418041d386f6156a0e8c2e302120c020e7c039006205320dec2e31be9068e0e5854083430b8c5a6419f897e04ac6f0419d80960aec314419b884609420ccc44915fd065e2fd86030635062e2c385e10e02156a0c4c8af0b1a22d205ac04b0169061e306863e82ff0e2c4da417d8722121c2ff8cae82bb16e42b641578b5609ec6388b9e82ab12cc6b7413d8b5e09dc2d3413987b62e8208ec20f022a0c0207ac089013602f458e827e81db16b42dd884081bb06941468c0b01ae3552069c5bb1c2d03462dc8207159d033615e8aa0817f0ac45d640b583aa0142058c499079d024e0ef823680fb105438c40778a8e15b2038c2ef01ba0c4c19f406b80a60f2a033c1e30505015e31e85ee80ab03142f64053808e2dda028c3691875010e093831a807f0fec6c840258c360d2c2e08d86800b160c15d8429000a00941d9801b06a608f2012c00506a60092015c5b505a60952012c0050b060aec11d81b30352008e2628c60800b160c002800306d5008611d8cc304d1004e7118c04800f188425340058b0610a400183b306de2e6432a80030b060aec21483b3003608f430d8651036214540ae89288007195473e40018be217dc1698001000a1dcc003831d0092000c4ec81a716d200842104007800a000400189d905a61dcc2f885f705aa0b340258007088a17b401540078042000c000800513b20b4c3b9800705aa0b342da80130466383c011401393d218ec319860b0c1a2724627801313b6053405f80250bda10ac29c4023800a0f3c010c00500020b4c00189d90ee617c42fb81410276274418e831b13a6012c0d48b69088a014421489e5092210ac4f640058c0e18341698cfd0046000c303860d05a600fc0218139000a28540108a50808700fc01185f10bee052c18e831b008e06a45b484450bea0b4c16a85b50b92010c21289cd1c42385c049403f807e0b4c0118047000617c42fb82d5028a04f450a8a4b14620c7418d8053148a0f141e1805114aa1244035403f8046011c2f885f7077a10a45b481270056052a011c047000618ec2f885f70c0e18342fa82d3027e04d40a18e0314a233f418e831b00a6291401284a709520eac0db8b688007181c30682d3138606e401f8023028e17c42fb803f05a6000401187730636274c2f489e70006012c00382d50b6a01544e4823300ae00e45df405780060b4c3b985b5139208cc0258057054101560cd80b50c16183408e818902ee275c5a486850d3206f4584852313d9008e011814305a6181c3068cfd05a6000c0298023007e17a402585f10bee0b5402a831a80af172471d834916d101560dc863b1c060ef41e18055161201c454b806700ad01c6303860d142e343a035cb0900ad019e2918a27146e2a2c248805080af0934304860d145a2a2417b85590f790156303860d14ce11d46874053806200a201fc02300060004169813d0ee60c4c1ab89e0804717a431981b90c76150c011800300960b4c01f80550c0e183402d802919fa04ac02940558c6606e431d854305a6))) (q (ReplayFast.packedGroup 6 0x964014821d028608d617f82e304691c3623a848681cf05c407346ef85c60c6a36ec6050d8311bc236801c8d1f1a3c47d83330f991a3e195832910090f0e1e1832906661e3a1e1c76d06561dda10ec031043a151410b40db8b760662014c25903aa38843608029008e018436e861f00620e0c71180db0636175c06640db808e00c40ea82590d8200a41c18e2318e21b741e180db029515fe25984b70fdd00a6023803104b21b042bf861f0052075410e8e0705f61a3a36ec25903aa00c40238135046a381c0918c708d8f203c16387ac81b7036c07c8c3704391b0612c81d5046b0aec11a46bf81b63372234c65719be14f423485388d4f3374022856c8d47109409e46a192ba26944c584b112ed1a7e114825e8d3b09dc377433784060c0a071c1af066e038a34dcb1d1b722fca185c30b15951a6607b818c8d27119c25346919ca61942299c18d0a6606b2347c60505fe036c028468d8c06118c2328df917b1113e1bd844f03a51a2e2128c908d1309d42a98e428d0b186c2828cde8d0709d40f34397872e17fc5fd46818452099233fc2ef170905fe265817e88d709d42a981e681b310c42f2402f898a04ac0a58e63005e019400b846b01b20a9471a467d871a10d233cc45f097612f421c847506c6120a011c12b004519de0d48e7c8ceb388c00e8553190119ce1c680768803081c1698d41182e10041514671875e10e21dac4a516060ed208bc019001e045a337c6210cdd00be095814b1cc600bc08b466f89520ae60cb82b901d5088671182208cdb20543bd466b83ee081400e42218c42088400940ad815a3172334c60105de34aa333c32f125d19966a988b88cbf1d3c402462b865e35ca314c89d03761e0a30ec32f10d517161c680f48b2b119c2888c230c322edc2534571907635da294c9a503761e9a291cbd509b9140619687da8927317c17c44898ece22aa033c5fd0bee180c033416d82da138a23ac0fb021600721fcc12307f111a6063847487e30fc423442a58c3a0a921ebc3d70b29114626585228347115c0d140bf819202fa223c1db1cd910e625e8e7a8763133474442cd8c3a0ec20c2c185059910d62d58b9e835b06b459e4401817a1002217c34d08a1109e1778e2c80d316d45c54041808201a206fc00b01bd10262788b1e87fb13ac6d543b78a2a0ff20c4c5b91afd05f61768d22828b34f46b1412980722cb2092c2ad153d03ae2fd8ce88167162425980b281a30dec25b8e8280fb329445b804f116a01f406885b101d622a2068c04f116a034430c85cd0caa01f465288b70e72171c45785890b2222a43e0822d0b9e11ac0928be90a322cc421340d1994a22dc09484fd01a2013c45a8af50656212430d81450b6a37ac42e414580fa013c45a8ca5116e1ce42e388af0b12132c454817d01f608b2094cca5116e013c45a865500fa1ce42e388af0b1222a42d8832b1092186c328835317b6116421a407d809e22d432a8ca5116e04a44468439114212d403e8d5909fa0cac424861b0ca2329445b8d1b06962172094c4c5194a22dc195884907d6226203ec1291152013c45a8ca5116e01f4075c58901d501f621c88a1028a21fc09488a9031206ec3c2804f116a329445b8e8306ee0dec437844b00fa21720a2c439114206ec3c28525113104a621c88a103761e140948d9f10fd04a6094804f116a16c421c88a103761e1465288b708e6034427e88990caa13b467d885c8253013c45a8189087222840dd8785165221fc0a286cd0e7210240948511113104a626286190b9a19543288c31094e173c0948ba5076e2da408d44098bfe376c23b41458312013c45a870b028a03aa0c4c439114206ec3c28ca5116e12d425b8dfb111905160a28ca5116e0cac424804f116a16c421c88a103761e140dc87390b221f04032822d01ee048c0a34145994a189c45b40eb8b8e22ba027c189194a22dc21c88a1091221fc25b889910ba198c074849314ae10e44508189194a22dc244887f096e189c3888661009e22bc160866310ba1c4c372889901d2124c447886f0e161b3423b83770a5610b403e878501d610cc21785290e6e1cec22384c50276051444685010cf219a433689d506561022160c2c10bc5111e21683770c4e1c44378844707920e842ba404f994a22dc0c484391142122443f84b70cc6217431387130dca226407484930e161b3423b852b0ae2013c52b8a99028a27c2249c439114206e40dd8ca90f09062665288b70bba06242cc87c110ba0cac26a88488913177465288b70e7212240c485990b261f044548545072236d40fd820d15d2132c58c44898912223425e8b9b113214442748ce11ada2f7a244cca5116e10e445084b50c4e1c2c38986930dca12243c285c510de124c42e45c58872228465288b7096a189c38586930e261b942448de30f09122621c88a1194a22dc25a81bb1c9e14ac27e843111321d84437846109d2054c1c5848901d2310a2e1c2bf0a7f10b42f24493994a22dc21c88a1096a189c38986e50862149c44c84fd19ed12461dc85871a86074a234c7fd1081046e2d887e8819f182463440b388d211da03eccb31081013e059804f115e10b41bb8439114219b42e185c50cca223445b86bf0d0212d403e8629099621fc2e388b5086221bc29f84910e12198c36b8cdb0926033c280832b023518a61bb842d009e) (q (ReplayFast.packedGroup 6 0x177c4ce85990ff616344cd896f1be5177e2ef89e10bbe26a419788ab162208240d08c0b0c1a0bac07c87718c360d2c4e884aa8bbf26a42cc858d0bbe1dc43cf896f0edb0cbc3c145df8bbe26a2312c9c70a6d177e41789a7181603a4312859905d606ec59387e71b861a5435c86e1188614ac0a985df0eda339a4d3c62313030cbc318482f93b20684588820903f225bc417496d88da2fb2417c58d105e302c30682eb03762c9c07c896d134e1c9c10b89810ece1aac35c8dd092df2c4410481a10c1a0bac30f822f063a037c365896f168e38fa4ecc58d09aa140a02ec5d71bee08bc30f805d00c621bc18c831d06a22e924d4c9390b321f544ec89e30c3e08bc171831d03420c641a883530bae26a46fb80df10d5277603281d113b9278e197885893b324e44ec89a693c30ccc40149df85c601940e8831d13bb229c091801c93b70cbc45549d99272174449a449381de124c23c48a7845207e413241d184120742349c22705f9140e19788a6835b140c349418f89e6071c0c781ad0295275e03789fa93a7143c4af45a18b4202aa4e8c5791b0d273e30b896f0c0927360868bfc93930b2c16880aa938f026c57c45178a2e02aa4e1c4f7182a12144dec4651c311bde08384f70cae071c26481950a861bdc2c045c38b8632ca098c151029a06fc09849bb810e38624dcc2b105b90a8614e82a101760b7a4dac229003926a6130805304c925f6114821e8ad305bc16a82551819072627981c8811f02ec0474009801215a2390c0090e4108e600482388dbb002436e46c180121b02234c00908d1085e00482168e1b00243864679801219e233ac0090ce904a600481288d1b0024346469180121a42092c009024919ae004866a88eb002423a4221801208821fcc00907f119a6004866887d300241f444178012105a209c0090825206e004881a83bf00240ef41578012055a182c009060905ce004817283df00240f742a780120a9a0aec00902b9066e004819a869300241a4496f80123322003c009000d0c4e004831283e700240f9405180120142362c0090d89033600480cc8027002400940b7801202da1d1c009074525760048be2925f002468b48e7801236a2192c0090649106e004841a91c3002472b48b780122f6a116c009045922d60048d74915f002461e40ff801203fa454c0091c710fce00483f29143002470d488d8012389a21fc009087d21fe0048bc890df002471146a980121aa2435c0091bf121260048d9c908700246384815801231f23fec009153d1fbe0048adc8fd300245b447cd80122f123e5c0091781089e00482268f83002457b40ab801202aa3cdc00912f90076004801c8f0b002457447818caa0d2c6b88c971bd108ee306823a8ef700242e68509174613042e7834f179202ac0e5853a8ee715446e7476d868e0d6a3b5c2eb06962fe23b3c4b31b851d962828bf28393002432b81c881670dec05940e581ca13823b1c359111d1d7654a8ac48eb307a43abc0e917f91a1e32a87fd0002005463981d70b821a1a3a9c5bb010e0a82238c01708e11d3e13b8d0102791d2e0488c6f006a01da05fc00911c202fc5234749856202ec16e474597e6340c2ff87408a5f14bc309459d81de16723a0c4eb07b604e473984e08e7f139c30c87228e7b00243608cab00391cce27385050bfe167c26e47318e4e1812397c32f00f91c9e0048b908e47002428284688e3f03e436546fb83963362365c0091c091a6627586fa8b3b1e0423c4579801207e46fc85510db914f60e68d268a5f314c37f448f8a0a195c29e42ab8b5e18fa154c511094d03f60af869881430e14208409f8012043c07e4097818a0aac16f404d842216e4714404b82262afa024c4e9181d011e1058cea802b021c2dd82a280231b442c38c5a80130044195832f002a1cc4004871f020a302c39f4009802a0044195832f0e6201343a083330e4e028404b804b0092011c0bb8009095e133457e814701d211e436987130c4e0994133820b04061d1416e85890b8e17043b1400980220cac00a832f0e6201340bb83330e4e027c04b8049008e0022026c4cb021a369a004c14f039a1834025804700120992008cca50e66012c02386cb0e920ca4397826504ce0afc02684af099613343a9848f0022302c3a54011994a0044074810508f20aa436a86bb06b50136306809f012e01240238da7029e043408280090399005636587328023183404f83470e96302c5888ce7164603a4082815305aa1c8c2bc87590022123c5928c428023028404f801104920a642ce8bce80130134023801500120f3c1e684490a5e15941cf473b822638c455f41878b6a061a183c309060e2b22185c30b15bd1ce62c3855a8e6f09ec1a14735807636fa396c63d0e311c9630085fd0c06323a38cc5a7056e39d2033c2b500cd160e6288cf48b0313dc24545698c16362423f8128883f152c0ea856885870d4c0014259886a135a11cc62109522abc3018216846b0b0c1648836843b16d45ba42179872344a018c03106560ca43fa40318f960ccc4724029805209640ea8217026a00c411a821c806304d412c81d50062011c11c81231c0e2f8c2c04217805209640ea841f047238cc72282170c361bba2c0c62f042d107e38c81d504b200a410e8061008e0aec5f885810dde160c15d83c7083e0d4c055471983aa) (ReplayFast.packedGroup 6 0x804171861b0c12032c2b2856300a238ac20f40cb899a085410082e30c3618244fc863d0ac211a420b862f0c0a14341b685a1079a04d415c406b803e009c32b850f033e3a042ec85d7015601ac16d8ba9042a34dc3cd8b3300c2072c0654027833e186c00f8027080633ac21a8201070638844d54453971e174c1f14403803e06d4304861b033e0b8c0138403042a080436e8b33095624a2201c2150ac2158c4fc432198a21f8a0dacba9033d009e2e88026808b0e341f14027833e007c1718c3717520a9c013834b1251009e00f819f05c630dc0228ba9054e114c03584030a8a186c31a85650ca2175c28d8099036a117419080270ad5100e00f819f05c630dc5d482150402186c20189f288a734dc00f419f80d6067c213c5d10e5d100e070831a87e700d401c8194851722bc0ca419f865e0a2a058c5a10a1a11a2035c0450c36007c30485b10b8e19542e785cd07e60b8c6ee80b10402085471089e700d60d4c4e885ef00a60f2c2b1842680d7171c30d86090b6217346ee85cf0caa194420f819f036a32144b3806b02350fce2e083af8c462bd20cfc6090c36158c0b986050b62171c20f80e1016a0c62058c01f1a822acc1ca801f0b62171c48a4045803e011405883af0722067a022c01f016233341d7801f008a02c21d7c01f0162195416185cd0b9e090640d811b015502c6197801f048202c414583af08a60fcc50089e4875f0904058832f17520a2e6d284028163090430d801f0b62195416185cd0b9e05cc4b380ab0bde0304058801f0b62173c12086550586259c2f785cd0156030430d849c8483186c00f86090a8a0ebc70e8c9f0466210c6da8029098a0f32022c609025601946ca84c5029e37840cf83950706004c11087ef115e31b402285631c39067e262812b1bc201940a78d9510d609041e883a7018e11744ad8a0705160d4c0e6412f97460d440cf85da81630e5420f8609025e25746af849f0161127665783d1079617fc24e89ee88b7206c22d8c16941314445dc4a078b6e366411681231c8927d636084dc8d8b188430485470b5633ac21a89f51cfe33c41b3ca050d8a01441b382eb0e31281610681fb003928062b083f293ff050429c49fd826a03aa3dfc0d71629100e3df858d0f850a2e21a8609007203dc437895d003a31fc2b38d99183a18f4201845d10820a2a4fcc9150acd1f8e11b82ad053915fe2bf87e293571f9c3e0456b935615aa188c311029927de6a0825d07950c162a1830493eb18242a38e1c93e7210c4ae856693cb04bc4f249ef82e6182404949e98b6215bc6e388428bdb0e4426589e8878311641e083bf02a205344e385ec922b2794091895c8cb7245425a89188937196c24d8c6a8297052c0a6805f1a2127b6269829e93d30e242b385ff0a961c324f2c60113c9279e304895d00a232ba4f2c5f9083d114e3e0854907e5107e18e831b083e38ca220c453088202aa4cdc09d014e0732287c61b06a6143c328485b98de00b41e8482f88aa13343fdc62d17de10a438e450380520f320e4c36b1ad1007e0e48503003e0cbc2e0893700fa068401240cb8122032a281c61b0392195400f806507761fec1a581f50b82259c2e685031b0d1fee4cd81c9065e162400f80650c36216c30682e3114e18bc20b882f03a20b8c30680650c3604dc07c831b003a27441b48b470795125e2658c15092e19ea3ebcd430abd1f5636084e48b2304343fd83811929007e30d85910696266c00f8cf518a22c8a2c8c59106661f522c8c99b0b12165c3eb45038b6a02be3f485ee803f02bc2818591003d02be2c48597015d278e00d800f043527865d581468ec3132c31644238ec2108c4eec46109d205b406b84e28f571eac3dc49d9821a18ba4e8c35306a2259a4d8c54305fd26ae01483ca92cf111422c80aa8b9322bc05587e90b911f9670089668fc71f8c25a87e49353049c18b4543822a150a1c2c4f507321214241838508e90e6627a84630f0a11d41cc848a934f153c2ff854d08ea12124cec1c3029d015e32e8cd708b6015c4d5499b8b8e072210ec2d304390a0623082809327040c437486b897e04ac0328ba30a12378473181a301990a961d7812b054a33cc327819689b3071c26c47b389de1eca405c4f10f67175c2ec85a0839307242c485931016188c2c7832f1c221ecc0e882e3132624fc4d88b11181603e430d8578901721ac0e485970b261744405498f82a22fbc23f812880bb08bc02e826490d7187c11787e71bee0194132886b0ba2135442ec32f10b926061d5862c92df072c06647f7897e01940e38e628bbf142423441c98c4607242c787f70bbe1334032861b065e12243d982e30ff620be1b4882e8ff7019445381d113ba1fec00e482f968e0f323fdc0f918cd150e080801c8393177c2ec865703921fdc2a189e08fef177c2c687f70c361334391898e8fef177c2ec86570c3e16640e484cd0a861c8c3fb45a1899a195c4e9879b0b411c8e27387228a87133430f822f1bee01943f387f104ca19ac16e853710d6115c0a88bef0a86120466e4497870211d208cc3a10232125a3f3c2ef1c9507260e487e71666276a3f3c58d1666140a0e4c5df0bb2195c27984cd0392274c3cd479f8696325a2efc79f1666177a3cfc9db0bbe2ccc3cf42818c160a0438d479f93c6188c4ec89808f070cbc44445df9352))))) (q (q (q (ReplayFast.packedGroup 6 0x90443a84b510f11cee07186048e4b0dac1e445a3813a168a38fc2f104e61c761a1897f05a91a4e2788458860b0844182468d8072333a33bc88d05f9025e00a80970ea517b62fd8cde8b872ce41598b2281a732cc45480d28a33170c00a41878caa061a28bc5190a2d0e76105895a855b0ab411e404b8d1a012a1c4c78504e6326a182c5b9071230742b7839d0609106e054841a88b3186422c440185ca1002287c65713a5136626484d881c717f407143d789d60f5a19ac6570a1d019e19a806686770ce419d43138c1a0c4a217c0a5085d096e2d7825a8b33165c651416f82de39540d085988b0b0dd42fd8584884727741f280a71842108a071c60301c6399a2f0c369073f00ec1cf454384123122263c543098d05be0b7861f045e37dc4ef416f82de21042cc416f82de16622efc34f069a02aa0b7c2e50802006c00c800f0a9a0b945888b150c1a185c36e816f0bb2216a00bc88d002d166619588c48b030cac0b34573885a1782080c1010f0a273a2a1c3930702150c3c288fc8a3b208c509879500de243a1e0c93f0b1224e2013c72f004e16641e0832b003e128617087d0875315341d4837f08da2af224dc6170db9005e47080170d9510f6262843d1301116e16e802085c3082c17e860105ce0ba44218dc885370a6c1704459897e177a200c71f181506ce69381b3029d0f060138593108d009e013801f1a950ed630b872286bf1eec25b87b482cf0d7c0b388d086bf12dc25a88cc86ab132c5f74345899a300216cc01f11f2162447f425d81de222a120c4b7046f12cc443419f8376223a0b2cbd7174505660a880d5029d048666e89e0813f0e4c01c848a80d31e1426584850996147423a402b8caa1caa013c069005605640b2802680d3009c0ac8121013e01a4015c027013e0564169820300562d7c130409f82b23734090406980d2083c0fe860d003e309c04f83a90e4901a63068027003e0bf4173872500d20ea4040888c82f706cc3284179913a12dc43d4167896623720b2c04d0b01048600f80270242171c32a872b02ce0b4c2da81650055059e0138121080217b20b2cae50406067a0acc01f1af10486013873b009a08da066c20f02123032029c2e50d26302a013c5cd019a048422c85c700a6009c6c78b290e3a1d82090c053004e13dc6c781070eaa378c2928b4f108226f2013c0cd00a6171c0ac80270241056625c882e8243014c06685ed024202740d34121803e171c02980cd024217b2067c619019d048609081a680c70b5c03180218042099a090c45900c6132c33b8558819f02ac5d28519094d03363a18053819a014c02b85c7105d014e06680570fca16c42e684550b8e195402984cd0ab103363f285b10b9a19542e380cd019e08b42e7800b0242046c055808d02b1046e16b811a824316c422584f912b60e3437e8a2f04ba27dc1e8849b06d5033e3f280cd003e1f3c3d740cd8fca16c42e68655019a033c1168cf10b9e09fc12082f3069e05941a240cf8fca033400f87af076a302a066c6550fca16c42e6835f019a08b42e7801907ca033c27d824108de14540b384e4819b007c2e387e50b62195473285cd06be188c1e187af08b61d3406683b506020854100809113e600641d9812100c2046c0628147176e05ec2b9880102f21da45664121876a1954090835505b2305c07989e0876b16c408480f913d208044f941218e9a173432a83b5182e22dc0908383078203e43e089e8824319546578d410bfe17e42a5821513ce194409080f914ed105619587c6876b2d9445b40cd8caa186426283b501321164030811b018a03321dac5b10caa105416c8c1701e6193c1da44158caa39f445b435f8b62112c4ad838d082a1bf45a9854906bd03361e7831f0942053a02bc4550a12173425f8ba300ae033429d47e58bda171c39d801f0fca0b940328b1103f20fd413382cf05ae146c1a788b690b70d3c28d4847803e353233bc0650caa173433b881b04ce173c01047e58b8e007c49e85891a9919de26286771c791f8e5ad87e480070d3c00140538bde34745b280528b03007c2c047cf984e1d3630082e705d2210c6574717898a384a2f6c5c7003e17b20e4c5b308962e6c27a838b03921c5a3a1c73b0e860e442ff801f1aca1eba39dc01f0b8e160631185808bdb21142c4859786560cbc423445b8666116a2c0c68f003e16242cb845a8ad7080458a816b13e515966b3887c8ac316045a789c28a47044c39d82ff07260e044464131820e132c3aa84650261043e087820903f2027a087c2fd0606043c446441d915e107204fc88d013e0bfa0d3c065021a132c0a8814d034e073228dc2e516222f3c19e44d3821a1d3225dc1cf043d127e265867a893b2dbc42d445b86561f3a200c6550b6a10020dac4e70369107e4f6829c853f02e414f440393ba3052071c50501c6337a1b6c0bd09a50d9e25e845f09ea028423a84ba857318242db8b9684c700e46054237803e1eba022c1d5046d009e2d885ec803f007c01382630a8e16ac67584351cfe33c410685470c12186c15c82ef0dba181400c81230636364c5908b8f0ba6011215cc5ab0a8e18241b34263804e007c666872e836b17fc2828522825b04b418d4195805a06520cfcbbb04c5032e32b850f0b9e173422d80aa80d70b4402f826880870d4c0214027804e01ac0cf801f036a) (q (ReplayFast.packedGroup 6 0x34023839c801b00342e3808d001a0094046819f01ca301c00685cd0caa008c3f786fc81cb00340cf808d039200340cf808d01ca08ec2578b3303a2112c0328bef114e15641bf899b02b22c3a072c08d01ca045210dc36f0959067e0468b3301ca023400f819f061a14720e4cd350391069e1ac8ad0833f2ea4046415393fe10da072c5c100190236006803b8b820e72006c03b011a00342578590811b054c01d861b001a12bc59981d1033e05bc04680e51251067e17180f9033e0c02089c61b06a22d62072c03b1666023400684af01ca0fac0d3408d801a00ec171860d011a2c4460581f90412186c1a58d8119ea0c6c06b80b5194e2d1c10d408d80760b8c306862f01f202343b986ca811b00ec00681d1011a2ea40fc862f01f20b8c306861b05f612bc0bd80510c7a16b410d83190c9e11a4089421b895e140a0cfc1230fce00a40a6417b8e4e007462685a70297175413e408d83a22ccc30d84af05c618340468ba903f215e436080f90246052c5c2400d8076276401d8b33007607440068c0b01f205be58882e30c1a1dc2006c00d02a717440b7400d801a00ec00f8ac50dda1b34493855d0eb211e2006c03b03a20034046c08d01c90036006803b022b007c562801f0dda24dc2ae891b03d21d5c331400d8076007c313801f0e22198408a800d1272184c4104115822a0d6c49c41158e161c4c372801f05c6045433180e9060207a4629890d125a067c3c9411592321e440cf890881cb1a1419a850509ce0d445e380e4802f18343b98016811b186c171860d066a141439984e701ca1b7467181f91c8500ee0468b1103f2302c01d811502a602341728b1103f20e7401d8209068e18342008773065605ea0a9c08d162207e401d8c0b022a023458881f9073a00ec1048347181603a40f486230ba2086c3e788e8811b00ec1ce860d0ba2054c16c808c821f13cc2828c6b021e006c007873c811b041454e81c70a8602320f1c725080905ee46784b311b5054e01d869501c7133432b850509ce1c8c04c895f0bf6399c6198c2118cd012e071839b0e460c042fd80751ccd00ee1ce8153007605ec14685d1009505ee1ce85d1073a054c01d81e302f5086e10d832b11f2163447a421b8b26162419588fe83c70e7434a83c1078a069c2c0800d8c4e0f6c62a8c8303d20ddc58e8c7b16da003401981e304d9069e32d84b3096e24820bdc39d02a600ec0254113924e245c1e0890b01a2249204cc5110c321654154863702f60c7a025c3c106561a1a01dc39d02a6134c04c84f702262f3402582ff00760ba204cc39d02a6026408684bd060607e424240998996043403281a70132086a1e0c93507811a5619588be88f311e448b45ed8a0a1ccc3b287410bd9160619588c286b72444498891d078203421a3c50509ce1f9439e42d98b5a2e5a0a9c5c105ca309c17282d9068e0cfc60580d70d9618341728773181603a458881e9068e0cf4135833f02a62c9c1ad832b11e2238c3c688d718861d9c34a435b8c1a0b943b9835b0b0237621adc2e50656206446f88d3051e1d9c35542d98c1a0b942008773164e2c440f4832b02ce0d6c6ec88f111ae331c2e882d886b7059c17288ed10321e2447c88d3058e06ec6e186b906b5211e3a286470d31079638e81e510472c4c05282d484ff16cc225838b19d90296052827f12fd131e1bd8d4503a5045608a84c685f72d1c5878ddc85371b0426f417582ea3862046cbbd05360234016882285d30bec101827985d2386413c8db102eb023404c81748aeb15d4614855c9047026c010428d821e154414687c68b0b15342c2480180be05423cac05f0396053a14ec28912f506ce06e81a90365095e12b829c8e9b0f5c00b416d8c0617f4174816c8e5b266c38cc0c70ab10ab613482ad04c909b61368ba082db18340b683e1002d05b6396816c890b0bfc30085fd0c061834242874d0c7a1e5438c47e589ce321a263c785098d09e6172888d051a09e23e8c01909d20f840b64729814a026416e43b387660f222cfc60d0a221b0439483e10b3e22346af47cf9bb2198c4b042798c021f1c44640dd85ca0cf419f8279186603740a743ad81561e6c1d683ce8f8f0f645d047b58f6a255a3ddc37b12ed1ed64ba89b3089e26b2256c4ad026e128a3cac03b06ca22344d8474d9c62121a10dc62f0e9904a601c8b0d0c0a04a42a4821a8e9b240c0a6403d8c1a0b9436e403b807600f418146fb818e11722ecc2b10bb5113e2c3844e835b1884260812b035910ee276843a8943186c391448f86961a1221fc3350bae176421f86fb01550fce30d874c873b0cac3a3832b09420fcc6bc8333073a1f421f9c4a1065623bc01388f71af20fcc46a84b70c4e1c2c24788c489430cac3ca8d79066612823cac32b11ee35e401388c911de034446a8b2711891da622a8bee8ec311245bf4743849a1082343c8bd1182230c06888ba8cef10c4573448f804e377c62943f3821a05fa1cdc4e7091d0aa6233861905510e1e25b852a83df12cc3ae40fd89d62822001c2110006042407c815d070e19da001c2110b760c0400186011b59000e108830103de18041cd4001810e13e42d986871bce17342e7800300021d0c457844118e60fcc07e81d701a5129671b84a48e9b195432845c992ce17223a1c7e91d0e02aa24dc5450935139632684e48483) (ReplayFast.packedGroup 6 0xcf42d3864b09b503c630681b305ca000c19b82a7042a08440788b1502d6257430287c1073a00342e180fd0c7a16c416d880d17a20cf432684dd07ba177c030824281fb03c419b8211042a06cc172856b000503c619b81b30006183417282a70a8e18140b8831501f2055a053c5cd0b91000e00181050629029607c81090039000e0d982e5062a1c740018277073a265a001c00303660b9418a871d00c637540ae4063801a03c40d9400383660c54031800305ca1c7458881d70cfa208a031c60d03660b940538617014a0c54031871f02021784006871d05660cdc07e822682030b94306811d0201018e30685b9042215141828d8900c5029605381b305ca003418a871d014a1a3419b40a583660294588415d85ca003418f8b12814b06cc30b82e50c1a151410086050ba22c4c0528968814f06cc172860d04b2033418a810d01f21c7c00e80a7030e13ec5fb815d0e3a09bc22a84cd053a0b5419f864f03461504055813f074a0f220aec5e108aa133414e82d50c960cfa053c315021a09640d982e50e3a09dc1ce871f019a03e400e826f01d2057405381f90f6a26da053c0a7069e0d1c266879b078e0f441d2806101550d1e1a7810d05ca18342f08363099a1e6c32683cf027e15020aec38302b90c7e052856884b306cc006831504b20c7c3fc4337962206ca18fc32911d50966172871d021203e41ce827b001a2c4412c8843199d0c5660581b286070b6c3d687770fc21b1c0378ab886030b6c170c24310190b660e281d0851b24cc48f84b1124509e60c98db083a317540e840b3900602cc3ef403d807a2032124c3291201086e2668722828305044a8420b87b613ac32184e081671fac3f980b3100d08262ea80dc83f326244d184b112e906ce00681f903661f6a0fcc333082900f61ce803c80eb0ccc3e4404b8736012c03a82a71ccd07963f6880f0fc21ffc404880509221fd20d9c329118d067e25888d882df0ddc21a416d8afe1ffc3fa84b10fd9054e5ce8412828312c44a5403d8652241200bc96b06f62542006c0170c2e00341728e550802309c2a18c0b003615342e8803d1045043e1a7898281fb2d1c6268584801b005c00686530c210036006801701c717444a14017994a038c1728b4d002e038c30680fd0caa16cc31f84eb1bce0b940878c0b1046006c200410f8b8203f607e8dcd01c503f60718e55021e186407182e5002e183420082ff0ee6373c64680fd03c9043e07182e5184e038c1728b4d0282043c07182e5001a054c0b682ff05fa03a40f489ad12ea26cc4db89891346341c6a18c2a82db050407182e5002e13c420082ff0036208c282896c82a72c9c07140a799ce0b5405385da8283038c72a801701c60b9430684010a860bf400c81410d3219042bc414181c60b9417e81e9001a043c4ca8999105a264408ac5870a5d043e6e980e3801a038c4a140e580a20f32071c0e3002e18e414640438c36010a071c01701c604243a682d881c7005c006830304121d3449540dd89e202c204cc1130c3602c2031c08d0ad9011e3308612802f005c6e68ca5001a250c00b8105002e011c2ea85d30839011e2e080470132018c0068ca5063d026600b84f30c1a043c42585af020a0bfc181820904f1018e291801781322c4410481f9002e1b041058c0b05ca18340318d5f0c32144406e821b0aa9037630c820903f20b94306857902d6167a031cca501c6005c04c82e5169a2c44186820b03f2302c006860d022a1b0c58a80a507ea05ac07280dd0282054c1a6806500c614f20a9c0991816005c0718b1103f20b945a68115014a1b0c1fa8b1502d61834006820b061a039406e81410a36026c032853c828339042e6881a81bb195460584e70a0a054c06e834d10fd03962de824900ca05b407484af02821ed407241158b82026400b8b11041207e41a380e30d820b945a68c0b0c1a100407c83e102de15e40b8826b022a30bc2724115801a026460582e5169a2c440f4820b061a04540328017130605b6693872d0a79045607484af028203940b6811482e3192c19e416d851e1aac35e86cf05d2341c18040e58f4e25640cf883681bb173c28d401781322c440fc8c0b041203741728b4d002e208a06ecca501ca038c27d8099162207e41728b4d1816208c38e84ab00ca13340d980dd062a349c2e9879510290396071809905ca2d340068c0b162207e441180e9041618340b880e51331038e5938099994a00344a180e30c1a026417187730c5e042407c89b51be90266071800d194a131404c892a81c732940068943194a05b416c80e30c360b8c07c81090c1a15e45d440e38b820b640b6810d001a0b84071831f9282248c489893b128a24cc248891e8603261c4b9895507722682174c98512e230ac4cf42e78f762562058c4cd016105b6652816d001a250a0b6cca5066e0b6418182ff041218040b642d9801a24aa156c98712e612c44d042578b4e1754122423b88a60d945c74203885e07462e980aa839313b43ad816306860dcc13986dc81cb03944ca85871321068613a8256833f14a44eb41718caa306a08ac827106620a4227883081cb25344c884c712c900ce0b881af03621942006c00d03420e742e8800d0342080c17e82e70065035600e834901aa129a019c0650559009612d8033049d00360068ccd004902361b48cbc804b))) (q (ReplayFast.packedGroup 6 0x2fba08fc11f01a212d443a411f846e21e2080c091036a0404265801f1531040600f875d065e21e43bf81bb04061cbc2e0815c81270ccc19781b50122040408f809306bd047e04881b500ca008c4e3899b023e02440da84c5065e007c1f5889301a221da080c091065e007c3ae810101263542080c1b50122019401189c71336040408fc4391586061c1d387fd0d3e047a080c0230372007c43c820302ba0b0c08040938ce2024a118c69f003906d60488231139a0cbc199861b036a1ee404882310c3613bc03280b1046b08ac158825e8137186c058809b039108c604882311752007c3118d510eba039457a802f03960722118c091065e21ac10ac00d042a13342508876842b003400f875d095e12cc250888483930cd40e8417d8c1611840be8496836b182c23081b50e75024604887af0c46000a048c623001a02440d0c5930b1210842e3859681230cbc0068623042a0a542b880d1107a0e74195866d037601941188421040612d4108845f0be611443938619039202442d7800b03420bd2048c623001a0a542b8832b0cda06ec26582310842080c25a821108be1144218881101220b1c0378a03141a27ec062841b08b908c60068c6d05a6023c408806f1425089e43c849f1125085601d8215099213bc25c850f0a3e1e5427784c90a1e07441ce4215801a188c21085930ae220f43ae84b3042a08461978210842b164c3ae84af001a1cfc69e4211865620fa0d1c1a303a1059e1938166841f07c462a42039636223a100c065099a0eb20fec55307fd079623087d083bf13343b440ad8a9e02b20e4c60b1b4106ce2a887c68143118c05041a7899e00a20c9c6f50abd061e0ef843882f713e44dd406380c61c6a0b8c6090d3105b63278744809318ac570402585da19a2007c15d10e1002e13b825b009a0094005800f009205943008c3517e9059609e86a307c5057645180d11101024e305845f0c4204ac21c845101260e9c43740c19b662a941178265018226e20abc8a913e9050e1a8822b1b2d01160228320826f387c25a8d0e8267252425a894e82530d2c1d184aa823f117c25e870c823b08a4341410f8c360d2c2c18d7a821b3044562410999d60416018872e8203206c63640fd865e226207cc2bf18d903c6199857e81cb35442598e1e819b100c60a867b06ca108a059cd890d4d02b61768520815309ec07f40a584ee0a42046c11f0159013612d8037049d01166288231054100c6311802980622ccc014403584f2386401a8174807b09d414840298062186c0068029069636045888c0b095635ec67a816b03aa04240548c50805300a42e38031007a0034046403d8052171c01880290b9e0b8c021861b001a17340528045063200f405589d100c2156201ec029014a00c430d82e3001a173c022804d063900a60148031014a02cc01e862f03fa083c07c80a8807b02940148031001a00f411980cd13c6105a066c0a5007a00c4014823301660b8c3068215093500f60188029001a0b6c1718bb30ba200f409a82430fb1030e11a86c6816700a42e8892881531b04189402980620034014808d956e2ea2028c6a9081d012e3838b4b1cc500a6018861b05c60034306804b014a1c0c0ea8029008a1bbc054812300a237741e6804d826e0bfa025c0310c360b8c006860d0fce0c7401e8109026e04d4025858f014a01340fe82fb01c90136018861b05c60c740998135026e0424086800d05b6278c0318243160e12840b680c2809700c430d82e3063a00f40998135026e042408687e7001a183402682db011a012c0528201048605b40598301004e030e0d38ae2816716ac0bd408d8062186c171831d007a04d409b8109021a1f9c30680a50402023417d83cc811b158c04640a5975200c2031c00d0c1a2cfa029c35119bd00f6317803183660b946138003800618640d982e50c1a018c01884670a22302c2568b4700a500c60d982e5007a018c01880030c3206cc172800d0c1a0acc13b827304de0c54066810d014a0e741a48c8d168e0da4256828905aa0cfc3238b11052e0a4c14c863f09f6101c06182e080c7000c30c81b305ca0034306806306860964233816b062a04a45884063800618640d982e5001a18345888c0b0072075c1a48ccf0c0a04a42a387be8063000c30c81b305ca18345d18509069e00c406684c10e4602cc3bd8063068502ce4b48d31094d018e2848ba30c3209dc139806308522d1c0b2857d125d018e25284a2806300c400184e708b100c60d982e5006200f638e8c0a806306cc0018ba3069e0b9428483390346080c6e2400383660b94306800300620bf46fe816309da1d6c1a181d903261b74360829b1a7e191c2d283f103920fea018c031073a003401e403181e2000c0d982e50c1a00c413b8bf50b5e0cf40b5884700c6083c07e4063804a3032018c0f1000606cc3068031108e018c591403181e2003408085a9020a02cc01885d105b6163c08e81e48063174400681b3066e170c07881010b52041416d81e90006043c018824300c20742059c0f1001a04042d482db066e0c342e8858f01660c0c08ec23514fd02ce0d981010006003407885a90ba2041419b85c305b607a46058031048604fc0a1839a806302cc34780310f9212cc6ec4105964e06ca080c1b3000603c4006833704aa098c07ec1b305ca003430684d70e4e) (q (ReplayFast.packedGroup 6 0xbc03089c713361a9402282a31b2e06a43e6407f803e155c14e8091097a0182015c02b001e02e403f80a3898a10f4017819b01f231b203fc00f0056039c05c801f040a0fb40958285098a019421e8d9504422a8c08b86bf0146004c55d807f019d03e609280f881cf003c05c802f138e00ac21e84af01ce01ac636851701f31fbc72440e7801e00ac1f384ab017210f40cd82290446365408b80e9005e271c2578621003e07a410286bf01aa39e43e583a117de0ddc07386b105f22152073cc530df215ec4b1402b8aae003c05c801f012207dc102802b02561884257802f1b2a088408b839f01aa1f2c5f740b9973602440fb8205007b19e4274843909560e9c05c400f803e003c3118d0f1c3e12d401e83af18aa07a40d687b0817300743c280b8814f1f9c00e403d8c460a74015803395ea16bc27b81071b1e14943aa8393070217fc232878502ca00f2015c09103d23152007c00f0e5d009e2da861b0caa173405381f50bde22bc093835300860a0c0a78e4507e6065c4378005077e14546e58374801f1704015803304c6007c313870b0e22198400785bb010e009c609837703821462007c32f001d00ae073802b0066007c13840e78066098c00f827118aa07a407381ad0e5d039e0f4801f01f2085a019c03301b7378c12d40b985de048c07d804301cd00ce03284cb023a02440fb820500d218f431b803305a60eec2f78967024e053c0d481ab07e500ce08e8091040a07dc03486370f0a125c0f484cb00ca007c30d84ab0066315462986ff0172121c33f83810cd502e6265848102660f32042c085071e036a030c12b02aa073c009886f0e0637d2000c4c5025616d400082c30b9e173401780ab0fd202e403082a3029a33bc66e414797c2189a040c61f010207d411b801f1aa2189c38586cd08ee0ddc2dd84ab1af60d2c1d484eb04de0e8c04280508103007c0b6872f015a0bb40ee846a80b70204081805b0a66051a078c0f103d20a8600f8c548537188c00f829b00520a7631180491a1e03446a8429b93b2188c0f4801f1c3e343c25a8c5485331884260812b15da14242534059845e2ecc0a7805910dd0a5e1a989a8852736540118103037e071411ac4c5025608846f080aa844308841d3866e804f0cbc4518be11101003e00f82630c4e1c4c37287110cc21c2c3668027001e1d7401dc8670f3e213a007c00f10c61d8c01d419b801a00bc03282731b2e1fbc12f40dd833608ac30d80dc83370cd432b861b089213c42dd84cd00ca1f9c20487610a72072c1bf850d0cd608d40cd87cd160905b613186270e261b9438586ed0ab61cbc1bb832f10aa215c1eb869b02da11bc00e42918c36003400f825f057e085c13ac34b19e9085e13186270e22198438586ed0ab61cbc1bb832f10aa217c29f8b1c816f12fc05580b70a0e0eac0038d390c06085a10ac32f042903f626684a1013603f2139c621001a36543f38cdc84e302440f48c5504c70cbc120425b80ca363c265875507260e042ff860308ca2284335822903ce097c1c48c4504b504761c5849f0b7613d41c58065099605fc24180a101f617fc30183990cd608a408e825f1cd63572096c0ab06a604b2099c3a10aea04cc19788b1049a227a12dc4cb020e270a105c21f03ae2bea0c8c21f08e2018a06bc5ff0e4e05847344015810e16b427c80970ea60054616819104e209d469280d705be3194644840e834716b427c820b0c8a068a105c163041509662768c6b0e79090e05586a907a908de2bf83310481068e1ed8d3e82cb16bc0b28e19052e169c212837082ab006c6a7410d834622d201dc00f01b2218a013c88710f2055443440038c46000c01d80270b26188c12c403b8076188c0148243052a043425b84b5046e20f2086c03b021a188c0148ccb1a7904363118029021a20f212cc5c1084104363118029073a00ec08683770b82108431387111a7a095633081b2848700ec1ce85ed0c4600a469e423797360842113c0ef05f106ce2b98b1c835b09dc127808500fe06cc424897f03a1068e13d88e683432c7463d844d167505e6629885503e2207a0b6c085071e31ea08fc3db02da1d3a01dc623005220ec1978623034202440f4862318a61bfc08f829500761d0a08fc62306560e7432b81451072139c28283b7034502460848091023e05e400687dc82f30424048861d023f188c014811f012204240bc81ad065e007c444889d0c5212d410188ab036b170403e4179821202440d6832f112a123c42c411f823e2ea400681090c460244347411f865e01f41978091021205e40d68333023e1ef20d6c109012221120bcc091021221141978333003e21ec3de81ad02f206d40868377098a08da0d6c32f0212024442281ad112906d644e862902f2080c4554187845237d208fc43908be365422883a701f619d2049c12b09821e540e4409181262ea40484093812618ac048801f023e06d4032805d0c360cbc3be886910ca21b40dd84b50c4e1c4438a86f10d76213c1758149030d04ee4f5813b14ad06d60498091098a0fac080411f8126024426684a102030cbc433409381222ea40da8091003e0cbc0498101023e182c11384b50c362214429807d08c20bac6ad84510e6108de63685e917dd089e3058473065e186c449822710ae01f4230839305d6356c398418784be35f418c415d92ce) (ReplayFast.packedGroup 6 0x15408580fb002a132c08e806500ce018c16985a318da00cc029808b0cd601a424b8be707020574093814f030a06a42e08c9880c7015402880390002132c032801500c602141c08053079a0e942ed40858072015407d806508ea19ac340401b8996125c066801b0251018e2658b2f00c601640f2892a80cf018421c83a70039018e07d810b08ea19ac437868880ab00e40288015099601940a681510246049c4e3899b00aa0734063806707020e4c335823080b30bac1a58bd2807b07dc34440398072132c03281e10716180c02181130d520f4201cc0510aae186c265806500b200e42e780630216021401e87fb088a259c4e8812707e62c040a74085801a125c1408bfe80c70194042403980b20194265861b0aae00343058089021600f401c821f00c6006c23f870e807b018401e408980ca132c042cd950109016603284cb0c1608bc2eb8df70fe20a5c158881b189614dc1e8815100b211fc1c983f8807300e46368229045611d416e838101920d52033c487188e0f22028c0db1bc6186c08384f700a21d5423284cb00ca019c0a88253038a0d2c2b0405180ca1d546c7826508ca118c1c989b4808b08bc5d94009839204ba000c0090002155c02281bd001a0ef2022c009008a1dac3d8404580a2002434980450aae00040048031003e0cbc0118d95133603a40cd8223045e0f9c04485650ed605e437c85768113198c43b4081825618846ca84c501ee040c00e8349074e12a2028c55700020024018801f00a2086414e8c5901210186176818680a300042ab8009006204ac00f8045012207a462a84af039e25f4139404585260022018cb9b08be12f4594860b0256188404881cf00c500260188051001200be1978333099a186c39187b88013014401786231a1e0024199801f000203946a886270e161b3423b83770e2219843118cc70f621eac57a879f03661704022405180120cbc02884f1013601f2028c32f036a0cbc03e801f000200bc213832f04c6189c3858c5500121c44609837703d21bc4032803500a2088c2bb889680a307a414840358b5a186c03284eb07b62c7463d844d006a08ac1148243024e0d4c0fa8e4504d900d63a4825e805f0024000802f006a132c13f844b0716343201ac001005e002400f8623006a387c265817f07160284028870f0e0e04fc54c84b51a1e102431a819880a3002426581e10bf60e14176817f0216000401a8557043213d411980ad17660c6415a81270d52018201ac001005e002427a8557099605fc1c58065070a02840f0810b0452094c0758127006a017c044872f0b5a0af4028405f813a11341d94035806a017201cc26104ca04d402f8baf062d00be6f1800980620024017801f0072133430d8723042a040201dc1df00ca2dfc3f88457137100e63118e1f009207bc6a8402f806200bc0f48263054100be048832f003e098c741803b06f621dc3cf8850801300240008039012213bc264809f001e0bb4017403989de071c083819509b100264ec860b0002155c00484cb01020864032808d0b46025c39785a9010a00e410f820b003607541b5870f04ce18b424085ea810b05440a681270109025e265810709ee1d5413c856115d607cc420408d8b7e1cba040c0010012024408384f71b1e1d54292839316561194575878102e9002600486230002155c0be80350122017408384f71b1e1d541c98b2b0c0611943c28175046607f457a40358996187c305821900ca08bc6fb87f10fce0ac416e85370192263a004c6230002007c00481e9012202046c78d0f1c3e0ddc25a8e828013132c000801f0c46002456d8081026d002626580010aae08640328009029a054460a80df024e021427b8d8f038a027c01a8e5b070221040868229175e099a042c99b0e320732004c0010aae086403284cb0072087c00d81db0e1e186c00440818122041c27b8d8f0eaa14946e08381072617fc30184650f0a05d411481e701522102000c031000101fe125808c80cf182c2458311016901163ba87c30fe609743f5403384522d42000c033054a0002019c0330b8e0002019c0330002202c0224061871601a41e882330055011601980451c3e000400f8623009207bc3d98d508067011400f8e1f0c46343c25a86270e121b5c38586cd000200cc03080f11aa2020404b8d471855018627a84cb03c2269c1cc823301d6046471f4033808a007c311829d053600cc04840458002005630f822f0fce37dc335805c800301142ab8001002a13040308c590d260242022c001002a1fdc0008015025613043ca8023038601140428234808b000400a802303860194029812b09821e5404881f7040a02da00ac0151c3e000402281c700ce195c20440678002133400f8623009207bc6a881070a4a043c0c7405384560b2c1334045802a000402284f101f901162668e1f003e188c2ab8049012207bc0aa8d5109de027c034886f005f075430d80b106a20c62015c41113fa122a00ac001099a186c19a80fd0c7a18ec3fd879b0a5a014a007c4ef00d1000600f800f00022ca4015829d015e000400f800f165200ac14e8557002a131403040158b7600543a980b9008a019c6fa402b801e0a4c000c00f0aae00ac03f8001005d02e65fc8d9705da0c82057c5bb0586173c2e68655088202ba000cb9b000100be015800f00fe2e6c2ab85bb098a)))) (q (q (ReplayFast.packedGroup 6 0x20c0008813006201840958143004613146ca80810ed612dc13e85370976012c14340478106011c045c08b0d862172023c0830002204c00089db003e0cbc44484b50c4e011c3884083994a020c000899f0116268a041c0830c36173c32a80910b6205cc08d822d0b9a04b2048c083194a170400089ac8107020c65280970d8a024204bc00101271dac49d40838106022c65280918d86250a045c6090c3610d467585470b560e541c681fb045a009436e81230c0a08ec6c9814a8107329400089af0002329445689850c36020c4b884b112760bac1a58055063608a409189910f3e1e840dd80ef0b3a0ba44d684fd0d9a1b7c045888f12a5022e01a84eb163a0e3c0ab4083994a000449d80550452125c4c840458c3e37dc650822f018215140228319140a0384187407f865e1d42039c3330f51019e106806680d30cbc44a4067845e0b344378e4d1409018e1f78816806300040188df080bb075471040539b1236c2002cca5005100066528029194a0014000855700a6017431887c50b16171c459405d865a00140338063000a3294000806700ba155c10c8e0b05b6030c52e40678002001465287da80c7171c087405380a6001465280578b822bd2029c0050002329402b805300ba218202bc053194a001402b805d80b22bd202bc001000a32942804053994a00042ab80050432014c45c87c5102e0b140f682db15b1014e65280010aae001410c8e0b05b6030c56c40518d5e341a01ec2ed0079010e27b81110e6a2afa01cc38f010631ea002c0050072155c00b803b00ae001a01dc82f099a019402887fb0f36110c22b822b0392176413340339172161c4594017899a0194028800d0c3e0a6400a87f100ba00ec1588e61071e080421f83b10321001e049812e800b005c01c800d0aae001409580611b2a008c2628081022e266c0cd80f918da073c35f84bb000e004c2da80278c8e054a002c01700ca0eec01c800d0caa00142da82d30e5617bc636803304ce17044b389d1040a049c02183f3004e0bbc0d58120800b00e400b86550c360194029806308961bf416b88b7052e010c0fa8af1000a0f2c1bf838f10dd018e612800d0002018c1bd85cb104e05040f8894d1226124c3cf879880c706d40008063013617040fc4063800207c42e0883480a7000401c8017184a17044ba404185d60bbc5da808718f60f644c9817a806b010c08986a8802f2c5c0348377002e00e401a806100461314040899b033603e40208061010200346ca8117098a008c3108c6d17de08145ce80d4808300340308081098a04ac2ab84bb014500d601c801700d2018c0008035011601044998059134501061be8379001a019c1bb800100e6014c020804f00b22182029c92300b22622020c0650002010425880651a0e124c37980910da613e40438bb5196630ac20c80e900a60a2a020c4b10b0e0a141f6800103d20bdc0f58c2b0da21b5433086970582146404881bb0b3a33040c0818309fe10cc03f804102762752048c79700b21e92039c001128201644d940358002003401c801700d20ddc03180670122025c039804f1136218401a8b1d18f61e7c5aa40738b0e01941bb80991a0e314c37a86ff0d66089c039882d104a1e7c3bc4073858e2b9c128807313e102660f481f1105a00d441a409791660ab470689951282124c3cf87a281230034441882912e607c408a4067800225dc3508067000222e46f28999128a124c3cf87a680c72c5c000806280d32c5c00b8039001a00040348099013a024445289a10b0e24cc04689a301de26340d1879c8123003401c801700d2000404c809d0122025c0308d95010203a405181e91a8a157a04bc001012e0ab404d81e9128206b44d94091801a00e4000809d013e365407480911166161c046409f8002027c2c38739011a1bcc369847709620a341a58979192e142c042409f9c1a0ab404d409d92e61ce437686ff123e25d44b2811f1052161c309409980ca00543f8805d056214dc0f482a5013200340c986b3013612bc042815101d20be204dc75f0abd02662e8897480d3005c01c800d000222e44bb80690123365407480610102003435880a303d20be2046cd450ab501a600089770d4211dc36886c90002157c0338de4802f00e458b801700d20004045837b122601644ab408b80020232034cb170072005c00a800d0aae022c04880611b2a008c04084c5133601a2048c001011a024404bc7390de61b4c23b81f900b20a32048c00112aa26844598987086233043d189950f3e2502046c91f00b225d2045c001162e019a034c6fb00ca2fbc38b839e80cf251402c89b6802f00e40008b17011200040068b1700d2172c173801700ce334c2c3808b18a6341c37f86f50d5a0234414882b0922209a046cae7051e10c41358d7b1225022e0f882f71052131c4134069962e0004034808982561dac26282a9125501a658b8001001a019c03482ad0d42161c39c86eb0d6a0a340a48054810b229468a888280d301a4042855f0de61bb436986ff08ee25ac414894712e60b1c21885870bc9021670687390de61b4c23b8225110501a64d2898b12b225dc6f287d70771019e58b806389aa038a02ac61b04e90146093899c807300e4007c051021613bc04c82ed001d014626484ef11fa17ec301833508d2044c28680ab0396200201cc0510072) (q (ReplayFast.packedGroup 6 0x1a600083c280cf000441d406380022b1a02bc05711710186000814480b300fc65288a4807f188c017c001052900ae02c802a8013002426683b480130024266839a8013000401780090b9a25ba017c0090a0a337c2fd85cd0b9e399c0e587208013002428284e700c2355c66f8ba30bf61374733836b186606940e581d1033a018c29a803f005e37b42c7402f805e1d1a031c6570a0a139c5b8406189ce0af432580b0809b019401340098a0a139c02684cd0011013601d8425009a176c0e581c303a10136212804d0bf6399c28285d5057a00ec671865705720f9400c8cf9038e307a01dc061007611f2030c0610b8e14244174061994a009201ec03d109900ee26685b10cba00ec29884128077115401d405f86460004482405d800215c202dc6070c1a009a009c01311d501662a3813d03fe084c15783e10039015e311805580021082019c78b0065008e3738022809f183c012404d8a0a0af466f404b84820212024c001107a003403a404780021664023800d1011011e0008248808b0004347403b834e00ea020c001107900f63c780ef11b100ee32e85390a76072c4bd863d008200f45ba82cf0075010610e84cf004d00f65c48b7480772dec31640378002211201ac001042230244484033806622b2017c307061500ae2dc85470bce09dc03b80a502720132014c0010f5d009e0008cfc804b0004011c02919f9007e0008002802f00042cc401583ae087c0068cce8027004c2e089068027177400a80130f1e068c4634015802a1e3c1c681a307b62ed402f401582ee1712009c01311e6241c47d80290ba20f1400a884d12022394230858711b203bc0468c2b06ee0954368401582ee241c00a837717e639a41ed85ad0052174448086430c92005c5c78ba111f6062c21688c7197605ac01b8726802f231c00a8bf31cd209dc13d8171103a0cec72d88fb000e270200ace6917e606c42d683fd163a31ec05e85d50155004e0bb85ec80132f74391400783e207b4426800d0fa5000600280070002307400380010b72182400480130c3e151458b8acf004a084c36e804515ad004e00080070026005c2dc85670a92005200bc0091c41004e0048383072a186c4378012802b16e42b3856f0bf2084c0534013803a048c3f38e330635003e14f841e800300240008667162e0024000865e80130024149800e8013001c00485b505a6003c310812b00c213146ca802318da00ac08b82050026009c06a4009801e002400380150036005400f8623001e000403080171b2a008c4ed8df30c3a00ac0dc8035096e080a00bc00f00c2005400f862300020d9c6ca8df3006a03a425b8662802b001c0078015025616e4103822d098a01940358c6d002e391a015c439074e11d200ac001002a024c00740158986003e00a8007001e006e1038108801f000400780150b822b4a00ac007001e16d41698015040e39fc694818919d60a8c2a4854b04c22d7c01b801d00e20d2c7224015801e309400089ad0b82003e003800f0b72081c58b8bcb045a042473f8123002a391200bc159029a06a407b81cc802b0d2c4a1400f800e003c00a803a801f000458b8489162e006c0158001001e00bc00b400f8002003a017c001005e00d401e801f0c4e187438887130862198437280d906b20e1a01ec00112a622b42188cc10f4226443cf893a806b37c44b8402f8fc612c44b8401b800e036c58b802b000e000400d80691321006e24f8497072600f400d402b800e03740038b170b76000401580871bc6003c017801f04c6051c6f8402f80022c5c4d6802b000e00f402c802f00b630b407b80d3003a00d41bf8040805f06fc16c402b800e2c5c2dd8001023a005c007802b003e1db41318df10c4e1c2c38986630d9a1b9407784770c520ddc295842d00d22c74397402b915a1e844b88cc101de10b461586d50d2e34b4036899119760f6c4d640178f062612007cdf3133d001e000800f002e001c02e8666801304ac26087950532002200bc00f002e00bc0154045865e11ea007c02b0c36086c003802b0c2a2b5a003c00f002e001c03380c0800f005c015800f0196001a00bc00f0c12011401d802a801f00ac435802b001e005c01d400f801e00aa018c707011e0c34134402b994a00c402b8031008e3294000866700ba01fc0158d5100fe343c70f84b5003e189c38586cd08ee0ddc19780010cce013c3d885ab00ee012c02a402b808e00c46528d0f0002199c02e8e1f096a007c31387110cc201cc01586770091017626283e90211011e6528089008d012e63c805c808f00c46528057194a00c433282db0186343c02382470096012403180830862000432f876f096228a43cf8a7d14f2250c1df843480c7343c024806305b6030c6b0806f0376291c1b08a028097000432f838d00960204041c89b0f3e2182040c0010cbe28a43cf8af500bf16dc2a3807707b6095a025c38d048e199416d80c30096226c07a804e809735840778a1f1452068457a4047994a00c403182db0186000432f8d9f099600ac6b08049093a01bc501402b89960e442db839702fe34dc0508b67099613d4241802b04a603ac02f80f303c500c6041808b0062020c0008df2806300c404185c10e5d00c602380310c1201840958143004613146ca853718da08341a4823917d60e9c3e58a0517de111c70e4031808e) (ReplayFast.packedGroup 6 0x1e4205401980b20024031808300ce008c02d809100ae0b1c21880190062280a051c01914f22dbc50140a180560274035400980120202035c4e100d5027e271806a813b0f6c035409b87be01aa04cc16900d5025e1f0806a8127144c035408f82d601aa042c16300d501d6236806a805313b4035401789ce01aa004c0490122015c0358009023e005a013c431010500660488729000a017c03381bb011e00a46eb8ab0802f09dc00b8095049e02ec0e8834f0031005e0f48027008a174404280470042341c37686ff012604f400b83e105e601cc12685e30cd60b2403a409384ee18042a8834302d619ac012408b8042011c02c808b01b21c0439c406980be0034034406d864601b2032c02300c9024665285c100910236001806280ef14440354073800a0172026c0230099014e19180728093000403b80230646014c006807c8007000c02440138006004a033c00300cd00f6001803c808f000c02340078006001a045c0030b9502260018890810f000c4654083800621ca040c00310c101ee001888280ef000c482407580061ffa039c003118d01c6001881c80cb000c3ed40638006205a030c0030f59017e001878680b7000c3e2405380062032026c0030fd900d6635806a803f1184035401982d20d0200bc13d04ee0132001c001073a000c3118045146a005a001c01f000200d41ce80030cae006201fc4dd00d5007e029803f003e1bdc00b4053800a000432c404980023062022c045001a018a00cc0190091013600c84da8077006431f402d999601aa015c4eb00d5009e08f802a80330064303860d009900862c380708033006401086070c1a31b4013401980b6008413382bb03aa182c00080190479008602d860b002e00842e98021084a0084215863b0bea137430389968043008426683250762019431d8633137227240e18e2512bd00862f886330c0e1834016881b139200ec010807313720324029802f0c1a181c27e8609142e018c303860b0b0e006402340538c0e183402a403b8076193c4e5403b8be218cc039803a8033174400c403b938a0d5c4df402d8be217dc31986070c1600b400b865105121454495403786121252016c1b70c7617d40d784df0c0e18340304029818a0732010c60b002d0066002807d002e329402f4017820a00640108623007617040028029005e010402a8017096e34ec0b7870b0d9a12dc23b40298ba20412010c005000201d200cc001073a006401d8035000a19f401b401b85e21cda00cc02900020e7404185ab00360064116401b802200ec000839d003600d4029807b00ee076404186090a8e00a410685d5116a28141a78d890ba2174c0e88081005a02ec0104081915e063203dc03b006a0014084803680ef00041ce801b02be00a404185ab0459014e1ce80050bce00da01cc0770d3a0b4401c80770d3a0b44029407780f600e4029c15b03a1006e002803b006a00dc00d8001073a151c2d5807700a60f6c12b867280a70044000801b00ee0e742d585470c1213b4084825707c200a4502820d02c2014a014c005005101de1ce843b010204240ff864304b1006e00280770106006c0144077807600d4002803700020e7403b8cea810700ec01a8088807700041ce803b0022175427980b080ff001402a403b800a020c31180110002009c1ce8003006e00ec2d5854700fe01941a281cb0baa174422d4083800200143118003006e006c01340118022013e004806a809313cc15540118c1e00440248005002200d401b80050c1e185c0418011010e013c385861b073a05bc60840878022186c0434089800a00da043c39d0c1e00142e08054809f34ec00b4011809e0044307861b0025004603580110c1e186c02788d911e6232c043890708621864307861b11ca33043c7875b118d021e307861b0b822412042c5fd0111013e19180118c1e185c0238083000a18642fd80591122220c0428057009e22b4019849110e600441bb807d010e198400281b31135021e371869b113500460088476809f183c042800500ae186402780830bf201f4441889100b216ac4308ceb086a08b438281fb041a0ddc43983f7182210c41e986df1136149c27e80868113192c5e9401380262412041c60f0106186430780050096186c0b340838c320014025861b01120c8c04140898c1e1864002804b0c36360a043c16b0fa9021600281b48107067c47240818426042203fc6090165008e1948005065a08fc000807f109a1344011407f847e00a203bc5ab0a8e10d412b8dbd0d1501ae0028ca500c1019e439878700de205a01cc27706820d3c0e840358c460004001839d000a01ac0178039006a2ca402080d100ce0f140304039800a00a43118065005e0004035839d0006123425a86270e161b34098804108ee03441bb80670b5a018401c81a307b631ec06b8bb504ae09a42e08748807f01dc01f80050c460004035800300fe01045948035096a083a03fc4b7041d01de311800500d60004001803f00ee019c06880410a4a018203bc001000600143118de30082188c002806b0002000c1ce803f096e189c3858711182619841bb807700c101ae00286230b12164c03585c700a901de00281a3163a1704742885e807f001401f4063806e018c4564075800600da039c7ef0d2101c62c9804680db000433640238002008a035c0010b2d))) (q (ReplayFast.packedGroup 4 0x540058091000a008a005c00b00910096002809100a9002e0128bcb000a002c007c0810002014a005c045009e16bc0488005003a17440188045000a024402a805d005e10c400782bf01b21bfc3768c5303a607a40058040801f09dc2d7800f0d3a02541b68a7906b2293a00ac01500722102006c07b001a0132014c02b013a1012013c00500ee006200ac0150b560072011c74b00020154017806d0646000c0dd803f058e27ec3128a02803f009c02c401b801a019200ac01d0072210431e8015010a0d74035801b012622ba00dc59b00b5005601c88410ba200e400f801500360b9404283428037007c01c8841043e021400d401f8122007401c8841003e18f458880550072011c0278029008a008c01a8083058e022a01ac1f1010a36dc0284027804e015a014c0ed0039008e01c8023001a0232011c0390046018200ec03910820214014801b0076010c02f809b00d600d400e406b98c6126202fc029010a016c04f86471ad5010e03a8097013d00d6457835c803b043400e86470069007e27b8085003e027c00d8043012e03fa01cc0490072009202dc085005201aa01fc07100de021a018c02100a90066027805900be00240dd80810032018c015807d0122028404e85ad00ae023c04c803f058e17fc03a8ba1056e09ec0e880bf003a) (q (ReplayFast.packedGroup 3 0x244004801900c613f400880030b5a009c0448015002e1b3402780590096174472784770dc21ba41bb86db0d76002c24a8e59008a00cc1848001000e314a00bc00f0012009c0448063003213f402486b70db23964000803d006e012c28680170baa1682008c049001e006427e8011004e022400d805900961eda00dc2090005005600281bb009e0162007c001002a014c00a801b0101002e04e85470b4e0adc015856d00521034122801d16a9000e002800f009e00540058091000a000c031805700ce016400f82c70145000e00a800500da002c001802500e6008c02281f100de012416382510ba20082011c049009e) (ReplayFast.packedGroup 1 0x6528001005a000a000c09100fe001400180010646004a002c00d001e01a40028049001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22668 : (runProg 6 (evenMask 217) (s22668,get4 s22668 0) p22668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h61 h64 h69 h76 h94 h96 h100 h116 h119 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s22668 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5178,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,Z6054,Z899,Z899⟩,Z1963,(R u121 Z2962 121)⟩,⟨⟨Z290,Z5379,Z290,Z290⟩,⟨(R Z1074 u69 69),Z6586,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2180,Z3422⟩,⟨⟨Z476,Z5501,Z476,Z476⟩,(R Z1339 u94 94),Z2408,Z3828⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5802,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u100 Z1740 100),(R u119 Z2657 119),Z4943⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5229 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z916,Z6134,Z916,Z916⟩,(R u71 Z2016 71),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z328 71),(R Z5399 u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z6837 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2233,Z3493⟩,⟨⟨(R u76 Z520 76),(R Z5552 u29 29),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1393,Z2461,(R Z4106 u53 53)⟩,⟨⟨(R u7 Z720 7),Z5845,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1765,(R u119 Z2758 119),Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5319 u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z6274,Z974,Z974⟩,Z2059,(R u127 (R u119 Z3242 119) 127)⟩,⟨⟨(R u71 Z366 71),(R Z5424 u29 29),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1191 32),Z7069,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u76 Z2275 76),Z3651⟩,⟨⟨(R u76 Z585 76),(R Z5579 u29 29),(R u76 Z585 76),(R u76 Z585 76)⟩,(R (R Z1497 u94 94) u125 125),Z2505,Z4330⟩,⟨⟨Z788,(R u61 Z5899 61),Z788,Z788⟩,(R u100 Z1857 100),(R u127 (R u119 Z2853 119) 127),(R Z5084 u53 53)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5338 u29 29),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6370,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u121 Z2115 121),Z3335⟩,⟨⟨(R u65 Z428 65),(R Z5477 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u96 96),Z7639,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2345 u125 125),Z3760⟩,⟨⟨Z632,(R Z5762 u45 45),Z632,Z632⟩,(R u1 Z1672 1),Z2593,Z4666⟩,⟨⟨(R u65 Z853 65),Z5994,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1914,(R (R (R Z2899 u54 54) u55 55) u64 64),Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5185,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,Z6078,Z904,Z904⟩,Z1973,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z294 u69 69),Z5384,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1079,Z6618,Z1079,Z1079⟩,Z2187,Z3428⟩,⟨⟨(R u76 Z480 76),(R Z5532 u29 29),(R u76 Z480 76),(R u76 Z480 76)⟩,(R u28 Z1347 28),(R u127 Z2433 127),Z3858⟩,⟨⟨Z683,(R Z5812 u53 53),Z683,Z683⟩,Z1746,Z2668,Z4960⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5275,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z945,(R u61 Z6151 61),Z945,Z945⟩,(R u119 (R u71 Z2022 71) 119),Z3103⟩,⟨⟨(R u71 Z332 71),(R Z5404 u53 53),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z6919,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2239,Z3521⟩,⟨⟨(R u76 Z526 76),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u76 Z526 76),(R u76 Z526 76)⟩,(R u32 (R u28 Z1399 28) 32),(R (R Z2477 u46 46) u64 64),Z4150⟩,⟨⟨(R u71 Z739 71),Z5854,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1794 100),(R u126 Z2800 126),Z5057⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5323 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,Z6318,Z980,Z980⟩,(R u100 Z2067 100),(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨(R u71 Z370 71),(R Z5460 u53 53),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1200 32),(R Z7225 u116 116),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u76 Z2281 76),Z3696⟩,⟨⟨(R u76 Z594 76),Z5720,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1591,(R u121 Z2541 121),Z4362⟩,⟨⟨Z799,(R u61 Z5939 61),Z799,Z799⟩,(R u100 Z1866 100),(R u119 Z2857 119),Z5092⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5366,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6386,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u121 Z2123 121),Z3353⟩,⟨⟨Z440,(R Z5485 u45 45),Z440,Z440⟩,(R u121 Z1271 121),(R u126 Z2380 126),Z3764⟩,⟨⟨Z641,Z5771,Z641,Z641⟩,(R u65 Z1695 65),(R Z2608 u116 116),Z4722⟩,⟨⟨Z864,Z6014,Z864,Z864⟩,(R Z1922 u69 69),(R u119 Z2914 119),Z5152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5193,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z6094 u116 116),Z908,Z908⟩,Z1977,(R u121 Z3046 121)⟩,⟨⟨(R Z298 u69 69),Z5388,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6678,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2207,Z3449⟩,⟨⟨Z484,(R Z5539 u29 29),Z484,Z484⟩,Z1381,(R u127 Z2439 127),Z3862⟩,⟨⟨(R Z702 u94 94),(R Z5826 u45 45),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u100 Z1752 100),Z2675,(R Z4969 u29 29)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5301,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,Z6174,Z954,Z954⟩,Z2044,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u7 Z339 7),Z5409,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z6941,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z2243,Z3569⟩,⟨⟨Z545,(R Z5569 u29 29),Z545,Z545⟩,(R u28 Z1409 28),Z2489,Z4254⟩,⟨⟨(R u71 Z746 71),(R Z5863 u53 53),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1805,(R u126 Z2809 126),(R Z5074 u29 29)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5330 u29 29),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z987 28),Z6334,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2071,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u1 Z392 1),Z5466,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1220,(R Z7484 u116 116),Z1220,Z1220⟩,(R u100 (R u76 Z2288 76) 100),Z3712⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5736,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R u127 Z1597 127),(R u121 Z2550 121),(R Z4574 u53 53)⟩,⟨⟨(R u1 Z817 1),Z5958,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R u100 Z1870 100) u116 116),(R u127 (R u119 Z2862 119) 127),(R Z5098 u53 53)⟩⟩,⟨⟨⟨Z268,Z5370,Z268,Z268⟩,⟨Z1053,Z6434,Z1053,Z1053⟩,Z2131,Z3373⟩,⟨⟨Z460,Z5491,Z460,Z460⟩,(R u121 Z1279 121),(R u126 Z2388 126),Z3780⟩,⟨⟨(R Z649 u69 69),Z5777,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u65 Z1703 65),Z2613,Z4915⟩,⟨⟨Z882,(R (R u61 Z6023 61) u116 116),Z882,Z882⟩,Z1928,(R u121 Z2949 121),Z5159⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z912,Z6114,Z912,Z912⟩,(R u71 Z2007 71),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z5393 u45 45) u53 53),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1109,(R (R u61 Z6695 61) u116 116),Z1109,Z1109⟩,Z2219,Z3471⟩,⟨⟨Z493,(R Z5544 u29 29),Z493,Z493⟩,(R Z1389 u92 92),(R u127 Z2446 127),Z3868⟩,⟨⟨(R u7 Z707 7),(R Z5835 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1756,Z2684,Z5010⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5313 u29 29),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,(R Z6226 u116 116),Z967,Z967⟩,(R Z2053 u36 36),(R u126 Z3204 126)⟩,⟨⟨(R u71 Z362 71),Z5415,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z6990 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2269,Z3616⟩,⟨⟨(R u76 Z577 76),(R Z5574 u29 29),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1487,Z2501,(R Z4298 u53 53)⟩,⟨⟨Z758,(R u61 Z5879 61),Z758,Z758⟩,(R u100 Z1848 100),(R u126 Z2816 126),(R Z5080 u45 45)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5334 u29 29),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z999,Z6350,Z999,Z999⟩,(R u100 Z2075 100),(R u126 Z3301 126)⟩,⟨⟨(R u65 Z421 65),Z5471,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u96 96),(R Z7520 u116 116),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2336,Z3718⟩,⟨⟨Z626,Z5750,Z626,Z626⟩,(R u32 (R u28 Z1623 28) 32),Z2576,Z4614⟩,⟨⟨(R u65 Z845 65),Z5970,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1903,(R u127 (R u119 Z2869 119) 127),(R (R Z5111 u29 29) u53 53)⟩⟩,⟨⟨⟨Z286,Z5375,Z286,Z286⟩,⟨Z1064,(R u61 Z6515 61),Z1064,Z1064⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3385⟩,⟨⟨(R u76 Z469 76),Z5496,(R u76 Z469 76),(R u76 Z469 76)⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),(R u126 Z2394 126),Z3786⟩,⟨⟨Z653,(R Z5794 u45 45),Z653,Z653⟩,Z1720,(R (R Z2637 u49 49) u59 59),Z4935⟩,⟨⟨Z892,Z6042,Z892,Z892⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z2955 121),(R Z5170 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5180,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z901,(R u61 Z6059 61),Z901,Z901⟩,Z1966,(R u121 Z2963 121)⟩,⟨⟨Z291,Z5380,Z291,Z291⟩,⟨(R Z1075 u69 69),(R Z6594 u116 116),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2183,Z3424⟩,⟨⟨(R u76 Z477 76),(R Z5503 u53 53),(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R Z1340 u92 92) u94 94),Z2428,Z3829⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5804,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u100 Z1741 100),(R u119 Z2658 119),Z4946⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5231 u29 29) u53 53),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z6138,Z917,Z917⟩,(R u71 Z2018 71),Z3071⟩,⟨⟨(R u71 Z329 71),Z5400,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z6879 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2236,Z3498⟩,⟨⟨(R u76 Z522 76),(R Z5557 u29 29),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u32 (R u28 Z1395 28) 32),Z2463,Z4114⟩,⟨⟨(R u7 Z723 7),(R Z5848 u53 53),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1788 u36 36),(R u119 Z2761 119),Z5049⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z975 28),Z6278,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u100 Z2061 100),(R u127 (R u119 Z3245 119) 127)⟩,⟨⟨(R u71 Z367 71),(R Z5425 u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 Z1193 32),Z7075,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u100 Z2276 100),Z3674⟩,⟨⟨(R u76 Z587 76),(R (R Z5582 u29 29) u53 53),(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R Z1498 u94 94) u125 125),Z2506,Z4342⟩,⟨⟨(R u76 Z791 76),(R u61 Z5911 61),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u100 Z1859 100),(R u119 Z2854 119),Z5085⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5363,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1019 u116 116),Z6374,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R u121 Z2117 121),Z3337⟩,⟨⟨(R u65 Z430 65),Z5478,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z7728 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2346 u125 125),Z3761⟩,⟨⟨Z635,(R Z5763 u45 45),Z635,Z635⟩,(R u65 Z1689 65),Z2596,(R Z4694 u53 53)⟩,⟨⟨(R u65 Z854 65),Z5998,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1919 u69 69),(R (R (R Z2900 u54 54) u55 55) u64 64),Z5148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5187 u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z6082,Z905,Z905⟩,Z1974,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z295 u69 69),Z5385,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1082,Z6634,Z1082,Z1082⟩,Z2188,Z3430⟩,⟨⟨(R u76 Z481 76),(R (R Z5534 u29 29) u45 45),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u28 Z1349 28),Z2434,Z3859⟩,⟨⟨Z689,Z5814,Z689,Z689⟩,(R u100 Z1749 100),Z2670,(R Z4962 u53 53)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5283,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z948,Z6154,Z948,Z948⟩,(R u119 (R u71 Z2023 71) 119),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5405,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),Z6925,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2240,Z3530⟩,⟨⟨(R u76 Z529 76),(R (R Z5564 u29 29) u45 45),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u32 (R u28 Z1401 28) 32),(R (R Z2480 u46 46) u64 64),Z4154⟩,⟨⟨(R u71 Z740 71),Z5855,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1796 100),(R u126 Z2803 126),(R Z5065 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5324,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),Z6322,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u100 Z2068 100),(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z386,Z5462,Z386,Z386⟩,⟨Z1209,(R Z7263 u116 116),Z1209,Z1209⟩,(R u100 (R u76 Z2283 76) 100),Z3707⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5723,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u127 Z1592 127),(R u121 Z2542 121),(R Z4414 u29 29)⟩,⟨⟨(R u76 Z802 76),(R u61 Z5943 61),(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R u100 Z1867 100) u116 116),(R u119 Z2858 119),Z5093⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5367,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z6390,Z1023,Z1023⟩,(R u121 Z2125 121),Z3355⟩,⟨⟨Z447,(R Z5486 u45 45),Z447,Z447⟩,(R u121 Z1274 121),(R u126 Z2382 126),Z3775⟩,⟨⟨Z644,Z5772,Z644,Z644⟩,(R u65 Z1698 65),(R Z2610 u116 116),Z4905⟩,⟨⟨Z873,(R u61 Z6015 61),Z873,Z873⟩,(R Z1923 u69 69),Z2920,Z5154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5202,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R (R u61 Z6095 61) u116 116),Z909,Z909⟩,(R u7 Z1981 7),(R u121 Z3047 121)⟩,⟨⟨(R u7 Z304 7),(R Z5390 u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z6682 u116 116),Z1103,Z1103⟩,(R (R Z2210 u41 41) u59 59),Z3452⟩,⟨⟨Z485,(R Z5540 u29 29),Z485,Z485⟩,Z1384,(R u127 Z2441 127),Z3863⟩,⟨⟨(R Z703 u94 94),(R Z5829 u45 45),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u100 Z1753 100),Z2677,(R Z4973 u29 29)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5305,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,Z6178,Z958,Z958⟩,Z2050,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z341 7),Z5410,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z6955,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2245,Z3570⟩,⟨⟨(R u76 Z573 76),(R Z5570 u29 29),(R u76 Z573 76),(R u76 Z573 76)⟩,(R u32 (R u28 Z1412 28) 32),Z2495,(R Z4258 u29 29)⟩,⟨⟨(R u71 Z748 71),(R Z5864 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1817,(R u126 Z2812 126),Z5077⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5331 u29 29),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z988 28),Z6338,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2072,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u1 Z398 1),Z5467,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1221,(R Z7499 u116 116),Z1221,Z1221⟩,Z2326,Z3713⟩,⟨⟨Z599,Z5741,Z599,Z599⟩,(R u127 Z1598 127),(R u121 Z2551 121),Z4582⟩,⟨⟨(R u1 Z823 1),Z5962,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1871,(R u127 (R u119 Z2865 119) 127),Z5100⟩⟩,⟨⟨⟨Z269,Z5371,Z269,Z269⟩,⟨Z1054,Z6474,Z1054,Z1054⟩,Z2136,Z3375⟩,⟨⟨(R Z461 u12 12),Z5492,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u121 Z1280 121),(R u126 Z2390 126),Z3782⟩,⟨⟨(R Z650 u69 69),Z5781,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1704 65),Z2623,Z4916⟩,⟨⟨Z885,Z6030,Z885,Z885⟩,Z1931,(R u121 Z2951 121),Z5162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5218 u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z6118,Z913,Z913⟩,(R u71 Z2010 71),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z321 71),(R Z5395 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z6702 u116 116),Z1114,Z1114⟩,Z2220,Z3472⟩,⟨⟨(R Z514 u12 12),(R (R Z5547 u29 29) u53 53),(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z1390 u92 92),Z2449,Z3875⟩,⟨⟨(R u7 Z710 7),Z5838,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1757,(R u119 Z2748 119),Z5027⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5316,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,Z6234,Z968,Z968⟩,(R Z2055 u36 36),(R u126 Z3205 126)⟩,⟨⟨(R u71 Z363 71),(R Z5420 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z7032 u116 116),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R u100 Z2270 100),Z3619⟩,⟨⟨(R u76 Z579 76),(R Z5575 u29 29),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1490,Z2502,(R Z4299 u53 53)⟩,⟨⟨(R u32 Z774 32),(R u61 Z5887 61),(R u32 Z774 32),(R u32 Z774 32)⟩,(R u100 Z1851 100),(R u126 Z2818 126),Z5081⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5335 u29 29),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1002,Z6354,Z1002,Z1002⟩,Z2076,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z422 65),(R Z5473 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1230 u96 96),(R Z7562 u116 116),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2339,Z3719⟩,⟨⟨Z628,Z5755,Z628,Z628⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z2581 u49 49) u54 54) u58 58),Z4650⟩,⟨⟨(R u65 Z847 65),Z5974,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1905,(R u119 Z2874 119),(R Z5113 u29 29)⟩⟩,⟨⟨⟨Z287,Z5376,Z287,Z287⟩,⟨Z1067,Z6518,Z1067,Z1067⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3386⟩,⟨⟨(R u76 Z470 76),Z5497,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1322,Z2396,Z3789⟩,⟨⟨Z654,Z5796,Z654,Z654⟩,Z1729,(R (R (R Z2639 u49 49) u55 55) u59 59),Z4937⟩,⟨⟨Z894,(R u61 Z6043 61),Z894,Z894⟩,Z1951,(R u121 Z2956 121),Z5172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5181,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z6066,Z902,Z902⟩,Z1971,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z292,(R Z5382 u45 45),Z292,Z292⟩,⟨Z1076,Z6606,Z1076,Z1076⟩,Z2185,Z3425⟩,⟨⟨(R u76 Z478 76),(R Z5504 u53 53),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1341,(R u127 Z2430 127),Z3830⟩,⟨⟨Z679,Z5805,Z679,Z679⟩,Z1743,(R Z2663 u116 116),(R Z4948 u53 53)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5233 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z6146,Z926,Z926⟩,(R u119 (R u71 Z2019 71) 119),(R u28 Z3091 28)⟩,⟨⟨(R u71 Z330 71),Z5401,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z6888,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2237,Z3505⟩,⟨⟨(R u76 Z523 76),(R (R Z5559 u29 29) u45 45),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u28 Z1396 28),Z2472,Z4126⟩,⟨⟨(R u71 Z733 71),Z5850,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1792 100),Z2764,(R Z5052 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z978 28),Z6294,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u100 Z2062 100),(R u127 (R u119 Z3246 119) 127)⟩,⟨⟨(R u71 Z368 71),(R (R Z5427 u29 29) u53 53),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,Z7077,Z1195,Z1195⟩,(R u100 (R u76 Z2277 76) 100),Z3675⟩,⟨⟨(R u76 Z590 76),(R Z5584 u29 29),(R u76 Z590 76),(R u76 Z590 76)⟩,(R Z1499 u125 125),(R u121 Z2535 121),Z4346⟩,⟨⟨(R u76 Z795 76),(R u61 Z5919 61),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u100 Z1862 100),(R u119 Z2855 119),Z5086⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z5364,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6378,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u121 Z2119 121),Z3351⟩,⟨⟨(R u65 Z431 65),Z5479,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1268 121),(R Z2347 u125 125),Z3762⟩,⟨⟨Z637,(R Z5766 u45 45),Z637,Z637⟩,(R u65 Z1692 65),Z2605,Z4702⟩,⟨⟨(R u65 Z856 65),Z6002,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1920 u69 69),(R (R Z2904 u54 54) u64 64),Z5150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5188 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,(R u61 Z6083 61),Z906,Z906⟩,Z1975,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z296 u69 69),(R Z5386 u53 53),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1088,Z6654,Z1088,Z1088⟩,Z2189,Z3441⟩,⟨⟨(R u76 Z482 76),(R Z5536 u29 29),(R u76 Z482 76),(R u76 Z482 76)⟩,Z1358,(R u127 Z2435 127),Z3860⟩,⟨⟨(R Z699 u94 94),(R Z5821 u45 45),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u100 Z1750 100),Z2671,Z4963⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5290 u45 45),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z950,Z6158,Z950,Z950⟩,Z2030,(R Z3120 u92 92)⟩,⟨⟨(R u7 Z335 7),Z5406,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z6933,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2241,Z3534⟩,⟨⟨Z531,(R Z5566 u29 29),Z531,Z531⟩,(R u32 (R u28 Z1405 28) 32),Z2482,Z4162⟩,⟨⟨(R u71 Z742 71),(R Z5858 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1797 100),(R u126 Z2806 126),Z5071⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5325,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z985 28),Z6330,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u100 Z2069 100),(R u127 Z3256 127)⟩,⟨⟨Z387,Z5464,Z387,Z387⟩,⟨Z1212,Z7294,Z1212,Z1212⟩,(R u100 (R u76 Z2286 76) 100),Z3708⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5730 u45 45),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R u127 Z1594 127),(R u121 Z2547 121),Z4562⟩,⟨⟨(R Z808 u96 96),(R (R u61 Z5947 61) u116 116),(R Z808 u96 96),(R Z808 u96 96)⟩,(R (R u100 Z1868 100) u116 116),(R u127 (R u119 Z2859 119) 127),Z5096⟩⟩,⟨⟨⟨Z247,Z5368,Z247,Z247⟩,⟨(R Z1046 u53 53),(R Z6394 u116 116),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u121 Z2126 121),Z3357⟩,⟨⟨Z450,Z5488,Z450,Z450⟩,(R u121 Z1276 121),(R u126 Z2384 126),Z3776⟩,⟨⟨(R Z646 u69 69),Z5774,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1700 65),Z2611,Z4906⟩,⟨⟨Z877,Z6018,Z877,Z877⟩,Z1924,Z2924,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5204 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,Z6110,Z910,Z910⟩,(R u7 Z1984 7),(R u121 Z3048 121)⟩,⟨⟨(R u7 Z317 7),(R Z5391 u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z6690,Z1105,Z1105⟩,(R (R Z2212 u41 41) u59 59),Z3454⟩,⟨⟨Z486,(R Z5542 u29 29),Z486,Z486⟩,Z1386,(R u127 Z2443 127),Z3864⟩,⟨⟨(R Z704 u94 94),(R Z5830 u45 45),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u100 Z1754 100),Z2679,(R (R Z4975 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5308 u53 53),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z964,(R u61 Z6183 61),Z964,Z964⟩,(R Z2051 u36 36),(R u126 Z3201 126)⟩,⟨⟨(R u7 Z343 7),(R Z5412 u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z6978,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2248,Z3613⟩,⟨⟨(R u76 Z574 76),(R Z5572 u29 29),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1484,Z2498,Z4286⟩,⟨⟨(R u71 Z749 71),Z5866,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z1845 100),(R u126 Z2813 126),Z5078⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5332 u29 29) u45 45),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u28 Z990 28),(R Z6342 u116 116),(R u28 Z990 28),(R u28 Z990 28)⟩,(R u100 Z2073 100),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u65 Z415 65),(R Z5469 u53 53),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,Z7508,Z1224,Z1224⟩,Z2330,Z3715⟩,⟨⟨(R Z620 u29 29),Z5745,(R Z620 u29 29),(R Z620 u29 29)⟩,(R Z1600 u96 96),Z2556,Z4594⟩,⟨⟨(R u65 Z840 65),(R u61 Z5963 61),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1899,(R u127 (R u119 Z2866 119) 127),(R Z5109 u29 29)⟩⟩,⟨⟨⟨Z270,Z5373,Z270,Z270⟩,⟨Z1056,Z6478,Z1056,Z1056⟩,Z2151,Z3382⟩,⟨⟨(R Z464 u12 12),Z5494,(R Z464 u12 12),(R Z464 u12 12)⟩,Z1282,(R u126 Z2391 126),Z3783⟩,⟨⟨(R Z651 u69 69),(R Z5784 u53 53),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1706,(R (R (R Z2634 u49 49) u55 55) u59 59),Z4918⟩,⟨⟨Z887,Z6034,Z887,Z887⟩,Z1937,(R u121 Z2952 121),Z5163⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5220,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z914,Z6122,Z914,Z914⟩,(R u71 Z2012 71),(R u121 Z3058 121)⟩,⟨⟨(R u71 Z322 71),Z5397,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),Z6807,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2224,Z3488⟩,⟨⟨(R Z515 u12 12),(R Z5548 u29 29),(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z1391 u92 92),Z2454,Z3881⟩,⟨⟨(R u7 Z716 7),Z5840,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1758,(R u119 Z2749 119),Z5040⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5317,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z6238,Z969,Z969⟩,(R u100 Z2057 100),(R u126 Z3207 126)⟩,⟨⟨(R u71 Z364 71),(R Z5421 u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z7055,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R u76 Z2272 76),Z3620⟩,⟨⟨(R u76 Z581 76),(R (R Z5577 u29 29) u53 53),(R u76 Z581 76),(R u76 Z581 76)⟩,(R (R Z1495 u94 94) u125 125),Z2503,Z4306⟩,⟨⟨(R Z780 u12 12),(R u61 Z5891 61),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u100 Z1853 100),Z2821,Z5082⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5336 u29 29) u53 53),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1008,(R u61 Z6359 61),Z1008,Z1008⟩,Z2080,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z424 65),Z5474,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u96 96),(R Z7586 u116 116),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2342 u125 125),Z3756⟩,⟨⟨Z629,Z5758,Z629,Z629⟩,Z1659,(R (R (R Z2582 u49 49) u54 54) u58 58),Z4654⟩,⟨⟨(R u65 Z849 65),Z5978,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1908,Z2878,Z5142⟩⟩,⟨⟨⟨Z288,Z5377,Z288,Z288⟩,⟨(R Z1070 u69 69),(R u61 Z6519 61),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R Z2162 u46 46) u58 58),Z3413⟩,⟨⟨Z472,(R Z5499 u53 53),Z472,Z472⟩,(R (R Z1336 u92 92) u94 94),Z2401,Z3823⟩,⟨⟨Z657,Z5799,Z657,Z657⟩,Z1732,(R u119 Z2651 119),Z4941⟩,⟨⟨Z895,Z6046,Z895,Z895⟩,Z1954,(R u121 Z2957 121),Z5173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5184,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z903,Z6070,Z903,Z903⟩,Z1972,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z293,Z5383,Z293,Z293⟩,⟨Z1077,Z6610,Z1077,Z1077⟩,Z2186,Z3427⟩,⟨⟨(R u76 Z479 76),Z5506,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u28 Z1346 28),Z2432,Z3854⟩,⟨⟨Z680,Z5809,Z680,Z680⟩,Z1744,Z2667,Z4950⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5266,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,Z6150,Z938,Z938⟩,(R u71 Z2021 71),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z331 71),Z5403,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z6894,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2238,Z3517⟩,⟨⟨(R u76 Z525 76),(R (R Z5560 u29 29) u45 45),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u28 Z1398 28),(R (R Z2475 u46 46) u64 64),Z4130⟩,⟨⟨(R u71 Z736 71),(R Z5853 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1793 100),(R Z2770 u125 125),Z5054⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5322,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z979 28),(R u61 Z6307 61),(R u28 Z979 28),(R u28 Z979 28)⟩,Z2064,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z369 71),(R Z5429 u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1197 32),Z7079,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u100 Z2279 100),Z3691⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5715,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,Z1553,(R u121 Z2538 121),(R Z4354 u53 53)⟩,⟨⟨(R u76 Z797 76),(R u61 Z5923 61),(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R u100 Z1865 100) u116 116),(R u127 (R u119 Z2856 119) 127),(R Z5088 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5365 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6382,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u121 Z2121 121),Z3352⟩,⟨⟨Z436,(R (R Z5484 u45 45) u53 53),Z436,Z436⟩,(R u121 Z1270 121),(R u126 Z2377 126),Z3763⟩,⟨⟨Z638,Z5768,Z638,Z638⟩,(R u65 Z1694 65),(R Z2607 u116 116),(R Z4714 u53 53)⟩,⟨⟨Z859,Z6010,Z859,Z859⟩,(R Z1921 u69 69),(R u119 Z2913 119),Z5151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5190,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z6090,Z907,Z907⟩,Z1976,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z297 u69 69),Z5387,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6674,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2198,Z3443⟩,⟨⟨Z483,(R (R Z5538 u29 29) u53 53),Z483,Z483⟩,Z1379,(R u127 Z2437 127),Z3861⟩,⟨⟨(R Z701 u94 94),(R Z5823 u45 45),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u100 Z1751 100),Z2673,Z4964⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5298,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z952,(R u61 Z6159 61),Z952,Z952⟩,Z2038,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u7 Z338 7),(R Z5408 u53 53),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z6939,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2242,Z3568⟩,⟨⟨Z535,(R (R Z5568 u29 29) u53 53),Z535,Z535⟩,(R u32 (R u28 Z1407 28) 32),Z2488,Z4182⟩,⟨⟨(R u71 Z745 71),Z5860,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1799 100),(R u126 Z2807 126),Z5073⟩⟩,⟨⟨⟨Z141,(R Z5329 u29 29),Z141,Z141⟩,⟨Z986,(R u61 Z6331 61),Z986,Z986⟩,Z2070,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨(R u1 Z389 1),(R Z5465 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1215,Z7300,Z1215,Z1215⟩,(R u76 Z2287 76),Z3710⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5733,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u127 Z1595 127),(R u121 Z2548 121),Z4566⟩,⟨⟨Z811,Z5954,Z811,Z811⟩,(R (R u100 Z1869 100) u116 116),(R u127 (R u119 Z2860 119) 127),Z5097⟩⟩,⟨⟨⟨Z267,(R Z5369 u53 53),Z267,Z267⟩,⟨Z1051,Z6430,Z1051,Z1051⟩,(R u121 Z2128 121),Z3359⟩,⟨⟨Z459,(R Z5490 u53 53),Z459,Z459⟩,(R u121 Z1277 121),(R u126 Z2386 126),Z3778⟩,⟨⟨(R Z647 u69 69),Z5776,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u65 Z1701 65),(R Z2612 u116 116),Z4912⟩,⟨⟨Z879,(R Z6022 u116 116),Z879,Z879⟩,Z1925,(R Z2930 u116 116),Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,(R u61 Z6111 61),Z911,Z911⟩,(R u7 Z1986 7),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z319 71),(R Z5392 u45 45),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R Z6694 u116 116),Z1108,Z1108⟩,(R (R Z2213 u41 41) u59 59),Z3458⟩,⟨⟨Z491,(R (R Z5543 u29 29) u45 45),Z491,Z491⟩,(R Z1388 u92 92),(R u127 Z2444 127),Z3866⟩,⟨⟨Z705,(R (R Z5833 u45 45) u53 53),Z705,Z705⟩,Z1755,Z2681,(R Z4977 u29 29)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5310,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z966,Z6214,Z966,Z966⟩,(R Z2052 u36 36),(R u126 Z3202 126)⟩,⟨⟨(R u71 Z361 71),(R Z5413 u53 53),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6988,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z2254,Z3615⟩,⟨⟨(R u76 Z576 76),(R (R Z5573 u29 29) u53 53),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1485,Z2500,(R Z4297 u53 53)⟩,⟨⟨(R u71 Z751 71),(R Z5869 u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z1846 100),(R u126 Z2815 126),Z5079⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5333 u29 29),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z997,(R (R u61 Z6343 61) u116 116),Z997,Z997⟩,(R u100 Z2074 100),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u65 Z418 65),Z5470,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1227,Z7518,Z1227,Z1227⟩,Z2334,Z3716⟩,⟨⟨(R Z621 u45 45),(R Z5748 u53 53),(R Z621 u45 45),(R Z621 u45 45)⟩,(R u32 (R u28 Z1612 28) 32),Z2560,Z4598⟩,⟨⟨(R u65 Z843 65),Z5966,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1902,(R u127 (R u119 Z2868 119) 127),(R Z5110 u29 29)⟩⟩,⟨⟨⟨Z284,(R Z5374 u45 45),Z284,Z284⟩,⟨Z1058,Z6514,Z1058,Z1058⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3384⟩,⟨⟨(R u76 Z467 76),(R Z5495 u53 53),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u28 Z1302 28),(R u126 Z2393 126),Z3784⟩,⟨⟨Z652,Z5786,Z652,Z652⟩,Z1712,(R (R (R Z2635 u49 49) u55 55) u59 59),Z4919⟩,⟨⟨Z891,Z6038,Z891,Z891⟩,(R (R Z1945 u46 46) u54 54),(R u121 Z2953 121),(R Z5166 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5227 u29 29) u45 45),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R u61 Z6127 61),Z915,Z915⟩,(R u119 (R u71 Z2013 71) 119),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z327 71),Z5398,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R Z6816 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2230,Z3489⟩,⟨⟨(R Z517 u12 12),(R Z5549 u29 29),(R Z517 u12 12),(R Z517 u12 12)⟩,(R Z1392 u92 92),Z2459,Z4062⟩,⟨⟨(R u7 Z719 7),Z5841,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1763,(R u119 Z2757 119),Z5042⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,Z6262,Z970,Z970⟩,Z2058,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z5423 u29 29) u45 45),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z7061,Z1182,Z1182⟩,(R u100 Z2273 100),Z3642⟩,⟨⟨(R u76 Z583 76),(R Z5578 u29 29),(R u76 Z583 76),(R u76 Z583 76)⟩,(R (R Z1496 u94 94) u125 125),Z2504,(R Z4314 u29 29)⟩,⟨⟨(R u76 Z785 76),(R u61 Z5895 61),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u100 Z1855 100),(R u119 Z2852 119),Z5083⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5337 u29 29),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1017 u92 92),Z6366,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u121 Z2112 121),Z3319⟩,⟨⟨(R u65 Z427 65),Z5475,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u96 96),(R Z7603 u116 116),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2344 u125 125),Z3759⟩,⟨⟨Z631,Z5759,Z631,Z631⟩,(R u1 Z1663 1),(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z4658 u53 53)⟩,⟨⟨(R u65 Z851 65),Z5982,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1911,Z2897,Z5145⟩⟩,⟨⟨⟨Z289,(R Z5378 u53 53),Z289,Z289⟩,⟨(R Z1072 u69 69),(R (R u61 Z6527 61) u116 116),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2171,Z3417⟩,⟨⟨Z473,Z5500,Z473,Z473⟩,(R (R Z1337 u92 92) u94 94),Z2406,Z3827⟩,⟨⟨Z663,Z5800,Z663,Z663⟩,(R u100 Z1739 100),(R u119 Z2652 119),Z4942⟩,⟨⟨Z897,Z6050,Z897,Z897⟩,Z1957,(R u121 Z2961 121),Z5176⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22668 ok22668)
