import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36362 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 8781559994178788212768) (lf 155653)) (node (lf 10994520700901422022666) (lf 136347495497752) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 129207314768067) (lf 7084387493895012302902) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040039) (lf 7674593206973476683784) (lf 2040039) (lf 2040039))) (node (node (lf 352267) (lf 774704907143184412) (lf 7453277332776530870314) (lf 352267)) (node (lf 12282388643) (lf 1116978477548699676) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 8412634137495366893632) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7674566187574735667212) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 100064887046198) (lf 8781623064364780814404) (lf 1237015)) (node (lf 1414164371814563866) (lf 15301640264) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1777753) (lf 1035940071327137868) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 882796796362391590) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 1117012563684425818) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 1116987273641525292) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913148743045081579550) (lf 1103500667370799146) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 7674728322658879438870) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335431) (lf 3260783) (lf 7231952429390097743908) (lf 1335431)) (node (lf 8633913990596238000266) (lf 10469408796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301387) (lf 918834385984782390) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071986469458690218) (lf 7969822176946659196936) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 95118293049477) (lf 12886007872) (lf 8781559999676346351658) (lf 95118293049477)) (node (lf 65424633159703) (lf 128654404042796) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 8634058116775067467840) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 7969786150348663422988) (lf 8121147479) (lf 8121147479))) (node (node (lf 31338296188951) (lf 105562445185088) (lf 31338296188951) (lf 31338296188951)) (node (lf 1432179870104207390) (lf 128657088397396) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 66526426865689) (lf 9150611997831264501844) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 936856484565352516) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919787536) (lf 1117021359777448042) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026932878448541828) (lf 981879283209945132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913040483) (lf 666609719791681544) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 6789149501329412243482) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 8191264186018032074788) (lf 10000343173)) (node (lf 130303739076749) (lf 85766739230748) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 9150611981338590085174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 201218077835342) (lf 8191264170624869285896) (lf 201218077835342) (lf 201218077835342))) (node (node (lf 1695919) (lf 15301959780) (lf 8191264192615101841456) (lf 1695919)) (node (lf 135802505322663) (lf 12214403126) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 1026932871938015304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264353848) (lf 8781559983183671934988) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 85232590831888008332066826) (lf 125353654517832) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 16643981408) (lf 35738356162593) (lf 35738356162593)) (node (lf 1558297154224275482) (lf 9150621008329054142554) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440925) (lf 8191048005539336503318) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 14630469656) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 963875879145439284) (lf 118211393151171) (lf 118211393151171)) (node (lf 195719848542244) (lf 6051207670890045292552) (lf 195719848542244) (lf 195719848542244)) (node (lf 3195211) (lf 6789140497428692369440) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 100064886702104) (lf 7305766428382346068006) (lf 1237127)) (node (lf 1450033) (lf 8412580074508629049372) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 963872581281824826) (lf 13893198023) (lf 13893198023)) (node (lf 1958125) (lf 891794099475628044) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 7969903268128231079992) (lf 12013707411)) (node (lf 35737953542169) (lf 136351925076026) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415303) (lf 125351037239368) (lf 135804250415303) (lf 135804250415303)) (node (lf 15973728446) (lf 828747003764080666) (lf 15973728446) (lf 15973728446))) (node (node (lf 88521223397525) (lf 116557561462868) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 7822257251347178405932) (lf 5033730115) (lf 5033730115)) (node (lf 999919527894007962) (lf 1103492968776024076) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 7231871356900223533078) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 100060390408216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1117004865827602484) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007335) (lf 7231844327605877866504) (lf 15504007335) (lf 15504007335)) (node (lf 3473749) (lf 7453313356075991760928) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 7231871364596804927524) (lf 155659)) (node (lf 10994736881380117200906) (lf 1035944469373550616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634058123378647646346) (lf 7896071254737473241142) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076604459) (lf 7453250292487068925960) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 963856091493089308) (lf 7969822195638356869162) (lf 1400971)) (node (lf 837769598262853778) (lf 9150638988642703196188) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839151171) (lf 8043735284817523802176) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 7969732107153134878732) (lf 2023651) (lf 2023651))) (node (node (lf 47832447049751) (lf 918836587893719098) (lf 7969930299621600002122) (lf 47832447049751)) (node (lf 105015911211163) (lf 116561923440716) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106603545) (lf 9150621000632472748108) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 972870987933220906) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 126450683084811) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 8412634126500250615852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038159) (lf 1103492971728814136) (lf 14967038159) (lf 14967038159)) (node (lf 3506485) (lf 7674755344256643710998) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3482023) (lf 7969822192339821985828) (lf 1597579)) (node (lf 26941055131661) (lf 116558702215196) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 954863183003811894) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941739) (lf 7305793433487435923464) (lf 1941739) (lf 1941739))) (node (node (lf 918820095354028164) (lf 13691347020) (lf 7969822198936891752496) (lf 918820095354028164)) (node (lf 101717107957927) (lf 589876) (lf 101717107957927) (lf 101717107957927)) (node (lf 186922681647172) (lf 1053947873035288640) (lf 186922681647172) (lf 186922681647172)) (node (lf 7986667575) (lf 7674674273965792755724) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846103) (lf 1035933474257109003) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575611) (lf 125358687682646) (lf 12953575611) (lf 12953575611)) (node (lf 66526426767385) (lf 981902372954128470) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277079) (lf 936857584076980294) (lf 3277079) (lf 3277079))) (node (node (lf 12886220956) (lf 1026906483658555416) (lf 12886220956) (lf 12886220956)) (node (lf 1630279) (lf 9150611975841031946284) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 675621317093015560) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7453277323980437848090) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 6789167522324991524902) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1026906483658752028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 8412580091001303466042) (lf 6376005711) (lf 6376005711)) (node (lf 1958123) (lf 8191327221019652587528) (lf 1958123) (lf 1958123))) (node (node (lf 3288473613) (lf 16644104312) (lf 7453340390867895566392) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775721031) (lf 963886874261880904) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521802424) (lf 747680011448008726) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120407060603027) (lf 954875280517398604) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362477601) (lf 864785690750517292) (lf 4362477601) (lf 4362477601)) (node (lf 122610379350219) (lf 1117018059967332448) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211553) (lf 7305631311597431685142) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 15704342552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 1035933474257109044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369789605) (lf 7305586267904576503816) (lf 15369789605) (lf 15369789605)) (node (lf 3342667) (lf 7453223284083444187168) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852274697) (lf 112159246352408) (lf 7453367402570055188518) (lf 40133852274697)) (node (lf 1369129474381414416) (lf 85768350007324) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040714439) (lf 954868679756546112) (lf 16040714439) (lf 16040714439)) (node (lf 16040730801) (lf 999880490532716556) (lf 16040730801) (lf 16040730801))) (node (node (lf 14161207443) (lf 9060483124) (lf 8781623057767711047736) (lf 14161207443)) (node (lf 11511308769138242387992) (lf 117660629778496) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 122609976631447) (lf 1035953265466703944) (lf 122609976631447) (lf 122609976631447)) (node (lf 794689) (lf 936833394821169178) (lf 794689) (lf 794689))) (node (node (lf 121506572230797) (lf 1053958870366240852) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 7896071249239915102252) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 1103489670912180246) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 7453250300183650320406) (lf 3309867) (lf 3309867))) (node (node (lf 1324114368157466630) (lf 105557948629016) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829979623499) (lf 117654187327540) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 7969714090555602108424) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 8781478929385495396384) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 7453250307880231714852) (lf 548899)) (node (lf 102815948431523) (lf 1117012562409111576) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 8486367065097252634678) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630361895557480490) (lf 7305703361494888349704) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42334217707533) (lf 1116978478823964700) (lf 7453367404769078444074) (lf 42334217707533)) (node (lf 169328347856932) (lf 105564659515436) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916739) (lf 8634031095177303195712) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 8191102043237306908684) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 1026922978950807610) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155389082) (lf 125358016593996) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882121) (lf 9150548947436481200212) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 891813891221798968) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 136348770959456) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 8043735273822407524396) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338129) (lf 1103492972534120516) (lf 6510338129) (lf 6510338129)) (node (lf 3277113) (lf 7969930271034297679894) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7453367401470543560740) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 125354795368476) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 8412679167994082541622) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 8781532959386884407304) (lf 1941733) (lf 1941733))) (node (node (lf 253969) (lf 14228217940) (lf 7453367408067613327408) (lf 253969)) (node (lf 135802505339063) (lf 14630469684) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330785941) (lf 9150611986836148224064) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 7453367388276404027404) (lf 16712130743) (lf 16712130743))) (node (node (lf 48932092846089) (lf 112159514787912) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015911309487) (lf 14630518874) (lf 105015911309487) (lf 105015911309487)) (node (lf 14564376788) (lf 1053959967663194198) (lf 14564376788) (lf 14564376788)) (node (lf 3522841) (lf 972888580119265354) (lf 3522841) (lf 3522841))) (node (node (lf 2617548835) (lf 426008) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1026920777309929524) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 828743704423890952) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 7305793443383040573466) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 119856096296967) (lf 7010591501604692099110) (lf 13221798021)) (node (lf 12819243183) (lf 8633895967397272535068) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 102261024423994) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 720657313635237900) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 918828891312324652) (lf 7674728341350577111096) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 128655075131446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 1117009263874179144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16376496348) (lf 882788000269369366) (lf 16376496348) (lf 16376496348))) (node (node (lf 981870491076804746) (lf 1035940071326973963) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115288670369) (lf 1053936877918650412) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245066955) (lf 9150621013826612281444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 8191075027137100775446) (lf 3195173) (lf 3195173))) (node (node (lf 10773348923200854310916) (lf 100059182432280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 116553870278708) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 8191029983444245594120) (lf 15369543845) (lf 15369543845)) (node (lf 3539277) (lf 6789149504627947126816) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9740205143287027277830) (lf 119856096296984) (lf 7674737338654227218470) (lf 9740205143287027277830)) (node (lf 12953460911) (lf 7896161312436369653788) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412365) (lf 1026926274868215872) (lf 53331750412365) (lf 53331750412365)) (node (lf 1712305) (lf 7453160222693544607756) (lf 1712305) (lf 1712305))) (node (node (lf 117108525670547) (lf 837769595577647158) (lf 7969885257028256448574) (lf 117108525670547)) (node (lf 136352328261814) (lf 126456722931776) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804653068439) (lf 1117021358502264904) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 882793497827508256) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 117656804655190) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 8486367059599694495788) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 1103492970118201376) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7305739397988488773654) (lf 3457325) (lf 3457325))) (node (node (lf 819750800901554310) (lf 1026926274868150296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 125351037239348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 127008828350631) (lf 7305649318299359805448) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 7969876233336327274528) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 7231916400593078714404) (lf 1204357)) (node (lf 129205167022243) (lf 1053967664244621336) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104460) (lf 954863182198407222) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962027) (lf 7231952413996934955016) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 80999653353768227677749252) (lf 12214919222) (lf 7969885246033140170794) (lf 80999653353768227677749252)) (node (lf 34638441930775) (lf 119858310889516) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 8634040102376557953088) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 7674611223571009454092) (lf 2007269) (lf 2007269))) (node (node (lf 117657878806662) (lf 105562176553024) (lf 117657878806662) (lf 117657878806662)) (node (lf 35738356244535) (lf 119860995244116) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769429) (lf 1035944469373648980) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 909831588266197054) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 1117018061242564708) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 8634031084182186917932) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 1103500669249847366) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 6272613645666841002010) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 7674737337554715590692) (lf 4630585349)) (node (lf 95119232770189) (lf 774704904257503260) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1026920777310273590) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 8191246156226359771144) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 14630871130) (lf 7674737344151785357360) (lf 1433739)) (node (lf 105015642841255) (lf 15704342580) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 954875276826345544) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 7969885229540465754124) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 117657073008712) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299327662) (lf 136354072559706) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16644776148) (lf 1026940568519573594) (lf 16644776148) (lf 16644776148)) (node (lf 3277083) (lf 999917874464931928) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 589848) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1116994970222805044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442787) (lf 909808497716707336) (lf 15772442787) (lf 15772442787)) (node (lf 3408201) (lf 7674755346455666966554) (lf 3408201) (lf 3408201)))) (node (node (node (lf 188423) (lf 1105944) (lf 7674674288259443916838) (lf 188423)) (node (lf 16040452267) (lf 7896044218846057807900) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 8633995063081749282874) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 792714907673296908) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 94567328907308) (lf 7674737348549831868472) (lf 1204243)) (node (lf 66524279136309) (lf 117660227125306) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 1117010363385823304) (lf 119311441748167) (lf 119311441748167)) (node (lf 16040845503) (lf 720660612706992154) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888236557) (lf 963886877550231636) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194036617376) (lf 819749696624312364) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 999920078253867210) (lf 1103492968507588616) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227943) (lf 7305649325995941199894) (lf 3227943) (lf 3227943))) (node (node (lf 94569074278532) (lf 6442876952) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 125351037042740) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012121219142) (lf 6051252706886319079432) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 7674611234566125731872) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122438) (lf 128652189450264) (lf 8191264187117543702566) (lf 1122438)) (node (lf 3691421747) (lf 8486484144393913319452) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502292496) (lf 7822338327135587500096) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 7453178237092054122508) (lf 811091) (lf 811091))) (node (node (lf 116558702747794) (lf 954863185621057590) (lf 7674737355146901635140) (lf 116558702747794)) (node (lf 1531963) (lf 14227767368) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 9150548943038434689100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 972865490375082016) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 1026940571136852058) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 954857684640268332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690001951) (lf 1103500666968145956) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244337) (lf 8191183113528157863958) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707295297670) (lf 116553870278680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 1053967664244621364) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805189808295) (lf 6789149491433807593480) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 7969885240535582031904) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 7969930276531855818784) (lf 286725)) (node (lf 10994736873683535806474) (lf 1117004865827602456) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8043708269824413548682) (lf 837769592691966006) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040037) (lf 7969741112153366380552) (lf 2040037) (lf 2040037))) (node (node (lf 614411) (lf 819740903416971292) (lf 7674638261661448142890) (lf 614411)) (node (lf 12282388627) (lf 8634103132980131954716) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8633995066380284166208) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 6789140486433576091660) (lf 2007267) (lf 2007267))) (node (node (lf 30238650343447) (lf 1035927978913873974) (lf 7969903275824812474438) (lf 30238650343447)) (node (lf 1414162721943142426) (lf 15435874376) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287348821) (lf 1053954470105055308) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 909818394126663718) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 125353386082400) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 7822338316140471222316) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099727) (lf 1103492971191943216) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391797) (lf 7969876227838769135638) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3285391) (lf 7305739405685070168100) (lf 1597575)) (node (lf 8633913991695749628042) (lf 100066027552796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082829) (lf 8412634131997808754742) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458493610) (lf 8781478916191355863048) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112711552835717) (lf 12886040640) (lf 7231952435987167510576) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 136350985551916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369477) (lf 9150566950839874437184) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 7231952416195958210572) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 1026926277217255488) (lf 48930482233367) (lf 48930482233367)) (node (lf 1432179320012849182) (lf 136353669906516) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 66526963769417) (lf 8634112170965712289876) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 972885281584382020) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972785569808) (lf 10469212184) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1026937276495052932) (lf 9150566939844758159404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181475939) (lf 5903588682303826657288) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 7453232287984164061210) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 8781559996377811468324) (lf 11074084997)) (node (lf 792728653582860428) (lf 954848888547082268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 9150639002936354357302) (lf 1695823) (lf 1695823)) (node (lf 201218077802574) (lf 8781559980984648679432) (lf 201218077802574) (lf 201218077802574))) (node (node (lf 113261375733894) (lf 15436144742) (lf 8781560002974881234992) (lf 113261375733894)) (node (lf 135802505322647) (lf 112162400469046) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002017000365523092) (lf 1035940071326974024) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130777) (lf 7969930265536739541004) (lf 16712130777) (lf 16712130777))) (node (node (lf 85232590957989897477251082) (lf 126450682888203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592305) (lf 136354743648356) (lf 4362592305) (lf 4362592305)) (node (lf 1558297154224209946) (lf 9150639022727563657306) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 6051252714582900473878) (lf 3490077) (lf 3490077))) (node (node (lf 15235080355) (lf 786456) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 981890277923356724) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 6789077433839769534472) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 7010501426313609642016) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 102263909990424) (lf 7453340380972290916390) (lf 1368199)) (node (lf 1369129474381414416) (lf 8486367050803601473564) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14966972619) (lf 1053944574500405306) (lf 14966972619) (lf 14966972619)) (node (lf 16040960177) (lf 909808497985142796) (lf 16040960177) (lf 16040960177))) (node (node (lf 14161191059) (lf 100064886702132) (lf 8191264197013148352568) (lf 14161191059)) (node (lf 66524816023605) (lf 12885491776) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441649815) (lf 126450683084872) (lf 119311441649815) (lf 119311441649815)) (node (lf 135255903944894) (lf 882790199292624922) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 121506840682651) (lf 1026937272601968724) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570601027) (lf 864785691287486508) (lf 5570601027) (lf 5570601027)) (node (lf 14832853205) (lf 134703328952388) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 7305658333195195957270) (lf 3195179) (lf 3195179))) (node (node (lf 125355869642884) (lf 100062001020952) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852041) (lf 963886874261880884) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 7305631303900850290696) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 7674674284960909033504) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 7453232293481722200100) (lf 286731)) (node (lf 96218878664867) (lf 1117009263874179096) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058124478159274122) (lf 8043645207327418089526) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098570) (lf 7969759126551875895304) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1663115) (lf 981870490002604060) (lf 8191183124523274141738) (lf 1663115)) (node (lf 1387139475112869924) (lf 11543150636) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6107586579) (lf 954868680561950784) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 6789149493632830849036) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 954865384912748602) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 117661435084876) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348809) (lf 9150639015030982262860) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 882802293920530480) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 128651921014880) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 8633995055385167888428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177982670) (lf 1103500668310323256) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522869) (lf 7969903249436533407766) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3359091) (lf 8781478931584518651940) (lf 1335443)) (node (lf 24741897609229) (lf 117658213859356) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 8634031089679745056822) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726117) (lf 7453367386077380771848) (lf 15906726117) (lf 15906726117))) (node (node (lf 918828891447050372) (lf 14227767303) (lf 8191183127821809025072) (lf 918828891447050372)) (node (lf 101717107957911) (lf 13690830900) (lf 101717107957911) (lf 101717107957911)) (node (lf 186922882998340) (lf 1116998268757999680) (lf 186922882998340) (lf 186922882998340)) (node (lf 2040055) (lf 7969822179145682452492) (lf 2040055) (lf 2040055))) (node (node (lf 31338296188937) (lf 1053947874981527616) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115691372719) (lf 126458199326806) (lf 106115691372719) (lf 106115691372719)) (node (lf 103971162662587912732344344) (lf 9150566962934502342742) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293463) (lf 972886381096009798) (lf 3293463) (lf 3293463))) (node (node (lf 12886220956) (lf 1035913683047514136) (lf 12886220956) (lf 12886220956)) (node (lf 47833655337027) (lf 9150638997438796218412) (lf 47833655337027) (lf 47833655337027)) (node (lf 15772459235) (lf 693635715602530312) (lf 15772459235) (lf 15772459235)) (node (lf 3195205) (lf 7453313352777456877594) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 7453250308979743342630) (lf 13221601413)) (node (lf 1062946280693858444) (lf 1116978477548339228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 9150449853951027707962) (lf 7449747535) (lf 7449747535)) (node (lf 16040943823) (lf 8781623031379431981064) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 16644137080) (lf 8191210153817619808312) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 12214599734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 116554675683400) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007277) (lf 765694409957523478) (lf 2007277) (lf 2007277))) (node (node (lf 120409073885339) (lf 963882479772155980) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 918828887084269612) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610379350171) (lf 1053968763756265568) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244321) (lf 7453205264187376533526) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 16643981336) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1053947873035026484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 125909316706469) (lf 7453160220494521352200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440973) (lf 7674584212968361459744) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9739988966106397196292) (lf 116557292929048) (lf 7674728331454972461094) (lf 9739988966106397196292)) (node (lf 167130062790672) (lf 1116978477548503068) (lf 167130062790672) (lf 167130062790672)) (node (lf 16040845519) (lf 963875879145504832) (lf 16040845519) (lf 16040845519)) (node (lf 1941713) (lf 1071938084570775564) (lf 1941713) (lf 1941713))) (node (node (lf 12013756563) (lf 9328918580) (lf 7305793463174249873470) (lf 12013756563)) (node (lf 136902151184567) (lf 119859653066816) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 1053967664244621384) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 972862191840198682) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 1117009264881107028) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 8043645201829859950636) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 1103490770423824406) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 7453277321781414592534) (lf 3326251) (lf 3326251))) (node (node (lf 1324114369164140550) (lf 918839882200645656) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 99739700883462732043010058) (lf 1117010363385823284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15503777959) (lf 8781370829800298774536) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 7453340377673756033056) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 7674611236765148987428) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 125351037239320) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 8633941017687197483062) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245323) (lf 7453277314084833198088) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 24740957888517) (lf 11543863340) (lf 7674728333653995716650) (lf 24740957888517)) (node (lf 169328549208100) (lf 11543314476) (lf 169328549208100) (lf 169328549208100)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 6789167508031340363788) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 1035930175722176523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 126457528238156) (lf 102816283967642) (lf 102816283967642)) (node (lf 48934106505241) (lf 981901273442500692) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 909828289731313720) (lf 3293453) (lf 3293453))) (node (node (lf 35736342732825) (lf 1035953265466703883) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182403) (lf 954857685445673004) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332689952801) (lf 1103496271069052996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 8191327228716233981974) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3539315) (lf 7674728330355460833316) (lf 1089541)) (node (lf 97318390292645) (lf 126454307012636) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 9150548930943806783542) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 7453376393276635529224) (lf 1941709) (lf 1941709))) (node (node (lf 647185) (lf 14362402902) (lf 7674728336952530599984) (lf 647185)) (node (lf 101717107859607) (lf 786484) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 8634112159970596012096) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023655) (lf 7674728317161321299980) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028833030774806) (lf 116557292929096) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325111) (lf 125358956118106) (lf 12819325111) (lf 12819325111)) (node (lf 136354006221012) (lf 1117010363385905238) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162395) (lf 999910177883537482) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 12214255640) (lf 2885984291) (lf 2885984291)) (node (lf 56630151012419) (lf 1116992771199516724) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007363) (lf 855765302188163080) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 7453367395972985421850) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 9060483083) (lf 7231952430489609371686) (lf 7231862348606289805445)) (node (lf 16040468655) (lf 9150404801462079504412) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1026922976333332538) (lf 6375989319) (lf 6375989319)) (node (lf 1958095) (lf 738671712144752652) (lf 1958095) (lf 1958095))) (node (node (lf 3288604689) (lf 963864887586111532) (lf 7969876246530466807864) (lf 3288604689)) (node (lf 1515577) (lf 136351656640566) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 117654187327560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577847519) (lf 891795199524126742) (lf 16577847519) (lf 16577847519))) (node (node (lf 981886983818403978) (lf 1035940073810214988) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106115624272048) (lf 1116987273641361452) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610245066907) (lf 9150639028225121796196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 6125057705276382412822) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044026257412) (lf 105557411659800) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964805) (lf 117653516124212) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074083391570215076) (lf 8781325793804024987656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 7231871362397781671968) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9195012228) (lf 9060483096) (lf 7969885243834116915238) (lf 9195012228)) (node (lf 12953460909) (lf 8043735265026314502172) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 1035933474257174592) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723101360) (lf 7969669056758351577100) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 117108525670533) (lf 864791193073483830) (lf 7674755366246876266558) (lf 117108525670533)) (node (lf 16644513974) (lf 128655746220096) (lf 16644513974) (lf 16644513974)) (node (lf 135804116066455) (lf 954875277631717452) (lf 135804116066455) (lf 135804116066455)) (node (lf 3252619) (lf 891800697082265632) (lf 3252619) (lf 3252619))) (node (node (lf 720662262378037388) (lf 117657073090646) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 8633941012189639344172) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034775) (lf 1103483074781839396) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 7453313350578433622038) (lf 3522861) (lf 3522861))) (node (node (lf 1035923583015338118) (lf 1053947873035026456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 126450683084852) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941383) (lf 7453223270889304653832) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440987) (lf 8781532972581023940640) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 7453277329477995986980) (lf 1335429)) (node (lf 6862972516324592599178) (lf 1117018059967332376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 100062001168438) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411765419) (lf 7305739390291907379208) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000833945388945089052676) (lf 12214951990) (lf 7674755355251759988778) (lf 81000833945388945089052676)) (node (lf 31339772698647) (lf 11543511084) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 9150548936441364922432) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 7969759128750899150860) (lf 2007253) (lf 2007253))) (node (node (lf 963870385950048390) (lf 954868683179196480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576148511) (lf 14227865684) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287332377) (lf 1053958868151566420) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 972881983049498686) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 1053968763756265483) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 9150539918246993887276) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510223393) (lf 1103496271471706186) (lf 6510223393) (lf 6510223393)) (node (lf 3162431) (lf 6789122479731647971354) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 7969885242734605287460) (lf 2483134469)) (node (lf 97318390243469) (lf 8633850931400998748188) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 1035927976699232310) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 8781541966586139164680) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 1106016) (lf 7969885249331675054128) (lf 1695883)) (node (lf 105015642841239) (lf 16643981364) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330671253) (lf 963882476215304264) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7674755338759085572108) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437673615379) (lf 119856096297032) (lf 32437673615379) (lf 32437673615379)) (node (lf 1581121) (lf 15301640288) (lf 1581121) (lf 1581121)) (node (lf 1794139) (lf 1053962166686449754) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 5903651740395191353366) (lf 3293467) (lf 3293467))) (node (node (lf 12013838499) (lf 13690830872) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 105557948629044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8634112179769926238370) (lf 936830095480979464) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457353) (lf 7969903251635556663322) (lf 3457353) (lf 3457353)))) (node (node (node (lf 319495) (lf 1138712) (lf 7969822193439333613606) (lf 319495)) (node (lf 12819226791) (lf 8412553052910864777244) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 9150503897146556252218) (lf 14027448519) (lf 14027448519)) (node (lf 16040943823) (lf 828743704692326412) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 7969885253729721565240) (lf 1812127763)) (node (lf 35737953558553) (lf 12483035194) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748119) (lf 119853210615880) (lf 119311441748119) (lf 119311441748119)) (node (lf 16510730462) (lf 738675011216506906) (lf 16510730462) (lf 16510730462))) (node (node (lf 156132798865434) (lf 963886877818667092) (lf 156132798865434) (lf 156132798865434)) (node (lf 106115221553312) (lf 8412535047308448284716) (lf 106115221553312) (lf 106115221553312)) (node (lf 999920078253867162) (lf 1103500665089097736) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260711) (lf 7453223278585886048278) (lf 3260711) (lf 3260711))) (node (node (lf 125355869642914) (lf 125351036878872) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 136347495497780) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400238163494748198) (lf 6125039683181291503624) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375445) (lf 7453277327278972731424) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138699) (lf 136348502523928) (lf 8781559997477323096102) (lf 1138699)) (node (lf 3959857203) (lf 8634058096983858167836) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502259728) (lf 7896125303430559924288) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 6051252709085342334988) (lf 811059) (lf 811059))) (node (node (lf 116558232961156) (lf 954863185889493046) (lf 7969885260326791331908) (lf 116558232961156)) (node (lf 34638576050203) (lf 14362001480) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076770979996205891734) (lf 981896875395989580) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 909817294615035940) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489035404) (lf 1035947767908483083) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 963864884029227052) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 1103483074916057126) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260721) (lf 7453340372176197894166) (lf 3260721) (lf 3260721))) (node (node (lf 1400875) (lf 117653516124184) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 1117018059967332404) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870067985174806694) (lf 7231871349203642138632) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 7674755349754201849888) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 8191327234213792120864) (lf 548869)) (node (lf 10994736881380184383498) (lf 963886874261880856) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8634004080183119200394) (lf 7527136373262611120182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16644882660) (lf 7231889363602151653384) (lf 16644882660) (lf 16644882660))) (node (node (lf 1155211) (lf 864776899422322716) (lf 7969786166841337839658) (lf 1155211)) (node (lf 12550824099) (lf 9150611967044938924060) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 9150503900445091135552) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 7231862344203410636812) (lf 2007251) (lf 2007251))) (node (node (lf 47830836387863) (lf 1053942377691824182) (lf 7969930297422576746566) (lf 47830836387863)) (node (lf 105015911276715) (lf 15704342600) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603593) (lf 1117004865827766348) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 882798995385647146) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 125353654517856) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715013) (lf 7896125292435443646508) (lf 55530236715013) (lf 55530236715013)) (node (lf 14967070935) (lf 1103489673193881656) (lf 14967070935) (lf 14967070935)) (node (lf 3424565) (lf 7674737329858134196246) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3309935) (lf 7453313358275015016484) (lf 1204363)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 9150503894947532996662) (lf 121509793849541) (lf 121509793849541)) (node (lf 1062978719843958954) (lf 7453340364479616499720) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112711552966797) (lf 1105992) (lf 7305739412282139934768) (lf 112711552966797)) (node (lf 93696104703966975552176150) (lf 12214255668) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531272257522516036) (lf 1026926274868412480) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798679) (lf 7305739392490930634764) (lf 7986798679) (lf 7986798679))) (node (node (lf 31337759301641) (lf 1026926277485690944) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115691405495) (lf 119861129461846) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287234073) (lf 9150621005030519259220) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211543) (lf 1071964473386713156) (lf 3211543) (lf 3211543))) (node (node (lf 12886220956) (lf 774704900767711256) (lf 12886220956) (lf 12886220956)) (node (lf 8412670172895966150788) (lf 1053936877919010860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806339) (lf 6789032397843495747592) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 8191102050933888303130) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 7969930278730879074340) (lf 13221568645)) (node (lf 1062946280693907620) (lf 963856087936040988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465227) (lf 864793387868880954) (lf 5436465227) (lf 5436465227)) (node (lf 1648378493627318350) (lf 7969930263337716285448) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1140957193) (lf 15436177510) (lf 7969930285327948841008) (lf 1140957193)) (node (lf 135801968320663) (lf 116560447045686) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834291348) (lf 1053954470104891464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130745) (lf 693636815919464470) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590957989897410068490) (lf 128652189450312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592289) (lf 136354877866086) (lf 4362592289) (lf 4362592289)) (node (lf 1558295504352788506) (lf 1035953265466703968) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 6272613643467817746454) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 15301640216) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 105559559241780) (lf 127008023109831) (lf 127008023109831)) (node (lf 195719848296484) (lf 7010438362724686807048) (lf 195719848296484) (lf 195719848296484)) (node (lf 3260747) (lf 7231862355198526914592) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1630343) (lf 9060286488) (lf 8191210143922015158310) (lf 1630343)) (node (lf 167130062790700) (lf 8633941003393546321948) (lf 167130062790700) (lf 167130062790700)) (node (lf 16040714443) (lf 8634103149472806371386) (lf 16040714443) (lf 16040714443)) (node (lf 1958097) (lf 936830095749414924) (lf 1958097) (lf 1958097))) (node (node (lf 10403111059) (lf 105562176487476) (lf 7969930289725995352120) (lf 10403111059)) (node (lf 66524279119897) (lf 112163071557696) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804250415255) (lf 128649974775880) (lf 135804250415255) (lf 135804250415255)) (node (lf 991329) (lf 891797398547382298) (lf 991329) (lf 991329))) (node (node (lf 86322065875085) (lf 1035944469373550603) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 7527136367765052981292) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 134703731605578) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 7453232285785140805654) (lf 3244331) (lf 3244331))) (node (node (lf 56628540137507) (lf 1116992771199516696) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460473106039095364) (lf 116554675683380) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911047) (lf 7453205256490795139080) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 7969822190140798730272) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 6789167521225479897124) (lf 548875)) (node (lf 102816082665643) (lf 117654187327512) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 864791190456238134) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 6789194527430081380360) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155085) (lf 85771235885084) (lf 7453340383171314171946) (lf 1155085)) (node (lf 169328549208114) (lf 100067101294636) (lf 169328549208114) (lf 169328549208114)) (node (lf 14430150867) (lf 8412670166292385923136) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 7231871351402665394188) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 981886982677020730) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155454634) (lf 119860458373196) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769431) (lf 963886874932985940) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 909823891684802608) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 128652189450336) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115943860034904068) (lf 9150503889449974857772) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018385) (lf 1103492972131467326) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 8191264178321450680342) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3391859) (lf 7453340379872779288612) (lf 1597587)) (node (lf 26941055082509) (lf 119857237147676) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 9150539923744552026166) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 7674728314962298044424) (lf 15906726093) (lf 15906726093))) (node (node (lf 918828892453707914) (lf 14228185172) (lf 7453340386469849055280) (lf 918828892453707914)) (node (lf 105015777091751) (lf 14227767348) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 8486529200181396406336) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 8191183108030599725068) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233353) (lf 1116998269764829248) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575607) (lf 128657222615126) (lf 12953575607) (lf 12953575607)) (node (lf 136903762043093) (lf 1026938369496318038) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326231) (lf 1071965572898340934) (lf 3326231) (lf 3326231))) (node (node (lf 1573025) (lf 1116978477548142616) (lf 1573025) (lf 1573025)) (node (lf 47834058006599) (lf 864791188308672564) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789635) (lf 720657313366802440) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 8191183115727181119514) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 1105931) (lf 6789194543922755797030) (lf 11074183301)) (node (lf 11879702699) (lf 7084369465202851627036) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 918836583665827898) (lf 5302214727) (lf 5302214727)) (node (lf 16040943791) (lf 675621317361451020) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731785) (lf 819749699509993516) (lf 7305793459875714990136) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 125356540198966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 1026937269984591944) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007261) (lf 828744804740825110) (lf 2007261) (lf 2007261))) (node (node (lf 120409073868947) (lf 112159514951756) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389089) (lf 94564442865708) (lf 106115691389089) (lf 106115691389089)) (node (lf 121510733439179) (lf 1117019159478976608) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277089) (lf 7674566193072293806102) (lf 3277089) (lf 3277089))) (node (node (lf 55528894341157) (lf 864785690750451736) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575865442438) (lf 1116998268757737524) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676933) (lf 7674521149379438624776) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 7969732118148251156512) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760533807327459983364) (lf 117656804573208) (lf 7969876236634862157862) (lf 79791760533807327459983364)) (node (lf 106114751783085) (lf 8633995046589074866204) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 981890277923422272) (lf 1712209) (lf 1712209)) (node (lf 1941681) (lf 5903633720499123699724) (lf 1941681) (lf 1941681))) (node (node (lf 14161240211) (lf 136348502523956) (lf 7453367415764194721854) (lf 14161240211)) (node (lf 12886417590) (lf 12885688384) (lf 12886417590) (lf 12886417590)) (node (lf 135804653068487) (lf 1117018059967332424) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 765699907515662368) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 1117009265149542484) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235326147) (lf 864785692898099244) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 1103492969447112726) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 7969786155846221561878) (lf 3375405) (lf 3375405))) (node (node (lf 10847144912192639614982) (lf 981890277923356696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 119853210615860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526599) (lf 6789140484234552836104) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539287) (lf 7305793446681575456800) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 7969759141945038684196) (lf 1106053)) (node (lf 102816082649251) (lf 126450683084824) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388872717) (lf 9150449851752004452406) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900137643) (lf 7674638242969750470664) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 42334217674757) (lf 1105972) (lf 7969876238833885413418) (lf 42334217674757)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 963875879816708160) (lf 14698602707) (lf 14698602707)) (node (lf 1108019663920054450) (lf 7231889365801174908940) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118209782145171) (lf 1053944576715079738) (lf 118209782145171) (lf 118209782145171)) (node (lf 855786745484361882) (lf 136353133035596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882073) (lf 9150566961834990714964) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 936849887495585848) (lf 3326221) (lf 3326221))) (node (node (lf 53328528777241) (lf 1035953267949748324) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 8412670155297269645356) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338081) (lf 1103500669115629636) (lf 6510338081) (lf 6510338081)) (node (lf 3440955) (lf 6051252716781923729434) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3252619) (lf 7969876235535350530084) (lf 872488965)) (node (lf 97318390292621) (lf 136349911810076) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 981884780768084022) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941677) (lf 7674737322161552801800) (lf 1941677) (lf 1941677))) (node (node (lf 647199) (lf 14362435670) (lf 7969876242132420296752) (lf 647199)) (node (lf 135802102669479) (lf 15301640244) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237829) (lf 9150620994035402981440) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023639) (lf 7969876222341210996748) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 116557561364552) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 126458467762266) (lf 12819325103) (lf 12819325103)) (node (lf 136354006221012) (lf 9150611998930776129622) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195163) (lf 1071967771921596490) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 12482723864) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 864793387331960884) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 882786899952435208) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 7674728324857902694426) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 126452897726475) (lf 7305739406784581795878) (lf 1105927)) (node (lf 11745452199) (lf 837755297430192156) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 1035930175722291258) (lf 7449731143) (lf 7449731143)) (node (lf 1958063) (lf 747678911399510028) (lf 1958063) (lf 1958063))) (node (node (lf 5436088337) (lf 981879286095626284) (lf 8781532985775163473976) (lf 5436088337)) (node (lf 35737953558581) (lf 105565599039546) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 1026938369496236104) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577847487) (lf 909809598033641494) (lf 16577847487) (lf 16577847487))) (node (node (lf 981886983751221386) (lf 1117004866834595916) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115624272032) (lf 7084369473998944649260) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610245001371) (lf 1103472077786349576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 6272631657866327261206) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565667) (lf 4832264216) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 119852807815220) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 5903651732698609958920) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7453232291282698944544) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9195012228) (lf 9328918552) (lf 7674755353052736733222) (lf 9195012228)) (node (lf 105564995961004) (lf 8043744272225569259548) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 1053947873035092032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 8191029985643268849676) (lf 974931) (lf 974931))) (node (node (lf 85771907383428) (lf 100064618414134) (lf 7969903271426765963326) (lf 85771907383428)) (node (lf 136352328261814) (lf 136352327729216) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571270) (lf 9150539935839179931724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3285391) (lf 909815095591780384) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084564) (lf 119855827910746) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 9150449846254446313516) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034767) (lf 1103489671851704356) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178801) (lf 7674674279463350894614) (lf 3178801) (lf 3178801))) (node (node (lf 1035927981061849222) (lf 1116998268757737496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 128649974775860) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941351) (lf 7674584199774221926408) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473755) (lf 7453376406470775062560) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 7674638258362913259556) (lf 1597573)) (node (lf 8633859947400709554314) (lf 1117021358502264856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920055308) (lf 1026920777310076982) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 129207851638955) (lf 7453313342881852227592) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 12483354682) (lf 7969903260431649685546) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 125355869110316) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 981890278326222912) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 6789194529629104635916) (lf 2023543) (lf 2023543))) (node (node (lf 117659959222406) (lf 963875882433953856) (lf 117659959222406) (lf 117659959222406)) (node (lf 11732417495893935570974) (lf 125358553464916) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 66526426865737) (lf 1117009263874277460) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 891820488291565636) (lf 3260687) (lf 3260687))) (node (node (lf 87045020344130017658339344) (lf 1117019159478976523) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276964839618) (lf 963864884700430380) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 12986944728738332016672) (lf 1103503968053215306) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211583) (lf 7453205266386399789082) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 7674755351953225105444) (lf 4630618117)) (node (lf 130304007577765) (lf 9150359765465805717532) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 1053942375477149750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7674755336560062316552) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 1138784) (lf 7674755358550294872112) (lf 1433735)) (node (lf 100617327796375) (lf 102266795671606) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 981896874993221704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 7969903243938975268876) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738740763) (lf 9060483144) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356228145) (lf 15435874400) (lf 35738356228145) (lf 35738356228145)) (node (lf 52232909840411) (lf 1117012562409160794) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 6789095455934860443670) (lf 3326235) (lf 3326235))) (node (node (lf 15235063971) (lf 14227767320) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 918839882200645684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 972858892500008968) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 8191264180520473935898) (lf 3490121) (lf 3490121)))) (node (node (node (lf 581639) (lf 94567328481304) (lf 8191183122324250886182) (lf 581639)) (node (lf 16040452263) (lf 864776895194464284) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 7896161328929044070458) (lf 14966989007) (lf 14966989007)) (node (lf 16040943791) (lf 855765302456598540) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 1035922481624170540) (lf 8781541992974418231352) (lf 10134659219)) (node (lf 66524816023607) (lf 126456320278586) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610110881991) (lf 1026940568519524424) (lf 122610110881991) (lf 122610110881991)) (node (lf 16510730430) (lf 747682210471264282) (lf 16510730430) (lf 16510730430))) (node (node (lf 1279039888305635340) (lf 981901276328181844) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 9150404810258172526636) (lf 1597507) (lf 1597507)) (node (lf 999920078253801626) (lf 134700107661324) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309863) (lf 7969732112650693017622) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284114751620) (lf 136347495333912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 112156629106740) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911075) (lf 6789122469836043321352) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 7231952427191074488352) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 10470088732) (lf 6789194546121779052586) (lf 106507)) (node (lf 3959873587) (lf 1026906483659112476) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 8043699256020504772672) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 6789122472035066576908) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 981884783653765174) (lf 8781541999571487998020) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 14630469704) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061472918) (lf 9150566957436944203852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 972867689398337572) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 1053962168901124186) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 94564443029548) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913153249393756454942) (lf 1103492970520854566) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309873) (lf 8191210135125922136086) (lf 3309873) (lf 3309873))) (node (node (lf 32438613270563) (lf 6443040792) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410416439491) (lf 1053968763756265524) (lf 120410416439491) (lf 120410416439491)) (node (lf 1892581) (lf 7305658325498614562824) (lf 1892581) (lf 1892581)) (node (lf 3342687) (lf 7969903254934091546656) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548871) (lf 3424613) (lf 6789149506826970382372) (lf 548871)) (node (lf 90068884532266470469812234) (lf 116554675683352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478226456714) (lf 7822284278442500816950) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1925227) (lf 7305676339897124077576) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 954848892238331932) (lf 7453313361573549899818) (lf 1269899)) (node (lf 12550824083) (lf 8634112140179386712092) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 7896161332227578953792) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 7453223273088327909388) (lf 2007219) (lf 2007219))) (node (node (lf 47832447000599) (lf 1116992772206690358) (lf 8781623065464292442182) (lf 47832447000599)) (node (lf 105015911276699) (lf 16643981384) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 9150611993433217990732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 909820593149919274) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 126452897726560) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 918828888426643500) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 1103490772705525816) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 7969885235038023893014) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3342703) (lf 7674674287159932289060) (lf 1335435)) (node (lf 26941055131685) (lf 10469572636) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 7896161326730020814902) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071985919098699946) (lf 7969849198544423469064) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 774704907278172292) (lf 1138760) (lf 7453313364872084783152) (lf 774704907278172292)) (node (lf 105015777091763) (lf 12885426228) (lf 105015777091763) (lf 105015777091763)) (node (lf 186922882998354) (lf 1035933474257371200) (lf 186922882998354) (lf 186922882998354)) (node (lf 7986798647) (lf 7453313345080875483148) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 1035933476472012864) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 14362083414) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526963769369) (lf 9150639019429028773972) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 909835986312708166) (lf 3227927) (lf 3227927))) (node (node (lf 1319068) (lf 85766739034136) (lf 1319068) (lf 1319068)) (node (lf 1026937276964839556) (lf 1116987273641721900) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7181492323) (lf 7453115184498247565320) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8781623046772594769956) (lf 10000375941)) (node (lf 1062946280693907596) (lf 85768349843484) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 7896071256936496496698) (lf 5436465223) (lf 5436465223)) (node (lf 16040943847) (lf 8191291192222633558024) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214731789) (lf 15704612970) (lf 7305766438277950718008) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1117004865827602504) (lf 1761367) (lf 1761367)) (node (lf 16711884985) (lf 720658413683736598) (lf 16711884985) (lf 16711884985))) (node (node (lf 102814874558611) (lf 136348770959432) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953509409) (lf 136355146301546) (lf 35737953509409) (lf 35737953509409)) (node (lf 122610379350227) (lf 1053967664244621408) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178785) (lf 6789122477532624715798) (lf 3178785) (lf 3178785))) (node (node (lf 15235113123) (lf 15435874328) (lf 15235113123) (lf 15235113123)) (node (lf 963883583311200390) (lf 1026926274868150324) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369789637) (lf 7231799291609604079624) (lf 15369789637) (lf 15369789637)) (node (lf 3293515) (lf 7305649331493499338784) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 9328721944) (lf 7305793449980110340134) (lf 1122313)) (node (lf 167129056116752) (lf 9150449837458353291292) (lf 167129056116752) (lf 167129056116752)) (node (lf 14966972615) (lf 918839882200711232) (lf 14966972615) (lf 14966972615)) (node (lf 1958065) (lf 972858892768444428) (lf 1958065) (lf 1958065))) (node (node (lf 12013723795) (lf 117657073008692) (lf 8191327247407931654200) (lf 12013723795)) (node (lf 66524816023577) (lf 116561118134336) (lf 66524816023577) (lf 66524816023577)) (node (lf 122609976631495) (lf 136347495694408) (lf 122609976631495) (lf 122609976631495)) (node (lf 991297) (lf 909811797056897050) (lf 991297) (lf 991297))) (node (node (lf 121506572230805) (lf 1035944471856726100) (lf 121506572230805) (lf 121506572230805)) (node (lf 13356277955) (lf 7822284272944942678060) (lf 13356277955) (lf 13356277955)) (node (lf 14832853149) (lf 134704671129688) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 7969741119849947774998) (lf 3260715) (lf 3260715))) (node (node (lf 1324087979878400006) (lf 1053944574500093976) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1663051) (lf 1117009263874179124) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7674566185375712411656) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 8191183119025716002848) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 7231889378995314442276) (lf 286739)) (node (lf 129204361732267) (lf 1117010363385823256) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 8412580088802280210486) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545428901930) (lf 7231916385199915925512) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 24740957921293) (lf 1035913683047514123) (lf 7305793452179133595690) (lf 24740957921293)) (node (lf 1387139475112869924) (lf 102266124582956) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698586323) (lf 8486457142587358347328) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 7453232280287582666764) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 102263910301754) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155454618) (lf 13690994764) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287348761) (lf 8412679184486756958292) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 972874286468104240) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 136348502524000) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 7896161321232462676012) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 1103490773510832196) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 8781559988681230073878) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3424627) (lf 7305793448880598712356) (lf 1597603)) (node (lf 1351106279510458404) (lf 10469769244) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121510062301325) (lf 963870382258569270) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726061) (lf 7969876220142187741192) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 14227767307) (lf 7305793455477668479024) (lf 7527046286980775231620)) (node (lf 105015777091735) (lf 14362001460) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530389) (lf 8634103152771341254720) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 7453340366678639755276) (lf 16712130775) (lf 16712130775))) (node (node (lf 48932092911641) (lf 1116998270033264704) (lf 48932092911641) (lf 48932092911641)) (node (lf 12953575599) (lf 136353804124246) (lf 12953575599) (lf 12953575599)) (node (lf 136354006221012) (lf 1035945568885276758) (lf 136354006221012) (lf 136354006221012)) (node (lf 3408153) (lf 936859783100235850) (lf 3408153) (lf 3408153))) (node (node (lf 1335331) (lf 11543085080) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 100062001020980) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789603) (lf 747678911131074568) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7453340374375221149722) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 117656804573195) (lf 7453277330577507614758) (lf 13221666949)) (node (lf 11879702695) (lf 819740898920677404) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 981886979388538938) (lf 6375989323) (lf 6375989323)) (node (lf 1958119) (lf 693635715870965772) (lf 1958119) (lf 1958119))) (node (node (lf 3288473609) (lf 837764098019508268) (lf 7453367412465659838520) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 126456051843126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 1053958868151468104) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 855766402505097238) (lf 1941725) (lf 1941725))) (node (node (lf 837755303000948874) (lf 1026932874555457612) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691323553) (lf 1026915279751774252) (lf 106115691323553) (lf 106115691323553)) (node (lf 121510733373595) (lf 1117021358502264928) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293473) (lf 7969714098252183502870) (lf 3293473) (lf 3293473))) (node (node (lf 10773132750418740527108) (lf 94564442800152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466157489704943750) (lf 112155286896692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 7969669054559328321544) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 8781388857392947822624) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205138888510980100) (lf 117657073008664) (lf 7453376409769309945894) (lf 9740205138888510980100)) (node (lf 11879702701) (lf 9150503880653881835548) (lf 11879702701) (lf 11879702701)) (node (lf 44535523156041) (lf 105559559307328) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906513073) (lf 7231799293808627335180) (lf 15906513073) (lf 15906513073))) (node (node (lf 7748434236364146507923) (lf 136348770959412) (lf 7453376422963449479230) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 125357211287616) (lf 136352328261814) (lf 136352328261814)) (node (lf 122609976533143) (lf 1117019159478976584) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 828750302298964000) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682637) (lf 981902375839809622) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 8412580083304722071596) (lf 13624729795) (lf 13624729795)) (node (lf 995415378645057692) (lf 1103492969715548186) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3440941) (lf 7231952421693516349462) (lf 3440941) (lf 3440941))) (node (node (lf 127005338427555) (lf 105559559241752) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385855918090) (lf 1117012562409111604) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143526567) (lf 7231862342004387381256) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277145) (lf 7674728328156437577760) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 6789194542823244169252) (lf 1138821)) (node (lf 129205167055019) (lf 136347495694360) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920104516) (lf 918834384642572342) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962059) (lf 7969786148149640167432) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 42334217805837) (lf 1138740) (lf 7453376411968333201450) (lf 42334217805837)) (node (lf 34638441930791) (lf 117659287601196) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 8412679173491640680512) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 7453250294686092181516) (lf 2040053) (lf 2040053))) (node (node (lf 100065692762246) (lf 1116994971498381370) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 1026937269984690260) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 972878684514615352) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777233) (lf 1117018060974129252) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 8486457131592242069548) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510288977) (lf 1103496271203270726) (lf 6510288977) (lf 6510288977)) (node (lf 3473723) (lf 6125039693076896153626) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 7453376408669798318116) (lf 2483101701)) (node (lf 130304007577771) (lf 7084324429206577840156) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 9150566945342316298294) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 7969885227341442498568) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593097067841011718) (lf 14630838362) (lf 7453376415266868084784) (lf 9961593097067841011718)) (node (lf 135802102669463) (lf 15435874356) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237781) (lf 9150639008433912496192) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023607) (lf 7453376395475658784780) (lf 2023607) (lf 2023607))) (node (node (lf 32437539397651) (lf 117656804573256) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819292335) (lf 128657491050586) (lf 12819292335) (lf 12819292335)) (node (lf 16644776150) (lf 9150639020528540401750) (lf 16644776150) (lf 16644776150)) (node (lf 3244315) (lf 972891878654148688) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 12885426200) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 102261024309300) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772442819) (lf 891794099207192584) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 7453376403172240179226) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 85771235328024) (lf 7453313359374526644262) (lf 73735)) (node (lf 12819226795) (lf 7822257242551085383708) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1116994970222919738) (lf 7449862223) (lf 7449862223)) (node (lf 16040943847) (lf 765693309909024780) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436219409) (lf 94567060471852) (lf 7453376419664914595896) (lf 5436219409)) (node (lf 31339772813337) (lf 12482838586) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110882003) (lf 1053959967663112264) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577716415) (lf 972859992816943126) (lf 16577716415) (lf 16577716415))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 106115624206496) (lf 7896026213243641315372) (lf 106115624206496) (lf 106115624206496)) (node (lf 120410684874907) (lf 1103483072902791176) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 7231862349700968775702) (lf 3211559) (lf 3211559))) (node (node (lf 125905692565637) (lf 116553870114840) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 6443040820) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 7453178234893030866952) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 7453250305681208459296) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9195012228) (lf 126452897726488) (lf 7969903258232626429990) (lf 9195012228)) (node (lf 1466419) (lf 9150548916650155622428) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 1116998268757803072) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 6272586616372495335436) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 918834388870463542) (lf 8191264200311683235902) (lf 954848892909928580)) (node (lf 16644571321) (lf 13690830920) (lf 16644571321) (lf 16644571321)) (node (lf 8191327264458147414166) (lf 963882476886474828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293443) (lf 936836693356052512) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084556) (lf 119856096346202) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 918828887084433452) (lf 15235375299) (lf 15235375299)) (node (lf 53332690001999) (lf 1103496268921569316) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211569) (lf 7969822184643240591382) (lf 3211569) (lf 3211569))) (node (node (lf 1035927981531652230) (lf 112155286896664) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 136347495694388) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143297191) (lf 7969732104954111623176) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 7674737335355692335136) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 7969786163542802956324) (lf 1204359)) (node (lf 8633913991695816810634) (lf 94568469331996) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082885) (lf 1116992771199664182) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071986469458690250) (lf 7674674271766769500168) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000834017453136398098442) (lf 12483387450) (lf 8191264189316566958122) (lf 81000834017453136398098442)) (node (lf 34638307581975) (lf 126455380754476) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 8412697187890150195264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 7453277316283856453644) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 981890281211904064) (lf 18143619768329) (lf 18143619768329)) (node (lf 1432179870104240158) (lf 126458065109076) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 48933972287513) (lf 8634103163766457532500) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293455) (lf 909834886801080388) (lf 3293455) (lf 3293455))) (node (node (lf 87046200935750735069642768) (lf 1117021359509012586) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 954875284410613892) (lf 9150548925446248644652) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859683) (lf 1103500669920936016) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 7453223280784909303834) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 7969903257133114802212) (lf 9463472261)) (node (lf 130304007577741) (lf 864776894657495068) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1116992771199860790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648378493627318350) (lf 7969903241739952013320) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1695879) (lf 15301927012) (lf 7969903263730184568880) (lf 1695879)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 112156629106760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 8191264172823892541452) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 9328918600) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356228129) (lf 15704342624) (lf 35738356228129) (lf 35738356228129)) (node (lf 1558297154224275530) (lf 9150612001129799385178) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 7453178242589612261398) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 14362001432) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 954868679756480564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542276) (lf 5682272789415183171592) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162443) (lf 8781559990880253329434) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 9328558104) (lf 8781478932684030279718) (lf 1122439)) (node (lf 16040583343) (lf 7527136358968959959068) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 954865382027067450) (lf 16040730831) (lf 16040730831)) (node (lf 16040911023) (lf 882786900220870668) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 1053936880133685292) (lf 7674755362948341383224) (lf 10403094675)) (node (lf 66524279136281) (lf 128655343566906) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610110881943) (lf 1117012562409111624) (lf 122610110881943) (lf 122610110881943)) (node (lf 16510599358) (lf 765696608980779034) (lf 16510599358) (lf 16510599358))) (node (node (lf 156132597514252) (lf 116557293027412) (lf 156132597514252) (lf 156132597514252)) (node (lf 4765294659) (lf 7084387488397454164012) (lf 4765294659) (lf 4765294659)) (node (lf 990912328639266970) (lf 1103472078054785036) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326247) (lf 6789149499130388987926) (lf 3326247) (lf 3326247))) (node (node (lf 125355399856260) (lf 864791188308672536) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 1053954470104891444) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007367) (lf 7010483398720960593928) (lf 15504007367) (lf 15504007367)) (node (lf 3424597) (lf 7305739403486046912544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 10470121500) (lf 7231916403891613597738) (lf 221195)) (node (lf 12550856883) (lf 1035913683048071196) (lf 12550856883) (lf 12550856883)) (node (lf 14027440332) (lf 918839883542921280) (lf 14027440332) (lf 14027440332)) (node (lf 1666396739890462770) (lf 7453205258689818394636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558702747780) (lf 100064618610742) (lf 7969930296323065118788) (lf 116558702747780)) (node (lf 1414164371814629402) (lf 786504) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076798001593970114710) (lf 1026932871938179148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 828753600833847334) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1117012563415990362) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 1053936877918814252) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913153249393488019486) (lf 1103492970789290026) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326257) (lf 7305793441184017317910) (lf 3326257) (lf 3326257))) (node (node (lf 58827831877675) (lf 125351037042712) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 1117021358502264884) (lf 129207314800843) (lf 129207314800843)) (node (lf 16711999717) (lf 7453232278088559411208) (lf 16711999717) (lf 16711999717)) (node (lf 3440993) (lf 8191264183819008819232) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p36362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102e045840aa56f018c12780c2a56b0f7c23a52b380e248b40d052ad830e01fc95652b18686098a957c29f23ad4ab606d92ab853e482a954c209001e04fa953c5d725454a9601a809ca54702dc38f92a18ff62094321529fa4561d9294dc44500ae0d9494d529d80ae4a6e1ec83ba909321248e2471b8e3602da8e7d1cf016d1c6e38d922b00dd4a662f583cc8e431c8405b529780ae047c08652958c120fc2949c31903391bce02b86f2a4ab047c92a52918e2e02da947c3d908f54a361128266a38f471c0f44849a2aa09aa416c849105a19fa945c04d01e94a2602b803700d54a1e1398356a50b0bec18e528386ce0f1a940c11f019a475a93fc6e9033d49f61a0826aa4f7164c23d51d780ae48443fd875d03ce003c00191d6a423015c383872b2421480690081ea8f43208c3d051d98b2602dc8ec81a0a4f3089413a527781b6061404082fb053e04fc92c92050e6d479600980b723ca1bba93ac7fb0ed147b604491eca4e7018426f8118a4db061c03f926ca4e306e4123526f81ba47223dbc7a50f6d49b618e813f24d71e8c934c7fb0e7546c68d8923ca3fb47f405b526783720762932c719016d479e17d80b723ce04fa931d22d0339498635f82f2a4bf037492ec061022d496e915870ea4b3036c085420185f6080292bc4870ae6150292ac057019a05fc0ce810b240a1d2a929c8230ecd494636382f68e2b1f643d28714a49f1da43fd8712a49b08ec13a4a8994ca1b9c544524b810a08ec9125249849e07c2923c6c705e520ee41e883aa48b1c7c05b47dd90921f72921c27b0519490613d82fea2a71d848a98262a47f06d4911d223238948f613d828aa477117c06151c980c2472291cc203246f02dc8f28762a46b21143b0407980be01e2919c1b50bae07b2918c0b724024712917c8350eb148b63a5922b906a1c0a905c059016e480c089479390961e4a386d20b0e1948a63b1920ba416099a913c8470e1947068e08266a3a319fc8e88802a44b012405352198102016c0da92192447080c910c757243f211c3b15201a4021d6290ec05b243147f638b88450e151be6042803f014d1bb63aa875d0dda1be437f87b523f91ec638d80b68de702dc38b871b0dda1bcc37f87b123fb47f4037521b906a1ec290cc1b503d1485e0b581a4a42b0d9426783bea42701640678125016e1c5c38d86ed0de61bfc393921180d60004085520f808644a2906c09904c61c34905c8470eed01ce0208072a413010489452078116116406151ffa3fe02da902c8350e4d480e3939201906a1c6a8ffc71d2296042a3bec6f90ef947f600283baa37b02140b591bc8e47211439151fb80b200dc066811f237f01ac05b91bf0dfd47e64118738a3ef0cec0ce51d3a3a61d528fac185021547ce12d82cca3e321143aa51ef908e1cd28f6c1b9044547ae37687d308ed1eb642287aca3d302dc8f3c73523cb211c38c51e381020d1c06991dca39f473c38f51e180b60d1c0f3819d0eaa21143a351df8676110c8eec19d23b702dc8ecd1bf0e8d054e04381528ef7037408b46f5833a1d3437a877b04d51ca639488230eb5475e085806b23ab1c8c8e9c8450dfd4746425882a83c702240f1513d811644f28e7c1e7239b1be43ae51cb807e01ca8e4c2af022d471e3ae80b70df21c7a0f1c257043d076e0ed801b03c547160da81e6a387098c8e0c0b70eea46fe4228716a37b011c05351bb803a00bc0ec51b9808a44a20aac08702a91e3e32786dc8df71bec3c751a7a34e1e4a8dbc69b0a5a1b228dac1c103861a528d9c13902b546c641c878390921e0a8d7c6a5076213428d6c6b10d2e0bac36451aba28200c28d4c04903b91e36425878ca34f212c3c051a5890a129a8d1c5650da1468608382a2905f20bc33f519f8e821f7e41e87de8fe31fc4425873ea33b1aac36e519b8d56194c36e51998cce0d4a37ec6fd0fe214fa8cbc54105fe46563fb88010f31464e3ed919190961fc28c7c6810da146362a0918b8cfe1fcc41e882ea31313448c3c7db0fcf212c3f35185861e0c44142821ca30745e434a51818e821e1641e8784a2ff0d5c8bec271018545ee33086d0a2f300ac01685baa2ef071c12c821ca2eb1aa4287810709a545ce341911ea2e3095c10d516f84aa08728b6c5690c6e0e5421b516b8a0a45a624184a4a2cf0064016839e837706ec0dc8312a2cb0c3c18980890372095c10e516386520c3a8b0c4ef09ce03ba8afc0e101e913f61b784fca2bb022c230836f0815456e06e80f4a2b303d401581dea2af099c8aac75522a721143ba51518d6a13ea8a7c46709de162a3cdc8450f35453603283c90d720f1a3d9c7b32297208c39451498792451e2ef85e90d29451635a858aa28702ec05f8030a28306ec0de8694a27f019423083c6a27b118c205513b8d8e14e289cc46b018544de344868f09f144d622e858aa2671ad469951318c761b42897c6970d561b2227ec08b08c2100a27bc4fd0d1613da893c08b06d2449a896c45b225701941b383c8a253017c03a5127883e1164201512588b60f1a891c63b22431a1488fc56d0da1447612c821ea23706fc10d48059092201288cc3e90a89445e0768150a22b12442498030a22706fc12a81f8a22315cc243853ea217142c239910aa21f443c286851118dd443e63585231929443664d8cab0a1631da885c3b107c9) (ReplayFast.packedGroup 6 0x1dde2cc83e325651dc62db8030822f018408b876381ba3c1a39ac8290ee101d603a80b70e6a018498387630ef63b9a3b1c0610ef602040da82fb04121d8c42387771b723bd4067927ca60f01843bd8f028ec31d640ce4735816e1cd40da8061022e036406e93071dcd1d560da805b0102063c7de84ef09be3edc7dd83db00de1bfc42287550ec2471418d8208a60f3004982c157034d1cd603a80b71bfe3e8c0308117259a1cd2981c6370da11cd606c82fb030e033c04081a702ae04fc39a88470eee09aa03ac075016d4c060198043202208b490652ff8c76091297ec0d901ba300497dcef502b2398a3b4c2030ec61da442387fb0eee1c4c131809925f30cec96252a98452089c7434c018102061c17d8c01027d1d66040874d0e92208c42387670e6a4aa203ac06100e902de05b875924454bce0199128a44b483c8165223a4123c623acc7591f52413c84092f31ed51d6696a92e10eb23da474b829f22af455c9079010a2af032402d81b1045a455c0f34759810206d49118f3f1ce20bec10487650ec620d442387590eee489411480c904c64bde19d82eca2a7454c1015223853e06d4040805b25e639e41149222a5e70a7c0c5879f836a020417d879ea5c3017c0398f02a5af18ec21b525984c648fe11281d8a44b016c97291c48e33061c02d829f24b102de05b871920c642b47d7908d1c4a3dec03f81b5019e489408f92e11fd5489606781b500fe489478c8047030a06d403f805b02ae05ac7f58703247d4a0e2e883a08e0706140678703106a1d2c1a4819ca47f033c91f8717819e01ac01c90ed00e2021411280ab081a10b4879847907b20f8c87b90ef21ea019423384dd0e2d489691f8085044a089c912902c8e2f01ac01c928321d911e696b84490b261c5c42287d308f14b8678c86f182d646f411282030ec6211c3bb86f0a443007c01683c88ebb089439cd1bd1e311c6605b875d209e412c7d18f6501020bec0c380db0e7204fc38c8fd506823c0c91092698ec6211c3ce831ea443011c0408209040a06bc0d9822503b2402a38cc1570f461d8c423879d0e311e8e0408085041208140d98225244a402a39cc2fb01021ce44118767041208140d781b3044a402c02481d88ebb02dc3ae829f1e7e3dac6e58f6900fe033c17d81b504121d8c42387770f3a1e8c93e8f4a8f47061c18f833b034a05ac76a475d80b61d746eb8fa71e7e02040da818b250247147ce8759106a3b9c3b291bd044a080a3aec07f030e1e8c0c38f691c124a047eb87279e0e15ee0b581a6816f49a405b857b209e412c6ff8fa31d1e020417d80cf006a08a410287630ed2211c3fd87770e2602640ab81591faa1bc637882688e330c7c378c33b035115ee14f92e11e7d02de91092690eba01fc0c380b7209e412c74782fb04521c7c10240b7830e01fc02d857b1c2642047b58e9f05f606d406d80c5006a08243b28763106a211c37887270eb21c64009811303da02dc1d9c35d0766131c2ea844324d742dc1e7c065079d15ee0c3807f0af61e8e17d81b50f3f082438fc763108e1e74191457b830e3da47049281019e3f5c0d680db00b6061c03f853b067615ec84f926b0b16131c1908113240a1e7a2bdc0db00b6061c03f83210f3e1e8c41a87fb0e4e1c7c089857b016d4bb625b80fea4d3418c8568faf211a3894757807f036a033c114923fa452080a3aed2f30eba48867d18fa91cf23e9c02d807d045248fa3aed2f324d201fc0c392ed030e01fc3ae90811ed60bec0da80db028a300692982088ebb016c0c3875d0676300406792e72442036c8eb8127213a0c843cf88350e4e044c26392858d8e14da935c05b0886119c2359201212e175c8504c01830e01fc7048dcb05f64a1406d926b02891d760c3807f0eba3004973922101b64a047eb81a902ae050439a88470f3a0c82600ce0905f60c44600475d8682488406d875d035a3f5a3aec05b030e01fc17d875ca443016c03f8f691ce20bec8e282292442081297ac6490dc14bce9798fa3053e3cfa979c07f030e4b84976d04f20963d9474782fb01b608a40a2820524a7494c39c52e180fe0a7c7b58dcb1ed239c406782fb036a08a49148208a4d34b84976818725ca49a4827904b1bfe3d9482b833d019e0494942921125e31fec3d15269830e49a49788e131ed63a7c09280c523ad4bc60c3833d25ce3da470492ef819e04948eb52e780b6061c94292e7238949a602d818700fe421c7b982fb01b61d768e2814524d21d72976d063215a38947bd90c9019e0494975c18525d30a6c8eb52e78eb220d43cf52e5a5c63d9414c9056a5c70a7c14b8f72a5c33e8c7d78dd71f523eac79f829f019e04940c591d68f931e943e44733908a1cca96fc07d019208b401d8098a5bb021c96852db81be00c2967c25d00c64b3a91bd23704114476044911ca5b3117433952d781ae112405b471d8e3a02da96ac03f225149de02d9276a5a7116c06152d188ba030a03ac117003201d2967c5e703e54b3619d81aca597020490552c98f5a1bfa8f5c0b723d61c5a963d1ef0f5d4b160ab81a49093015c424529980c64a6294ac36525294b0e1a881aca403480405b52c18f5e1f0642387c0a57f022412680c2880f022c20352bd80ae02dc38b88450dfe01bc00191c6a57716442be52b986a2069242bc13910ad480e05b92030219)) (q (ReplayFast.packedGroup 6 0x4832987c1b3245348a4101530d82de1b42985d3090da10dae1b6836b0d294c260248241086a02aa980c18908921ec2908d21123ea49d48a582030e0a000c03551d580d647548fa5233886a1b42414c57b1e051e7e1a681ac8ebb1e343c0434384821b4203ac075052a48cc1a1875c859f0bec0c382ce8e2f1b44112870d8b9e076a1a1c717246601d41a1879f211a3a5c7eb83411f4e056495a9011052a1c3470488291ed23c1c06e804d26011c3674b8fd706823e9c0ac80c900fe1c32980c0f525a703ec2b58176a56b032401d822d24191c369809128868701d4919879f1f4e1c5c74b829522ae423474b870d06863822952c1571e0e03748af929da4da04621a1c0350192061c03f805b06861d5c8e692270e0e49140378443254a404494e809b081a11bc23f909aa563199485052a5819247c43ba822d25610d0e14a81e7035e06c4808929d068600d4064920d044a208c783529d82ae4a5c783470da11a0b1c7b482950192061c03f80db22ae38248eb8f07006a4a740d89011009a049c84e81af247e00d406492a5067606a40ab870d01314a9601a80c9052a098c906877902ae48140d4811305d6131c29b529d80b6079c3ad91cd22961c1c92281130886131c0378013075a0d741e39096a52f0374945479fa46606d438b8075052a1e7c73c822904064a463b2922f23891e7e0da879f0eca4a0691781e68f3f082410182fb04523aba38bd23300ea1c5c3cf51c38da2173c12081daa15b047c8fa479f852a1d768568fa9030e1e7c84042cf836a0b3a38bd2d5246601d438b8fa7211a382403f81870e4e3f5c783829510523da406e8047211a0d040678d7f010a016c3ae812d025642748439273213e4a040f381af0362404494b909708a6470c1128822a5030d043ad87a106411d7614a88291ed242341a0928103ce000c0d8875d24c54a0614a88291ed242341a080cf0eb647343a68707033a4a243aec1572502404238bd23325aa016c03a8295010206d43ae92911c4a3ebc7f580cf105205f48e28f7b1e321d5c8e6921f0e0e49141018227205a03740238d8d010a1c5c09690f524e643dc22990ef252e04ac864529781ba018415b82ab01f612bc34a914106e600c294ac209243e1e72948c1b5052a47143ab875b243e1e8410482fb1f3a0d040c08320a503037402480f4a4db1af4164475d836a0a5493691c50eae487c3ae8202a4db0a540da91c50eae47c490f877504120bec6eb80cf0e3f4b3413542cf8e3e0822163c2c70d1a0b3a919c075052a3e8c831904b209e0bec0c392331d1e08a438f8204a4673e8c831818720960bec8278075052a48cc7ea8341063a1e7490f8209001e49b40ab87a2a4673e8c0c382fb246649ee0b58f02a46706943d1833b242b1d9c3d0831c8e2f015c38b447981ae11e28f0c0d323c11dde02b8776a41b01f490651c780b6471a900c05b2401452603291488ddb017437651fb82fe47ea100c0810401456606892b4a21b112493d484b81064a52423c05d246521162279214907b15b40d34835809a4562419d10f221901de032807690630194969482f82fe4a5a414c17f2501209e223929c904b01f49524823809a0762037c05700dd01ae02b806a80db015c036407180ae01c209fc07f027d079e02d81e6813b01f404e42078102081a101c0810405050603f8140828b01fc0a243bb80ba0eea04cc07d01310fb604183ec877301741dc43bf80ba0efa1dec05d0779050e03f814283db016c0f641e980b607a20f5c05b03d5044e02c8112821b0164086410f80b2043a088c0590221042e02c810a87d7020c1f543ef81060fba04dc07d0135027e03e809e8413020410443f181060fc2102c081040901ce0308072903b20f441747eb907a1faa403c83d100d1d4e41a87529003211494846eb908a1baa3dfc84510391e9e42287be8f171e9c3c547738f4e1dca3a2c7a70e891cc63d387308fef20043fb47e390021f8a3e7c8010f9d1ef640087bc8e8720043a148179052205a408c82910211f3641487cc8f7720a43dd48099052202237bc84b0ded204e4258812901f212c40747a58f4a209a3fec7a50ff91f663d287d88ff71fec41247f990461fe23f7c8230fdd1e4641187908e9b208c3a646ef908e1bba3d5c8470f551d4642387508cff20cc33f482b906219fa37bc82b0cfd004e37b80128ddf1bbc00946eb8dd6004a931c0cd00ae498a983c2fb030e0c728e2c05b238947d606d805923e94a6622d9298a493018c92451b78d5e46da8bbc08922ed45be044916ea2e302248b8515f809a457a892c0652249100e0458402815f021405740ab810a02aa0f8c06303e1101604584048813022c20441f980c607e20fac06303e907ce03181f283ef018c0fb42238112088a10dc08904350876044821c843f022410f511b8112446a110c089044112fe34d84be879301941e4411d80c20472054c0850151029e04280a6815b0214056411b80c2046a08cc0610231174e34c85d2898b1a6c26244c18d36130225ec69b0979130e34d84c28d931a5c3645117810e445a0a8c08702a1053e043814e879701941e543cd80ca0f321e3c065078d44fe1b7913ea227018c889523b88621b4205bc25f247501d605b80752567497c78c5263a4c601aa93ec05b00d600cc07a4075816e01d43bdd25f1e1901d605b8075022d) (q (ReplayFast.packedGroup 6 0x364630181da848309049c293871b2235bc773804726d64e426c8c241270e034c236938500ea4d4499f804724de364408f9353044a029c0558171265d3646937804708da4e4411280a70156055c0b8842d08624cbc06993931b214e5601c806a9b233644368533f82fa034c0da8081010a4cfc096811f1e623b5403082af023a137c2718f331e4e114c8e385d7016e3cd299fc0d303224cfc0249353044a029c055842f02e94e4e01c870300d54e3e9b786fea673076c3159338a71700bc1d0534f90021c8437f87b727154cde2758f9c8e2f0f8c0384241a70a06d496a8075270e034c1208dd71dce011c9378f3f023e4d8c9148f9f044a02ac9c989c884834e1c9c2807526a2090400c80470092472499f811f1da9090606981b501024cdc937938f025a047c6b68f8b0d8e4d3c7ad824105ee05c419d871722a54e3e0da805b271e27249c8822501564e4e3169338a723034c9a9538fa6c605f40698081207a3d6c9148225014e02ac0ab840d0e0611e40358071208200e41ec83e3206240dc81f84b909ba4e363638534a66f05f4069805b0102021499b812d023e3cbc7988ed500c20abc08e9377098e138c40087211e4e1bfc3db83d9271701bc00283b8a66f05f40698191036a016c040808510b24e2c4d1938d0406089499b538d80b6487c9bb9264a71705f4040808502ae029c9bb822524714e2634b86d0a70f01d4275879f1f394e161a48fa2a707133c08953818886112c9bec0c304be430a9a8c075069213ac99a937d01a605f49a8536b844a029c055817124754d469b58e3d1ab2011c9a88df3048205c49c09352a6d735640238085036a016c040937f248a49d41018225044e029c0558df302e24daa9c0c225247602aa9bfc443088e112c7198e4300ca4ca29bec04722514dee0be87650ece487c90291f90e9a49940a0819f088614ec2ba8e410db2162c72184c708aa043471984ef1b954de6263858aa6ef110c797844b26523cd29aad35506714dd626f811ca68b4ce44e4533b86ce0f3a378c225015513ae1a481b52676033c37884eb26894c069179300a6df06d48f892352687079c1049333852a1da617c833889d71bc499d834900ea4dbc06781b500b602043b484eb0f3e3a9c09881251d7a39c492f80dd052a046493991c509c63afc8e693331d6d13ae0da87691ac2033c9b18e87009a4d0c9a0925f01ba0b0c15d8295023247148e6870700d601c401c8eb106d613ac75e84db09721a542e583a289d735841f183db1d763adc22d84eb22914d0e1a6926f1ce24d0c995537389de0f3a9b8c5d5079e3ada9b7c6f126760d240da8e630ed3033c0408229006a1da29b6c02b003207627fec0811dea016c09881251ffa3d2c06e925d023249cc14a84e31ffe47147fa818925ff473499846f18de20d2499d8ef5008e35c406792ff02e24d4c112822701563f249b5c6d10c6e076a97fc0471ae2029c054824125fd4da636382f0a4a704fc92982088483012490880a901fe0904992c5690da135967fd844b0892400436c8ffe8de34cec0678349036a020403a93250f3e1bc46b25367a28207826b2c0cf1e264d640928efb1daa06b46b28049034e05bc06781b501020cec8a986d1044a4c240558f1f086200e4797936907be0a5403791d323894d96915806ea64b1e7c9b2804926ce4c9411291bd014e05bc9b591cd0e0e4db46b2930aa6d701249928225237a4daa9b6c0cf00d600e478f536b836a079c14a932d1daa4da692e802b03b14c9606792cd26494d9e2bd8f12a6cb4d8c2bd8efaa6c7033c113929ea67f4cfc1138efaa6c31bdc3c0533f819e4a7c77d533b86924cec99f535f84520324914533fa67e03246d3935da412398a9a1c29505d94cfe0da933f2686369a9adc4471fe94d660da8227260a080c16d9290a6af0ce435a935584be1b6a9a9c1b524514d460da934f844e48a299dd33b25aa15ec6dc534d886202aa9a5cd890da14d2686f932d1f114d1e35a86daa68b39fc9a1c22924514cfe907933ea6833a9c9968e70a67f06d49549228a67b0204982915304523a1a99dd2d51bc94ce60ec81bd0c494cde055856d02e94cd696a8db8a6670624998c45324894cbe6b6923b1f114cb614d932ba38a1ca48fa532984be030a98bc1710da1483626383c6856320d48af80f50b92038c34a82b10d8a0bca085c0db02fa1c3c3858711240a1ccc3a6810b027e067414a82f910530cec19c434990523f540698075262e37fc1a48e8f0452056401a920d01320d1c3879057245601ac781811f24de3d921a4c0d302fa0d2482b834702564c148058049264a08949948157014d4ca60959327868e034c37a53258102098c8a9877900064c8e915806a86933c0c9378f65023e011c0698349044a089c805921102ae1c0c0358071007241a49909075085a02aa990c3e307b241dc837931f89724c762e892f786ce0e8a381c11f0e05484602380a6869305f4069811f24220a54040834900d6000c97b91528693034c383877d0692098a98dd27504054a7e0d9803704064a7c03553198692498a98bc8291faa4b547478159262d48361148081241a000c8a953179faa034c74782292626483c805531593924c444d75313807606cc927c099249e080a988c62f048d4c1604082270366454a414c8291e063a3c9048dff259a00d40648229260a) (ReplayFast.packedGroup 6 0x3a5a23cc09f08f203240678e9725aa382223cc0750692090404f8fa708f21c9c74b8763016a062484f90871c1200d403586ff23e21eb49758f69022e079c0088f0701ba046493984c709de427484b83db07711d8e02d807f210e382401a806b0dfe20049758f691d7e1d8c08c4ebf8886018475f909f08ae428412f885b01853afe2779097088e1154958909a822f0a5408b4727813e1c9a75ec2c305761a526c4c46726e520be12f91388e07119c27783cc8deb16ac31244eb808e3c1a23cc09f26b90ac60208f06834718a4312409f8692090404081b5034608a406482030eca48bc04f82b11f56454c16d91c485630d240da81a304520324040824109d605649a8924700660ac41a39152856344a470e409f869206d40d1822904061d949178241013e3eac8e2829505363cfc92f8ee6813f0d240da81a30452080c93a87130ece1d34064808100b60904275817d02b2067c922819d013e110c1a3840d08e211fc86f41a3869209041588e791f56068c37a933701a604ac9ac84788deb15ec77344799bae10c69078f9e83470d2412082b11f5639e40da80810862034c1a3930522a63e7c112804908f205fc0c18f3f1f7a3b9c6b780a70156055c0b881a324763ee20d1c0dd24ba49cc14a8fbb238a16643ad874d034511e60698347036a02048a9822508f23b9a218c2b11cf23e742bd8ee7056302041a4805b048213ac069817d05623a9c218812f02423af47388e6301ba497408c9273052a138c75f91c525fe3ada218cea7036a034c1a3933d02fa4d04731804d0862055c8ad4431a64e3a9a158c4eb02fa034c040834900b6090403a92d5056210c4096812b023e43847898f7301ba497408c9273052a138c87191c525fe435a218c17d01a606d4040882f0e0610c41a39153044a11e61a3804701a6029c0ab86f488633dcc9b19025008e06d402d847921be4cbc6c480ab08624d2a6c4cd89068511e606e804701a602049148225014e02ac0ab840d08f2438c80d927321c1406e1f1859900e248b40cf4703a65a20bc02380d32036438492a9391044a029c0558157085a1c0c9ca90cea4ab4cb40be80d30102016c86f9391044a029c0558157081a1c0c23c806b00e2438c01c83d9219e435c8f1c36709ba42c623383c6a0374cb4080882f008e034c9a98225014e02ac0ab870300d601c401c83e3219e10b49a4482fa6c605f406981b50102016c7898347265a454c76a8efb044a01840248347010a029c055815723c6498c9bb8039085a3c7a158c17d01a6020402d8e1d056204bc0908e3f1b9636e406e925d023249cc14a84e31c82471497f8e328563034c1a393051be601240be932d1b964c9c0ab915b1b71090603a8241105e413c7d490811b063a7c0da879f1fb605f40ac80c72626406c98c8e13267600d492382251e1a49bc0268f6b01b6076c2e882b1216242fc1f0806d018e495438253199d3e3ea47ed8159018e4c4c907901aa62708ac989524f8b921a52923c035018a493a417c24100ea0d2492380d3105e3e9c73c81b50452080c3b2922b1dce49bc79f8e2b1bae00d408f806a9c574824773482f9c5620bc74b9319023e3c1c9378f68a63300d40ac817d26314c5613d82fc905f06d4417803526a120be069807f02fa398c9378e7101b620bc01c8eb1023e4d8c74385d103b6089498a482f823e06d402d806b0dfe1c8c8f888010dd620bc90e844306ba131c1db93709c5738ac9b5ce0926bb482478352a9882a026a715d2a926ba00cc715912926d54bce9378e629c574d7401981b501a6048c9798da71b7238fc1148159007a080c715927509721c4c07d809f005a10341cf535d836a4d449ae8da6a7030064894535d836a4d449ae52558e9a495299cc569097d4aa69549338a6d7372c9378db8a6734dac9378e7104524c52954d38100664cac14a81b500fe034c99c8243255226ba9c0d32b052a06d403f80d326a2369c9b581b500824e04743933985da272419d9153044a4ce29c0c1cb044e090c4d7535181a605649a8536b83224bec9afc17313454d46114924ea48f0d2412092471f4e39e40da935ea48f01d4275879f1fad0ece241936086933e8c1a4904a848301d496a8241209e3ea48408e130f3e3f6c99d9247076642f298fc4ef078d495693f819c85631b1c17b82f305620cec14a815724a90ece99d80cd02fa01fc99f931f00fe036c1d9533f836a016c0198039216210b40558225040648643b2921f0baa48ac932912d00e20ebc85b43b3836a016c03586ff0e4647c440086eb021a0ecc90e533b823e4c7a923c0cd02fa491c98fcf6b24de3c32935d14103bd491e06d807f26560a54935803921624c7c37f807107c6491c85f531f80b61c8c8f88801021a48742218447098e175499d90b6a4d706d402d806b0dfe1c8c8f888010dd6043490e8443088e0d7426385d524d5470e22d847e8ddf19ac36843b5a702111c03290b684834b5403a8241209635fc7d38e0900b601fc0678f07008e49bc7b4818501b615ec7eb931f21364cbc1da91c320210ed608f805b03624a2401b91fb0dfe1c0437784430e4647c41ae810d03d2131c1da85d5079e425a98fd26f1ed23e9c0c2804700fe4cfc08f880123f61bfc808806b00e200e41ec83e32122425c98f909ca67f112c22490a10db2427a997c171085e02a298dc2252635)))) (q (q (ReplayFast.packedGroup 6 0xdf462c8e251b4e379417d9277010a1d641048dcb033e1d9c90f806123f249940a184430a7615d4720914f018638cc12984551c8541a619d924ca09f042c0da8075209e38946d382fb04121d9c6dc87a102d64282827c20518b3042c96a8eaf24ee39c40398e62840b081408581b50102016c62c8e251b4e0bec0c3808504121d9490f920524ca1c642218dcb203701840614c59821606d4040805b00be4b5475782fb030e082490f92650886030c18888628f473dec3b190c88f3b061c0c28f7a840b055c085807504a608143ce8e251b4e0bec103823f06221e8a3ced2d50e93482497d437d830e05f47f5420782ae1be405380471b71081603a81ab036a0cec1368351040a3abc75382fb030e0a5c90a8208840b1be47128e1d052e4b9a085d04b00ea3e8c9708dff040e3a3c102879d1faa1d240be837d04a2031401a805700fe199c83d8275044a491c04c800f0e161ccc400814108ae115429d907920de453c0858f648e9305f41be80c5006a015c03f833b033a1d2c3a4874d2456489c036809b209e1c723cec07508de0812337c66f0da111be1a781ac86fb055c0ac8e131fa908169708dff040e3a3c062803520963e8c03a906305f60814989837d20161c2c37f8099013601b4112840d1e0611bc83a879d1faa0b0c19d827513cf030423f479da5c237fc8259063040e3a3c06282052626402c01a8fa306fa1bfc036870b013602641128f0308de41d4206818700ae01fc03a847f0182110c13a871d0f423ea2237c04d07be4c8483442059f46418c0c3904b05f64b846ff82071d1e031401a805700fe01d40ab81591faa3c0c80d806d2102402c4f3879d04ea0894102921f24ea49943898443104a1034237847f20e91e767d18e8f1e06013403a81591faa412c83182fb1f520c443ce921f041208140d78225012e077431885d10ce2199c311843b18b1279e831805713ce42867d481a493cf418c0c382fb00fe1e743d091ef243e1c7410489e7001e14ec0a25081818a015c0d9822b0412487c93a92650e262094827c46f0ec1406e0ac8fd51e06418c0c382fb018a015c03f86ff0e6648d43cd8801041208140078225028a14ec4f382751f530cec1a89307052a497c97249e78886094c83d845720f2451436e47a38c46279a103c075010a4b846ff8fa3209635f43d18fd5019a081c786906304a23ea401b8039201641a4781924b1fb74c2498b4fa9819a05f402b807f24c601ac19d86ff24561c8c3998f6b1eca036c8569333027d3dae03080c308861ec2786c37d0dfe01ac000800318010df617d8733246a3a7c0078208840f033402b807f02ae492c781900b008e06cc01b80a7015201ac11286ff0e0248d43a8820703a204e409b86eb047e35f436885690aca10cc58c837d20d13afe9258049047605bc04f80aa8f4749ec3d14e9f85f6061c09f47a380ea3e8c82592e10f46418c709c34f03491e8e6ff924b201600dc17d87a30eca48ac03580d10ec10d2678191bd008e4cbc1a44d8384fe0c4a3b0c67120e911e613a8635049111c612892d0876b18cc88f4349847e1b42161c17d0ec109061af83b8822f192c06140d3898e046204fc6330da101d6120809f209e3ea484090a700b601fc03a80d31c2604ac09881251fb642fc7b58f0d0af6497c06e8e9f052a49cc08c80c5238a430427191cd03124cc485b4075813e3ea403f9081209e016c12090a700ea045c709932d1ed611e47ed817d019a0b0c74f803502b201ac37f87010e0a2004913874d0886026c0cf840d08e211fc85e42c3810a03340be806100fe016c1a490b70586200437f806b00e24cfc1ec90bc86930214066817d00fe016c1da90bd267e02dc03590c30dfe0d2440043b5819a05f403f805b076a3c34922880101ba473437f91c500e20a541f1811b09c642fa393c0dd023511e6840932d1ed611e405980d1018a42f474f8085016e430c39390b70ef7175c3bb4727810a02dc86190810e4e17543bbd21d0e9f1d7c3d2863e8e4f116c6c183c9079a0dcc1b884f30d2a0aec3bd447988f23a7c01a806b0dfe47c48e282950ef511e603081b500b6021439385d508f2430441787032186175c85b4479810a01fc0c484790886115c9be4479a4ca487c23c82028e4f486423cc225237a3c321a4c0b508ae4cfc860806b0e061bfc2ea91f1243902de03080b68587110c22a937c822f027c069d2091e19027e12080750692016c04f8d7f1f4e421c03f80d3022e3824067812b026204947eb909d1ed23c1c2bd925f01ba3a5c14a82c305760464939803509b6138c84f8695212e062422992451002473437f81e700de06c41ea9011212201342e484b905630dac1d14117a5aa3a5c84382b11ed2045c8ab42b18536455a069c3490482027c8438fa708f23f5c0be8347056238240698e970de300d40ac926281a7016c03f80d302fa0d1c9758f691e0e1c9c84d84eb0de11c9e06e8777213a49cc84f844923b11bc6069872702ae0674931874f00721df48488263085a1bc2393c0a701520894216826321221de401c93228563421c7eb83471f4e05f40698ebf056205640ce92b50e9e40443be872723c206bc92c47279f4e3f5c1a387270ec63da414a8fa71fae0564046925d01ba4d7a75fd2d51d2d1d8e14d91f48e4f05f4069872b0e461df43a38263033a08940ab81590df2) (ReplayFast.packedGroup 6 0xc6c37f88010886406c0da92350406089410482f90e0a1d348f88723238a0a543ce8e2b2142094402380a702ae20a40ce4e2b9e964bac7f0479d86361bfc2bac1b5246a080c1128251069609d218dd28904a201ac038803300020c6c2ba924b047602ac3bdc56d0c661b4434c81da8aeb02140da808100b642dc7e48061018615d42218157248a4c6c053431b84a206d4040805b0696493413a8efb044a49bc10192191eb61d9490f85d5240a49940868443075e131c1e69036828709441a7938f069e094494481b50102016c9268275044a19c43338203207a050c821407780e6042c03a80771f5e1dec3ce8e2b06361bfa715ce79006a01aa3cec07300ee01d4085877b0f3937ce01580f48f3b3ebc73c8035036a1c64957806b0412080c79f86ff045647c47cf91c5052e0c647d5879d1f3a498c0ab92971dcd1e761a889b68ef73ebc3bd81811f3a0c6c37f92891f3e492c0b58ee6863706d48f89235238a0c6c104477b9f5e1dec7ce92af1e7e06d43ce8df30dfe1c148f892350e9a471494982089be74a240358f9f006600e411d8fb318b34c249a2479d8102016c0ab924b1f3e4a7c94482250dfe029c8f88801003a48742ea879d10f319c47dc479d8886111c2248fb726e63ef23bdcfaf036a4b0c7d58297238a1d5c90f8203044a46f47734759806a0f7c20a806d24b6026a23cd2fb08f239c40ac8f4a8e7319b4368447982ae4a5c74381591f9110d63ac925e80ef01cc085807508f201dc0c3879d030e0df421a873880ef01d4085807308f206d403b871904120bec3ce47198102016c3b2921f245648bc932806b00e248742218039006a0ebc2ea8eb122563ada03bc075021601cc23c877b086a1ce47f580771e32011c05380ab02ae26dc38c902d104627240de862d0c491c6694487050e9a49fa03bc33b0e3201dc43c8eaf0de23faa43cc1b505f63c3497e820902ae4bec3b2922b24f901de19d877b1fd601dc78c477b836a020402d82fb1e1a08240ab8765243e492c915922f24ca4a240358071243a110c01c83af0baa40c489590368e330cec1a887190ef61e76757803500d61bfc8f891c5052a4aca3bdd2e7052e0a5492f8f128e330d4419d879d0e321dec81691bd044a4a7a3ced24b0476012405589c90c5a45cc312477b86763c6438cc1b505f64b9c14b8209204a1d94915928888f306d423c8f7b05f63c3410481570eca48ac944806b1eb600d438c4479a5d61e748eb829f21920a54176833b036a11e47bd82fb1e1a4b9c104815725c61d941a8922b1e964a243788f5b0e33492c738447986764bac8eb829f21920d447f58f190de23abc03bc077086b089411d929f205901de6c68047014e02ac0ab817124c61b4401c843521d901ce085807500e601dc103ce2b1bad081632d86da8287487c225926480ef11e41028de502fa050c6e5806104a201dc6d3815910f101de0be81b50102016c0428575018601dc103420588f2050c6e580611ab209441a782050e32369c9898df304ea08f43688db902da06923a4c6290da11c661a78251010a030c22182c30312390441784671c861dec7194205869e4b120a1c08100b606140a18e1d0ec6452c38e86670ce2390c2258e3c8287036c12881b50102016c1a587191b4e08146f28159028508161a582048e330d2c06d8251036a020402d82051bca1c640a1d37b02851c6604281851ab206d4040805b040e089411f8db90406011c90f926526fe38f499786d0840b4b141024143828609d223ccc5908f21c643a49313209d1bd631486f4a09f483c7e4817d00be094443c8fc88e930234827471988f206d4856874900be1c6485fc017225142f69ad8ffa8e3310c412881b50102016c0618443100249943a3921f0412080c17c82250e3209d48fb8f4aa16f3d6c99690248e9302343a450ad811a09441a5920904ea4bec112820324ea1c4c04c803d23723c7a23cc08d08f1428676a87631e2511e61a78251241e11e262cc46f21423162853c25106960abc19c50a188de4b5473f817d00be094482788798aea21e4840c62920f71924311504f82ae4bec020915a98b306d421892d51ce24d0406d8251069609d411282030eca48148fa829524124bec3b492528e33020402d80c308861ec490291f50ec60a5438c8fe08aeb020402d80c3088615d416147198186477c19c457586764772218c17d030a3d2a1dbc0e706250b0e0da808100b61ec4922922f24ea4d0a102c34f04a206d40c280db24a60be419c829523ea1c9413a921f028708941014077844a110c91c4073821601d40a18faf1bae01dc79f80731dcd01de773829f25aa39e41028f9d0302010421881b50102016c11582030eca487c902922f24ca04440f683b700ee3eda102c20502ae4b5473c9313086108160da92d51cf2069490783511f3e3eac1158203052e4a420a1c10b00ea050c10285750e3238946f282fb068a0b0a38cd313244a4c4c93b871900e6483c77d4719a41e3d6a2bac08d036a056497d8de51fd60bec1048765240a1c640398f4a840b06d410285751c4a0bec0c39277041236e46e5876724be1e843acc295064515d6989920f24123bea102c1b502ae08147128db905f608243b387a12141081691181b505f6061c10487670f42069419d83511f52067e18e82971e25050e08581b50102016c03a8205209e)) (q (ReplayFast.packedGroup 6 0x1b420cfc46f25863c640d681b505f608243b387a1030e0cec0cf474788923cca386cf8908923e32097c10b00e601d423c80791bca36e46eb8671025d1bc62b586d0825f05f402d80811c7a1bc470e812f024238fc6e580dd24e649747208295089248c2378ce3d0de238941a5926f1b96048c9288e3e8de305f40da805b040e11242238e411c661bc46e580dd09de0462378c1b505f608243b387a101b60a7c6008193260d050e0da814288f3042c0da807503a248246eb847903591bae35b86da847b1b4411e870c88f30d3c712837185f64a547d443199d5e4c4c816410b80e601d46be8fa325c237fc02b810b1faa04ac066812d023e415c78190771eca0374937927320c641e418c844308a641bc271811b078e0ade15582b706930dcc1b8869486333f540be8207001e06cc174900b02ae492c23c410ba5c237fc6be807502160344062907506923a3a085c07525c237fc0398f030632415c098812520ee3d9406e811909c641bc08583d90ec1042e03992e11bfe0c6482b813120ee04947b280751e06037493990790232138c83784531f4606242638057021602041038721002215d63db83b886334b0c03a42e98102479a103c08105f648da085c46f20c501ce03a8073021601e470480d100ed042e0398075040e034443c8073040e03140688075021619c475d410b80e6081c06880cd00ea0ba408585750e31042e174804700e6081c06880cd021601d418c8d710dd63fea18cc1b5237a05ac11282030eca481491791c5052a497c95c92e50f450ba6039820700ea03443388f2e853b116c1e44207840e01cc03a82e9053a1bc490483188e67123425e46f1853a4b546ac80470aea379406a8e3d0dd74cbc2d2c6d1047e4d322bac16b1c250a7699a829c8633369c0658318853b11bc14e44eb89d6031c06a8eba89d739fc0658ffa891320743f9853e85d301cc0e882e9091248246d380c71bc91226174807300ea4b546f280d5063319c471e42e983a201d408592c3054348240ce429d9dea031c73141d180f236e20cec1b51c4a38740a1c2fb052e4a44104413b8ca61b6a039c07300ea042c09d81431f4e067474b803500d607443809227013208940e78fd702fa1bc419d825104e9073e128834f04e90676783819d210e09447d38d7f010a073c0b581711fae0a74944806b202200e49859090853b05f403f805b0dfe48ac39187631ed63da20e8cfa702ae073c74b81591c263f5a0e7cf07033a421c7d38d7f09d6492c05380a9202208fc94486ff0e461d8c7b480dd264a03f20cec34b04a23e9c783926f1ed2061406d81cf1d2e00d403591d50dfe0a5439981d10696055c0ac819c839f3c1c9378f6901b606141a582d304a201fc02d924d008e40440d880372512475437f8701052a0a8414e87230e661bac3a8810d0912073c0e8c769027d073e0ab80a7044a073c0e8828d0b4a4d820cec1a51fad050e09d80731f4e042c03a908d030e050c843829725d615d47b490111e0e01340ce8e97006a0ba403586ff0e0247c491381e7013206bc91f42e9a54a497a0cec2970aea404411d924b237a055c7eb833f24c6067400192810e95050e039810b027601d47d3908d030e4abc7b481431d2e00d403586ff0e0247c491382e901320894783925f052a15d40f39011035e208a174c15702b24ae47eb4143a11a3e9c0c392af1ed2050c17489b7062226d418c89b3056e15d4808924d04a61b722bac1b12512474c0f342e986760d447eb9263006600dc01c9011212208ec62c414382ae3c1c023915a827701cc9b540778ce2426a039c10b00ea01cc03b813b028639e401a8251062e06d403586ff23e248d48e2921d0412080c14a85d504fa0bfc11587950f0a15d47d5829b1e7e4dbc19d834f1f3a0ba40c18fbd0db23efc2eb8fb709de119c08d802d079d0ba601a806b0e0a1e443a681a105221b941744143827635bc0a18fab0e8e1e7437f928900d63e7c01c924b1f663f6c773479d810a09448f8936f238a48741a7829b1f3a3cfc0c1901b1f7a11ac2338fbf0bae3eda3a3c0851ade09443ce86ff0e8e4a247cf8ebf24963e740ab906903391e76040805b23e220048e284430536406c79f414384a20d2c9268f9f04a24e3c944413b828606240be81b50102016c3ce846f086239fc7ff803500d61bfc8f89235243a08242ea813b0dd61b641ae90010bae36247fa4d6188ce0f3a3cec79d028606140c48251010a3584721834f26de1bfc0388d6d00c2406c6ce847108ce366c1ec924d206d36768208d9d1d7d35b685b8d6d1d7d366e81e8d9b1d7d390e042818902fa02d412884311ffe018480d882f08e2119c8008ffb1fea175c1ec86ed24393586042818902fa094494486ff23e24dbc8e2834f052a10c47ff901b0b121c9c77a479d828606140be825106964dbc37f928900d600d43ce92f31ce11e761a58251249a1e7c7e447198ce23fea18dc6710cce3aec2258ec08287050c237879d036a1c64101822504a2020402d831b0dfe47c440091c508860a546b0901b1c57009492e4d61844a0c6c382874d268238ac378815924fd0c6e035831b006600e401a8eb11ac2398c2e881dd0cda00bc1d1882989761b423cec1b50e32082417c82510696429c9b783390dfe0a54035932b006a39c218dd28900d600d4743414382860944042805b0102) (q (ReplayFast.packedGroup 6 0x3e0a70ec04d01f5384e2fb81f8827b094419c400788a21824065841101361c2c91a87a707da0fbc003801108f204f41044e098c1219026ffc0891baf095c0614dcb80b2480a6dcc1b3044e080a6d3c0e50235367626e8d9b88ce0f324cec4611339363618482570671362618491709aff0d540b686d09afb0c9413f830c9ae315b4052817a9adf16842e04d6d8906140c2534d65901e200a6acc4950ab503fe06f814e81f303fc00c80f898b3123c25e4c018a5a25ea4cec36f0791266e2df8993900e20521d3c62f0da10e761ce801d074d109e025842706d20e7a4c4c78b051525ee2b1848f097d259633d85be92a3123c2614943829605e2494c6bd0595244e24684c0911f205c3084879891a12fa42ac3950ba5206e8d392428f67084c18947a38b56187a3cec56507f615623c8c5670ee3052c2ad47658b5e16b40184763891e15623aac26f01850c0618089888ea31954061470d842618822c1c21306191066139867286031d4442a807b00fe020c04086e9125210644cd86490db61b742b8831706520cbc48983010f321fdc2a1897b0b0e030a20cc6e5133a1a5c38686d10eaa20643fb807f0106160c4b2855312f6159c2b2888f083225423aac6e5133a1d5430189928b071ba4494875100fe020c04085630ad215ac4bd8951111e10642c186110db61b7433c867b0ae20c5c19491971225106603f808300fa206c40c87450f9e05742cd84188e1b020c03e870d0c6620644a887cf083211cc4a14761837208723aac0830102198a3a8c6ab0dca267238cc6d7061d160e04180810c7a19242c1470d8106020431886291326266c331c5a30c21169631a86d08b07183c4cd4553890a1512275c05b0f6a486c8e687b1001607a223cc08308a2200223ac085018510d62b2855e88630d9c1e343b7809602a21bec04d03bd0d1691387ae86830eec18dd2c900dd0b3e02c84cf108a1ecc08942b78d32077a150c5b10c3d08fe1a0924525e20c7211ec23d21760f84857423d87aa0f6c85a403f807e02a211dc0e524b9081e2c181d1892a15620cfc0e5029d067631d843e8287154c88b412f8d6a1b72085c36709de42c2063c0cb007a105404e4077829e054c076855880eb089c987407380ea01cc063904b00f238240858fd7025604b408f90871e0e42747b480cd1f4e05f403f805b02863a5c01a807701ba49cc84f8449025e1c6a0a1cfa702fa01fc02d8077008e0374939909f019a11242c9872110021f6437f812f00de11d401b840d202208ec055412f87b20f7c84b909109c612e49c6410b80f238247d3807f2586421c0988125213a3da478380dd023249cc271909f212e0624229823f1d2e00d409780c5021504be1ec80768217016c38d40d580fe016c0c391ce818f01d4085812f018e033406880c50e32035473c823f1dcd0356961819f047e3a9c0a1846f1d5d031e097847901aa375c7ce805f018e472c73c40d588f204bc03a80d503a248246f280c71b4e011c99792091ab2169206ac12f033a064406a84eb25aa38f20cec12f040e0674097810b00ea08f423782a0847b48241a88e3d0196485c6d3419d825e081c097810b00ea3cbc06592c308de067496a8e62840f379496a84ea825f042c02d808100e601d4097823d040e35bc7ce812b025a047c7d58ee71f763cfc06e926f24e63ebc7de8181059e3ee415b8fb708a649143fd86691f7e0c662eb8644856f138c08d82b722490b3e0958fab1dce047c79f926f1f5e06040968fbb01ba49cc7de805b010211242c992450e3a47343fc91c5052a046c263857e840f08f403a8073021604bc3388206858716e43b84207840e0d1418c805b01020b3c16180dd24de04648718fe121be0c6c0c1844909c6200486b87d307b24432161c34504a210c41be811f1ee61c341a582c286fb09440da805b01021d547f09245069649d410482f90672199c37542cf840e0d1418c82cf01ba49bc939831a868b04ac7fe431b9fc204b487042cf840e016c0408431059e49143fd831b023e1b643208f8e8637020402d92450ff61b643209000859f359408f86d90ea1081e18c837d036a016c040831b01ba497408c8295040e0b3c8798feb21ee04b4224859321ea200427187d3251e43ba103c37d24e613bc1a282071fd604b487a4345a17a04b4884844722050c6e21a837d076e0d140da82fb04121d9c3d0831b1e9510d67f5811f1ef50ede0da82fb24d2082218cc67100b606d43318319086a47241db90a6886b0df478c8435040d1d567fd84491ffd1d1e12980c2886b110c18c80611dea3cbc21a812d08963cc479a927304a6009406146639dea04ac78944358e8e3cba18cced5023e3bd211ec12f021601cc03a83191dce08f402d8081069e0d4411f8faf1f5639e40988125052e00d47dd8f3f238a03748e6927302323ef43aa84e3248a114c7db423d9ade06940ab816b02da08f473c93131f3d0c6603a867100ea01cc085812f033e11bc18c43718b761a52191c6630da10c661b8831886370a7c1914319834a055c0b5816d0636363411e8318863706d402d82fb030e081c600820901b61d9c3d0843504a609d41129247063510d621a87519f12112c7c74371836a016c040835106e243cc8648131024a43d47bd80dd24be49cc14a90f72602471211fd1bd02d6011c11f80a901fe1d362b4874b8d36) (ReplayFast.packedGroup 6 0x3e5a2bbc6ab0112021c30383a50aee46dc4698973111221bc0d381ff027206547cc4577812a009400b80870aee220409c81a701ee217489488e312160a6c7db457783fe15c401280170112069c07b885f111a1b6c33285910b2a3f621d2c025002e23544b791b7034e03dc43041fd921a07f42b6856b0c1e1aac3648571012a226c71580bb011600a400b8089004e021c301860103ba0f2436d866706b605b429884ff09020e9446f897d00e6218c29e8eda874b00a400b83a5117221442bb896690a3022c044857711ba254c7ff89948aef09f435385a7103a205445488931ffa23020fec6ab0ae21a5c48786d0826f022c04385670ab901ee03d84c70c1e02ec35586c90122162c36d81370d2e15ac8bd4137898e14c2049c56d075902460428025002e021c765856711f5023e8658f7d0536419203dc4c7017602442c5889b0c1e38ac0148017010e02541e39129034e215c4788107121601ec4468573111501ee0c4808b010a01ec0448139026e235442889770aee06547a28e6d1e963d240fe808f01260d948f2490b9e7a3cec0958dbe91e321c42b9887490af021c44388f110ae21c2478c1071ef23d440958dd091b304e4443cfad1e820a6c7d243ab9d5a39d414d8e90812b02e401381f08123226c3078e2b0116021c76586ab012a15742af85710902224c36483ad0176022c0428029002e022423f839f0122221c4b08949126a025c2398e991d6607fc1c088f081230eb428083ab1ada1f6c04887e7126218048d78952875b022c0428029002e180c1d184390cd610fa1d5c4c72001025630786ab0d921404765889b0d5209f40428029002e02243678565073e025449f88d9111a25844a6837f012e120c4858e9503fe263204ac5651d9600a400b839f017611fc7158085112602544438949126a025c301847312c60e0475940959152024626380bb010a01ec01480170112021c1e3847f073e229c1bf84731f6a3e0484990f91d66061406d805903fa0eac1d6809501224792487c6610db524363148f9c917b1b9445e490b8116022437a8625130a167c1c38905905624063f184a491fb02140128017010e23ee07d817891ef18c436848f192d21bd44b148e39102217404388d9034e06547cd48db8b8223464048786919f021404482731f5d233613c828c90c7225c0e688c090c3222c4be81ff10bd183e30782f290bf022476f885f02b23bb242fc0850112395a420c7e310821b02307c2d310be3f541a68861112e3f541a6869705a6218c2b58ecb0da2183c46688cf11aa490c3c388170c6218cc314919d11b6234447188de919b005c0138fbd0c72077a307c279051a1e1c40b88cd0c1e18c43198629233a2444484891511c718f42d183e90c15183e3198629233a22a430788c6919b24343188629233a25e44be863d116b168c0ff860c90c702140128017010e03ec0bc8567117209e445a886312163fd448748b5a48622f442d87890fc622c4441c51b234921860428025002e021c478886111c6240413d828d0f0e1e2440b87e3110603ec47d81790a36159c253848511f9220e34b856b1d961b4447e86330c5218d48ce88f7120a2334307c63d07d207fc307485f90fe220c7658025002e03d405c802703e20b4c715889b116a217c4314ecb8116021c600c5631f7d22d644f889b1106009400b80f5225238ac0428089010e3b2c08381a720163b6409c88b5180222e2805c1950246047c4b9852d1b79220e012801701ea4044430888311f6069c80589009d973b2c81b834d1d9d4046458887f113e009400b80f50172009c0f8912905a638ac04280872022217c0d39037117204e46d5811f1db140de7628e4d02b23b1a765cecb05f63b1276ec6a92341217e13e808710be21c414681390f023b1476e8793053e0bfa800c875200225ca808c27d004a005c07a82d3034e404443a88eb051a1e243f18fa312e640b62418509094d404613e82d320220a343c487e31ada402c7d1886ea023217c805c51b032a1b1c77c50018d52041c28484d3230e129a7ffc38703fe0fa48484ffd8b4607fc7fdc3e90c213fd6242851b1fd7129c7edc28d1faf1e2c3f24fd5810a009400b808725a605ca7dfc48f0abd3ef60428089010e090c12483511f771b3c0bb4fb98ae21b7a2eec5dd0d293ede0438edc9f67021400b8089004e1b4415bc2b704913ebe31a82469f57205c3cb4fa9901216fa76fc089010e3b7a7d3c5a30b813e8e04580871f3f12542c285609f3b022c044907a9dc3021c77049218dca24823aec75d05453e3e49786e913213e3635786c89ef719243394f7384aa06fc0f94f6b849e3cba7b4c04b01553d9658e8b0907022be27adc46722913cfe3c982fc9e6b07140e386949e671a540e383129e6302049224f2f836e07ca78cc44d06ca0efc96083f09e2711441b285d7077d3c3606d8dca9e0f101420585651ab13c0e041844f10013bee0c787b09c8f163c2cc8e468223049c0884ef58b1a15fa773c309029d3b5623483cc9d8309341198ebf8372086a75dc251069e0ce2721c0611c853ade24a87709d63168c2e14eaf9bfe030c04383129d1f1f7c40a4e8785da1b2273fce67024e3932738c6270c5a100a721c06509ed390623486da8637111c1ec831b077938fe26e83730db617b41e44e3d806a104404d4e338a7a0faa712c3e307be))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebe068806500c601841ef80391e823d7c82a811f088e0d7c7e88eff0772069c0b587af02ae3a2c91392a89e8300e41ef80d100ca018c03081251ec601bc223835f0dfe1eb41dc4f3d80c6017c00f801501f636ba74cc3450135388e01180150b9a0e8a493c53110d5227631c86d090d7229402f886b10da0194030912f0d56249c8d68e991b9e38dc1e88e2f0046005444e86031c453a668d6806500c601841ec8f411f0e41cc1a690f1053e2262493c1ad1e82019402f8023002a38dc1e88e2f124e18043018e2310ed249e0d6805f1bd2019471b801f002a36f407d8f3d1d320ec44938601130d249e0cd8601124d3d0642c806500c20f647c3811f1ff121ae355886a9e7b1abc79e493d927a140c28b8936927b24f428289709c934d841454e39826e35ba711cf3d074521b64368e2290fb3d746fb811f1f9921b643e86ab1c7221ae4358f3d10cb219472489710a4a24da432c87310ca142c4364f3d80ca018424684fa90d73cf4439886b0a2e219279ecf3d0a3e146c49e4f3d92be14944994e399e7a0bac43e806100be38e46e7889d00c2017c032801f002a1abc27d848d01f636f271ccf3d10fa0194030801f002a38e47a086af09f6123407d8f369e8301847a08f909c7338e443e8697017e3d2c7a2806500c2007c00a86af09f6123407d8ed69e9702fc0328061003e005423f866b10b2047c7a586af09f6123489080fb1e9b069c77c4f4b8d2e02fc7a2cedf0b1538e679e887d00ca018427b8f451f2638e47a0c2eb113938e643e8f4500c23e4c7a08e39035a401408f88589e931eac1c44f459e822164724c50f117538e6032806100be39246e884cd1c713d0643e806100ca13dc4594f3d90fa44ba778ceed1de236c479dc1211b513bc60308eed00be36b2776ceed0256047c7664eed9dde04947634ee183da1ca40894edf817e11fc2b286ee9db712dc3684ed9817e3b1623f883d0ddd22863688015004218dc4504e9992e2066c48e487d8d8e21f274ac32906ad3a462b386d09d1b490c3c487e3205939d67eb92429c57018c030833304fe0b4243ece6f10f9228631d81dc90fb21f48db8697017e1804450847f0cd64c9245bc06500c2017c7b88e1b023e3f7a450c06521b222840d68e2b10ef21dc43283b110d922860308f751336227642c88b3020e226243ece6f00ca017c01180150c060e8c43e90d91c3e43441ea88a490fb1aac30186010a621a5c332919d0db6135c2c2887d065a228243ec66b017e11fc010801f1cea0ca414486950b3e45cc45688b71186226444e887d090a1a9c3f84e758cca22860d688a110b139be736899b112b226442c82d71129228601180150746019403188bb114a22b445f88c311420e0c0cd8ff31fa6175c7f64e6d90b2228417088949c57018402f8e2b1eea387c08f8fe29c57018402f8e2b1b9a04846f34e2b825604947a64919927a1ba448c4e2391761ba44504dbf8c06077a4cdc06300c20cb41634995890635b48c3917493130494974497d8dda07a24bcc4e3023125ce0d881e892df03ec07a89698ad612f24b3d3650fad258e00e8023005200bc88a84c092bb450c1e4495b88d20f224a9c5b10c4d253e1b48402929b1adc36e494ba36a07c23e3c3ed0c7e1fec3e349498a7a05124a0c18501b6044a49dc059031a491249cc497126b0ddc34a491182ca03fa487c18b0225081e2b283f3040d1d3e3a781e892170b8455d48fb873601342e948f18d2a239e232861706ee1012471c8170c15237e40b87f491bb204c3c048d982320b42421c78b10861b0246ac06303e6009c06147f184fa04e48c6415d8a821fc40ae48d38cc2467245cc64f11531acc36d488d891a222e35e869491130e0c25587e10fca20243c585c3051f19ec1474887870622062d185be8ceb19d433b8fea90ff1adc19686de90e312542ac899d09fd21be1c085be90c31b3c0bb8175008e02aa42fc5a10b7e105c42ec7cf1015215e35e84f490a31e14403896505191e3e2d1899b0c15183e40188130c15165631d80a5048d15de86a8e2307aa43721d6cdf920a60f5482a43ab8b460e962e081379312203204ac8cf00e701cc44f40938ad21a6c04f4073917a01cc465408f8d661e3a03dc3170db901ce3078e2b1136025403d8073026e023c458860f1c56226c04a807b00e604dc0478029002e024c1cf8893075624c430183a5070e25021d5c603074a0dfc1c1894e874b005c013860303ba218c0fed0211eae0a6c804408f8176021404480871d9615ac8db817711a6162c1d5888710de239c16b908b05f608a4047834f215504de039807b0c1e025444d8e2b026e3b2c8db81fd111104de43f807b0c1e025444d8e2b004a005c09b80f710a204e448683a483fb02ec043896f0b16236209bc60f012a38ac0428029002e3e8c469895b127207f44a5809706fe0e7c09b41fd8aca0eb209bce6f1d460a6c746407380f602ec04580850052005c043857100e63b2c7d1855d026e234c4b9888912b615941cf847f129624e404b837f08e63aca039c07b1136183c715808b0052009400b808903fa15dc0398977111625bc4be91b70dea25740d380f710e224ec1d18979032a0e0c7784073812a022c043808900e6009400b853d0b2a03dc428c0871f6e3b8414d8ec48b2b005c04391b712e6222443781a7225206544858f9b0536) (ReplayFast.packedGroup 6 0x6b40d3834d02c236d20b6c06510d60004866884f1ad23c72000c00112e20f641ea886b109e018433b87c702da047c6b48f8082db3d5c6b48eb31fde40cc0b688a08cef01940308dd11b0a3dbc76c8e2280030f641ea88c908a621ac427806500c6017c02a8d63031a133c6b58dd120a6199433885772146175c0678677000135ae427886b07aa0f644b886330f8e3d5c3638f0c9ad33d5c3638f009ac701847b78f811da21b1c0308d691e0125c6427886b07aa0f643e389711ac61b1c29a84b71eae01846b586ef1f0135ae4b88faf1191358e1ec886b017e019423f8dd092e30f641ea886b12e21f1e6b187c71e4125c6464857107b20f54435884f00ca01844b890d10d8e14e4257c4af0d6a13fa4b8c0bf08fd22ee219923290d721ac7b0884f0046005489d84b51b5e36aa435cf61117621aa4acc7e50f160a4a49ecdb11e220f6478a48bb909e019425a893d11763bc4788493d80be12d47788db09177008c00a884f096a0e7c2b6842b003e0f6407e8f1491671a4c34684fe90cb219470d83e1219921961ed83d31c31213e459884f119215c472180bf08fe10ac45d886500ca017c6de8f2b07aa3c8a45dc84f116602fc785847e9167213c46485711c8601946db816d1166391c49e91051ff2164c45d493d80ca018449e83e107c643e47c284bb09962562459c57102da390c02f88b3127a0f6c1eb84c907a6256425d8e2c916715c4721806112e20f647d78f9082db05b40d3484f919215c4721806300c2017c0108fa51ad63de46db88b31d86114c79e8e171c8a373c70180d707a2133c717884f1dbe24ec6fb91cd0362079c14f8e270f3e25c279ec5711c862192761c06500be15c472180611c6a38dc6e4858d1f3522ce2b88e4300ca01847618f3d07c622cc7c24f3d80ca0184010910521763e1c1ef844921f63b7c79e8f411ff2164c42991fa9d8715c4721806100420f541ed83d921fe3e448628edf1f6e3b0c8224d6b9ad63ed41ed8f7c9ad701940308fbd1ad61bba7dec8c90ae2390c45980651b321bba7bec3d51efa1bba7dbc45300aa0634267884f0003033c4008dcb0dfe000403548b3899622ca7dacfb51eae1bba7dac8c90ae2390c02f88651b793e967d286711b6f01946db8fb51e560f8c7944fb587b63c7e1ec8f369b6f019402f8f1f1b6d3ebe26788b29ef301947bc8faf07b63ec61ec90e49f5f436c7d6c3e321b13e967ab87389f3b365c1ef8d8e92e315c4721806100be37a47228dcf0b26133c4b84e478ae2390c032806100be378c71b8e471b923e6e26589709f3306d48e34f97839a0a4c7c9c8d10b893df67b08d949ef3019402f8e1b1c420f5c70f4f7587a638427b1d22f03d13d8601180150d361a641d14f57803e005434d80fa9c571adc7154f519fc60f647ef4f4b9fda0f647f740f781ee3d1634c8637223d3d0603281a7035a055c0b5833b256a3ae279ed03b07c640e2464c8c911753c9636086f7106d3c7e6de83d71b753c3676d85389e033c0429c4f0b8ad23bc2782c68f0d1213ea780c4b70ddd3bc600f801501f53ace7f781ad034e0d440b5833b02ae42cc95a8eb29dc71f043ab4ec380c23e4408f9003034e06b40ab816b06764ad47614edf8ba20df2764c783052539b62b488788847108c7304d638046005434d86990746358a3e3c0bf08fe19c43328e6d1e4a3c2c06787c71d4a3c7a3e3c0631e02175c22a80611da202fc23f840d0cd602f402a801f0042020c1b287c70c0e1824782821d044a47043688edf030a15b40a88ee29d4b10843774e6d88561bba711c11f1fb9374e206806500c201541ea80391ee23f7c85280cd02fe01ac37f87010e0e11e4913877d21ae09ac211819901363a926e8d0d91b8b0f5486848c98f5e1b94464467789d600341df44d18cfa19dc2684db5a1d64ab47d84daf8d3223da6d5c6d10c660e824cdc4330da1249e1fd861e920702fc011886891eb061478648958dca1ba449648779b5a36840ac8daa90db07342e2486b8da2008c00a86330b9a0e82434c6330c5210123d7c05f10da21ac3d786c711ea240c493852d035a21a41ec83d11c3212e444a860110ed21a6363805f0d2e019470d88b710b221a449bc4b50da1249e032805f004600544938e1b1e822162493c05f004600541ec83d11e82386248cc8591c35240e3d78e6c91eb1ebc48c48c38022000c1a048bf8b4216fa456c27306b521661ec83df21991ebe3d7885890d321cc239863310d11ebe43586c713361eba44cc06511320f641ef8f1c9133019402f8db707a236d244ac06100be3bc23d7c86b0d8e21b403280610f5e225445283d907be22640928ed309723dfa44cc065219a12e4788489590d61ebc436806500c6017c44a8dfd1b5e12e46fd83d11149225643587af0a5a225447a8899126d225643587af0a5a1b1c032805f1166226430089030762225470d4899820e21ac363806500c2017c6e88dc91b860a5c6e286010db2374c2eb88c28f5f1ebc493886b0046005430183a30d8e2294030805f113222b445f83831c320a6c6e3492790da180c43586c7004600541d188a500ca0f641ef90cd124e049403280611efe0f644524927804600547a047af90d61b1c436869700c60184011801f002a249c2638f3d0f5e3d140928ec91ec203dc1cf8e23223d3d160318023002a414c7a0c6030745)) (q (ReplayFast.packedGroup 6 0x30c12f8672a2df15941f9808b0da209cc3438245048e0c340518327018600840ef51578cca1b6a7a0cf4109ed454e35a8694942706640c98a12a21b1ae42fd50b5881611642205075a0ea2982856c5230a4e27fa805c08b097a12fc1b492da8dd7402c375910d215a42d4891d065210d4436856910d03f60f9c85a88b922461a7435a86b7228b451437286e7181a32546548ca704f2120c851c5a72145451688d90d50dd234f46a68c3f090a169c13c90a2a1ab328c65a8cab1936305424290d4a27709e48c55123841a02fc09d86df060a3aba88dccb70dd2353a886d0b52213442437286e7178944265fb86e91799440e01690f7803a03ea87ac01d03bd02fe01180bea1e7125c01850f18ada401205fc0bf081543b619990eca1df1abc27a50ed8d6e1b8a875c7e310151bae87086e104ae088c017840b08fa106437550e188ca096487050e38d6617ea870c223005e102a86ec0e502a1435688882790b4e462a866c8390f061f74146867d094d432e88890c9a32635b2747ce8f094d431609a830ea06f146c81b493986ea00b434b86af09fe24e413f925ca16b1a5c35586db08ca102c1ba837721693b267648838a18700c414390c189321a5285ec6ab027542ee24285532326129285bd18f027542d63558695060a1b7a858c5a11a9520ce29b88331db63ce44f7488f911e1fd2856c20d011609cc855840b0046030a855c47d214f1194339500ba01602941f9808b214e42ac111825704b21b82855c02103721d5412550a78aca052c891855aa14b1ba468c50a3903a205430850a18372174a84ecbe90dd22f02805d00b2139427e1d88f2aa13b15942ad909b8d0a1b4284bc2d51199424e16c88cca123075c2e9508d903a2052845ced91db5421e68e86e7191541ee67386e718dd41e63738ca89db33b644fe85051419264e4c985c0a0ef145c28c8ceca0eb06544f8506f85b241a617289b292b3256425550658dd21b9464950638a2e140c6354bd38a2e140c5e9504f837e0954111504b85e60d52821c6ab0dbd410606f80fca07b145c28c850319b140de28b850313f5402e1f98565201540460dc81dea017022c8059001a0021b42805c2571dce402600f80c2a00b1a643684f399df23cdc2c98f38a0031a0436f4fff8a32146c4ee4e3f89c238fa7f9c05125050ba60c382e89e3b18c478e42b78d960ada42fc38110bd3bee06b826a9deb016c77d4e6f88923bd218dc0d106350b3e0c682ce9093033c4244db58c5e36d204ec03b013925261698e6e921706244a442e785ce242a446c69b11193fb606592a88eb3032c3ac484b889a212a422c05d10893dbe2b18f6e9e4307047904eb380a23aca709c25d1c253ade2b38eb6904b031441247a38c561e8a6d5c5e11b553f6630c91769fab095488d4fbf9f7e02aa7e9c407080a123c1b484c28ee3101c202802f06ea1dc41104fbf8036007410e80c108093ef636786db0dc21a2c184855a9f6f175c4be4fb58d9e3ebe0a58fa58ab61a4c1894f9d81560074023895108113e6e235825901853df6346830c9ef307341184f6f8296390a7b0c27f05913d5e40385c09e83215c92f4f3d8c7a3cb6196894c9e53093c0fb4f27805600640ef4f21855207d278ec6cf0c6621e41ce4f11836e07d2738ce710c4125f6461897c9e1b06d40f64f0b8d6a12542c284f49e0316146ac4ef1809a03f276fc3871d613b6e7768dbc9db33bb46d48eed0252048c6ee4ed3862608cc8b24ed1870e0e0c57b4ec38362079a759c2330ba2391e0dc81dc9c87123c2ad4e278d2a0dac711c5b5006138361b391249ba717944ad4dd1837e45ba375c6eb06710fe631685b707f2187a518ca1f146207345104dcd8c6a09d26e1c01d06d225ba6ddc0dd055649726dbcdb71916141c6554db78a0614346494db5842609126d5c6890d061a3c8da8da5849e07ca6c3c04b014d36166de81251dad35ae284850f0a2a34726b4c5d703d1358e34d8d578d2e14e24b8c5690985232624284a4916f14ec2c548a18aaa054244cc1d90ba521ce24f869490d71a2c34982d090a71094368484f8c0614ba33bc5d103bd15de2b2843c895f10bc377416d8d1e130a000c84f10d605b400080bf08fe1b1c6b485390a6e01562b4848d098500060b6800110d62324032806300c2017c02a80151aae36c470d8df91b863864229818d099e0d7c33286710aee38342eb83bf0f6e19dc6d2932f0ddd05b6000886b00ca017c0b68e1b1c320f4470f416d90d60004257816c8f8f37846f383d11bc519de03e80c90e41108e1e88dcc82db017c44c8dba80031f1c33b800110d6213c0b6842300ca214c6b48ef290a702fc23f81a7227635a4890856d0985108e00080651b0e3b647ef416d817e1f1c23f816d0072000442788c900ca01540c880cd0306108c45b86650ce201ac86e8dd30dfe115c42988008847060c06680bf08fe019403080551ad23b4c08f86651e5a115c03586ff1e062004793807d08451f1e33b816d07be0004435884f00ca3ca47ce801f002a3b6c07d467782da0f7c0008677095e01943358f288cef05b41ef886b00ca19ac6e844af909e2324363857100ca018429c84af0a6d0276116809c82db0004435884f119201948668f1d02da019487c86c7089203440308f7f0a6e131c33b8f4b0b26047c439467780ca018c83380611efe) (q (ReplayFast.packedGroup 6 0xecc0af8b510fa224aa5a8d1331961057e373815f0b461f445a843b387662ea45c68b5d16ea0e1c5ef909687671b9c1d984950d6a2fe692e84fe969718cc3188635169647645f091d717f52d3e481808b0dc211943a84b4b96962d4a183c6ab208642f436d840511ce0dd42ad83070d292d2e5a78b4b070e4764440832910063df4409866383f6198a444c51f11112dc67ed84aa96d345dc758485190a2202a5abc6b105d60b225aac3870b7d24763748d1a826f168c0e6891c804704dc2b29005004529b613c85a70d4e182c40a8785103a424c2418c9a91e330546088c090b4e120c2838bf887672dd45b88b5516d2424c35185a704f20eca471c5a716ad008e09b88f100460f9c53688e3190532ce3c388091add320e2b293892115238e2b28a870c7a22549c488e2985742343054bf99d1e182a5adc27916af1a9c37b48e391722d5c47185a30c1620543c2880716b62dd488d8c1496b7424c5ad8b5491c732c46568c0f0b4e238c8494b5791721b9c5ab85a30c1620543c28807212e2e665ae8b5b839a3e9a5abcd51234231042d388e311992a1e8c786da94db15949c48a6c95071ba45594a6d91e24422532c2df13a524ce000893294bf09e41454a51987e28ec5d349939fb640b248ec9930c151f2e35586da826f008c478860f026e225445c87cb123a2e646918c2b1a3e324451fc1cd0b42236c526491d91e22b9c44a891d0dd22e4c0e68a3f0f0e30a4526c27905aa0a2a51fc5a3239528ee13c82d5039a0a2a48ec6e91a2d1f2e01188f10c1e04dc5df86e917c9183e44c91d2826f008c48e88f1112a22e43e58a3f0c1e29b451d8a8714a22a0c5328387039a168413c82d5026e170a307c91d11e222541f38a4d16ae29845338a3714be168c35581cd0db63b7c31e860e96af2254478891d149a1ba45ab891d14f929363738a61146e291e52f91cf149928fe48e88f1147e1ba4523491d8ace3ebc85b87708f9723c445c802307ce24745ad87cb19062dcc6578cb3070e073404b85a110bb106c42e85c28f970f9c44a86e91a8e340c1c38ba5012e106c3e58c3d0f0a425a3e8c387012e1f425adc023123a23c444a855707ce2fe45ad8b5723aa0e1c8ef87870fc212ac25485010cfa120c7858291039a2da28eac5a3190a30145b286ab04f2073436d82910c7a238e471878696af22542ab91d5070e477c3c387e1095612a4280867d09063c2c146829105aa07345ab51df901222028eac6e90b4623c41f38b87039a24ac34b8dbf0d56101436d837506ee18f434a860b04ee308e40a8bfd8f0a0a425adc3e700462254478891d17f222e45fe8cb1195a1aac2d386db0c7a182c40a88190f0a1f3c5ad4bfd8dd22cea5adcbfd16b6025c20d837f18e2425c60e4b5b96b6425c5b74bfd9846425c6404bf99172461a5efc8d111012d466028b652126073446d415f981e2dbc6408cad04f21a8c84980970b4e1e043c486f70e86057a48ec8f111720f9c8ea8bdf16a22fe45fe8387012e168448e51d587ce477c8f0838723ca025c8ea51e596921ba45a651e1977a1ba45ee51df978e1ba45f851dd8db618f430551d98dce2ef45e38b4923af025c1c391d58836217444051d39b7e10128e7c1cd04f20b6409b8ede9f5f159c7d7493586ea24d23e8c41b0f961f443ef87450952057e0af8481026a156a8e5c8090b81469e3008ce8a343310416a8cb0a327141c28c8d2c913300bc00e88989b7f03046df491d883624743e5511b839a09e41484fa584fe0c941874dbf84ea246a44cc37706d222622a6c39f0ba50d0e02480a88047022c1a1854d1f4a4e242a78313050a42f42028023003a1d546df82449f4b446c7d283e7112a23c488488b9230e2bd4899c6e91a9a30fc2d386a704f20b5446687870f02205c37b860b090618f489986daa30f1b943738c0d194e09e435190930b4e1e1c3c088170dee182c241863d268e32528bbc80b101a1e2c3f1829122df19f425448518fc612aa2a6c34310a2153488dc8f12245429e5f386e517c921461a1854d10a23e96478908a90a321442fe83e711e207ec8848895214e2bd43748d4d187e169c13c82d51f4a1842853c6e50dce329c60685a721262374308485183f60d0c1f3889511e22144845d11b20f31b9483c4851a2122144496892aa0832a043748a66925b24b46558c3f1a9209e416a86631f4b2374146492d8dd232c43318387102a20643ef87cf0956165c20b492b990a1ba468248518dce1b948848ca5181a31fc331838705b2214440a491d900e16fa48dc459214d23ce24e814d0ab5217e239885e91e30ca480086df0a9e239634691628a9b1a5c355904327121b6c182854d11e1225619988858d6e1b7a419c38722d1155e1b7846108090d0e2b286eb1f5e00563758015017e0d0c7be808b066a0ccc061847d216e04ec85e917708521a3435a81ab003209241898da705de4104907852f10661b9c3748d1d2116285a00ac6eb0aca1b4434c8687061a45bc3408fa50aae04d49c483f301160cd419980c300c2019444a801509fe023447288850dce263a442c923125a221449588f3123624742d1815f04f21a8c24187431055239647286e711d945de7be917702a204ec34683129efb3df436f50ab8a0e34c21a1c273048a091c85584290686102c343802d02a20c4a00ac0150042077c12451778eaa) (ReplayFast.packedGroup 6 0x42362c5846b0db941e6060858aa08309fc87683330d6e40161868fd90d293f6e19486de9f7b0da42024fb585b20b944f14faf8ad636ba7cec5af0b52257276dc48109793b66246852d09793b4e16c82e318193a3e8a081d89c4f1ac413f830d061e37440a388d8990f09fc199830e977f07ec5a7c27f06660c32529c031050a389a3f4c7830fd11f463f987eb22e90c1e2468c86826f1fac3f94015802a2d3c2038137060e42f4203846508b210648454307802a2d3c09b8a53177d005600a85630d360c1c3e84e7b832a056a51fc63327111f4600a85630d361f448458137826e005473d8093147d39ee09b80150d36158c183c09f060d36fe0e68a9a990f14b48774137826e2d3c20384650dc20ca46438d2294a329446554d2395ea1ba45a04ca7870207f233dc67b0521324e69e86e919453246016801d01e916d635d85b50d29323e6e8830c99130c4c18782570439321e09b801516ce024c203845908ca10645294c2b85b22b32603c1cd15312d9e37386e515d92d3e0498014950f18cc9924a838d220c3249cc5111a5904de00a869b0ac604dc3e8c7d10da123ce13c82d7051522662b1848f097a25ec1b4885d809e0e823e8c329169d183e318860e826f005409b86310e9504de00a88990fa2442449c885d0ac623cc09b8b7491e7158c3748ba7026f18cc1f38a870c7a04da42ec0151ede1f448208015091e158c7b788f31272168c44c87d122120f9c5b38c8519562dd404b81cd10ba0dec7ce84c3035227d407a819515052d9e00a848f0ac63dbc47989390b4622643e8910907ce1ba45d38d05039a025c42e837b1f3a130c0d48a1701ea064c541c8191cf524e63e88a6c923b1ae434a47d1913244243738c110dca22e444a8b6d194e1f4460648f184fe0cc418648998c6a00543a5c5630e9520662b1848f0dd7014405fc04d0985005647880151506247464840238c62226200aca83002a2d9c37588f1004622e43198dbf081645741f380bf0c7a24e440c90a5191d20662d3860b10321fdc58d86e91912444464340bf8c6636fc05f401596ce18cc3758697002a1b425b3c6eb004628fe85e8406925b1a5c13f86b10d291bae54186ea8ee32d9c10e46fb890e2e3a20cc63508311bae47880230ee222e444a8c2b1926323c60382d90b4e09e44968a3f0dd61bea496c8f1112a301c13c88b9191e169c16c80230df61bac49646fb8d4632241f3840708ca04ec37086b5062e321c243882b0cfe1bdc3fb86fb106e14fc15184cb0d8130ae4788c2a996b0734523ca471f4d30ae37386e91a391dc64788770977f101c85e908a91e323c4541802322ba0f9c5df90bd081624e46158ca91942432c64c4c2b8dd22cfa604c2791c912efe478908b1507008c1948a530dc21bac5414a89890624061c188871202202a478c02311e22a2451f86eb080e42f45df4a3f8c6228fa5dfc8f115122efc3188699112a22e401183e7080e102409d891b005a00741bb83690da21a3434e86b50ba615bc08d82ef241e14bc76980fb026a058c60490d5221e1b9476d89ee98131b9c374892b1a7a339c76c837f21752efe3019109151318c4011832914a61b845448a8388ca101a478c8951172008c8ae83e7177e1bac52988f10d2e1aac85e86db081618f41ba83770d2a09dc49c8a831812168c30588150f0a201c61585c1196307345484c2b8dd2425c5654c0998121ba45774c099872351469c8d2d0d52169c2428c2a950722e41f38a83213a2f145e38bc9175a2f0c24191110b461a9c8c548f1804622548ae88f10d6a04ec205802d06ea2fe2536cd490dd232c2478cc0900462efc3758a53112a22e41f38d23017e18f48c3913311e229b465a4d238c6636fa05fc0bf01161b84641c335018530265df80230dd64424529c3290dc23df4232865514a6102a375c633004602fc04580150dd642dc3aa4bbf912a22e401183e7080e10240608465027642f401786e10d1a1a7435a832922122efc31a821d062604d464185a31812348c86a86e91a7a30fc242913b0aa5348e37286e70a0e3252604cc0921aa24ac3748387217634f2604c6e50dce32746048c7e990730446a486e921a9304637286e7194930261c390ba977f008c20390bd08ca1b841949109081200bc00e83e7177e246a5efc16904912efe44a813b0d6a0ca434e86810d1a42f406088b904ea1b442b781df177e09240fd9144977f05a411a8312975307c42fd4b9ba3a23ac25b3c5af21412d4628b8383094900562b68014951343c400a4a85870e29be8ef87e109491bae00a86eb0b29294e017821c947f22646df840a947b030413a415f80560872011c0230d961b3c31a86310c66057c44a8307169e0ca445c8771125a34946168b9b1a4228fc649492d8dce2d9c6468c8f180e1f460e6827905b238e23b8cbe70dce2efa1d9c8dd0515057e01186330c6218d436786cb07ce0c1c5a783290ee2057c54490791a16354c3e88baa82bf008c31a86330ee21b3c5a783290d960c1c44a863102be0ecc4968a3d150a29bc5298a67039a3b7c523c8d1149928f63738a4714c11dc63678fb50ee211947de492d912a18cc318863507ce2d445c68a3d1f6a07ec4964b518c6a2d2e37386e516d90ece3678b4f06521b2c31983072211057e01186cf169e0ca43658633060e225445c855711e618c431a83e71696)))) (q (q (ReplayFast.packedGroup 6 0x27cc5e58c9921e2073413c81070d521d7414549d38dd2168c4f583e916d6274a5d6c6a9090e462a5b5c1db05da2afc658902493a7274c5d68bc117762f240838473117244d47c449eb980a31ec5de86a9090e09e49b089ea93db31f46058b6b19422f0c63681cd0b4609e41c085c3101a1e2c14582d713d9240e93192b90d2e15ac368814b091e3dbc765855f0b0e3efc4818c8297932eec42f8bc8a573498c2b58a3e8dfb1bf440152639a121fa493b86e915e61ba49318aeb090a4ae2684d2771a114ae637490cb150a319a3f4c6e915cd134e14687e909a54ad60a58bfe8aa70fa42a9529f9d620e046654a3b97ba31fc51d8c209ec34a7c5f24c8f84fe323c7b0513b805644ea959ccfb0702336a8d0d1a120854ac66898be51a1a30a494f92a9890e4a96354827926c14a7e5c98c8b147630a294bcbed175e2fa45f28bd7090e1aa4282838312092ff613c8bfca52b09e4354881ca5271abc2b5848d0a5a3b6425f804f074203c41b39291a4ba13ea3dec7bd10154a3e2968878a507369c08d802b050e32228c5d18b22214a062b58ed8a4ff0c4c13b8290957f2afc17082d5136549f62d1860ca4f70734118927b1f4d3cce7998c88a4f71dcc40652778d2e0ed2934c1cd0755498e28b851b13d1496612c919ca4ab18342d185a719591cbe3c1872ea4a7161c1f9855c826f041c35484870ae6495c09b84d28aa7154c928c8df0c154936017849ea49712a4875888096cb09e416b8ff4882f0fa420b49eb93d62d9460282d7248f073452f50f7990231c491d8caea17732042398c708cc70fa41c388c921761f8409a88170cc60c4a865c51712013f663558e869a13052c2b38d091fb21e442af8c890b0e0a1c20290f721951f4624385730fa2495a91fc349079d19e68c888130cf13f6600d802b1fb1129630184a4a47324ac91ac6e718fd48c613c84851fd5332602380fa940b2814664850f13f128365068cd30a1227f2911c52519a1477628f8bd6a39f18f42b887caa2ff030412c9175825e162c37050ef88c6101a853c4970d2942868c88540941b141428f8a0c940b142c2928a049fb303ec91a4d098296159c6844179a46a012c0bc4e27890e15cc8ba467987d244642a186791a4f15c4305863d0f9534966e88d0b855a0c32684c693093a322400d922299fb09fc1999093169e22548ce8e271fb213a48a944a5926612925ffc32921dd24ce2b38dae91f3118c20248e58ae247723e6c63d0db50a8e13c82a2894b3d147d787cd17ce429c88484a50dca2f844728bda894b2f745eb8bed17ea0dfc24283e9094923965f78bff090a48e2471c57110831ad47ed45458a7e473c2a247cda4623d1447c88410dca1f3466f8c371a8625fc6498cfd1302145c1bf8279065236bc0478d410d4e169c4828483214234aa3e6c6e51f5e121447188e5244e09e424286e90dca2d1c1f487cd18ee0ca40478cef0d4e169c8ea48e5890a310c60f92252471238e372892b1a16331c61283290a2e09e40478d090d4e169c37b87db094d210647c8f4524623ebc4208c3f1a0a339c7ff8d3d1a9e09e41bf88e3244e232220dc41b04561842471cd0507d21f6c8c8853f0ae222e44718d4c90832cc43738faf090a349447282790d460b6449984850dce349c420837f18de47542fe85a719c5349e672837f1083210446448e5890a485c61e8c1b181a0fa41bf84a5894a42ec3ed8135232223942b8853e9a4b340c65f8c7f1842147419482790d460b640478d010b4e3c9247ccf4524623ebc47c8daf247e1b94832896d185a34546938cf5065209e40478d250d4e169c8ea84871a22428635a812f1fb64284235816322fd47561f4881d0fe6475291fcfaf163548ee24283e90a2e1f361bf84730f9947568ea9118a4730dfc23983e90f9b129420b87cd0fc148de2428540a46b02ac0bc5233803600bc1cf52318d3248b68498b4f24531adc199827f112a25343298fd90b1613a434a4eb78b0a3ada913d2272405299628c89338a3a14844fe42dd954a0b7453248f9926623e416c896aa44f146c28f8ce6a44b30fc28b8c1ea44703ec8654fff9a7a121468e4be79ffe2f6c5fb851717cd3ffe9118fff0a462f42911cbd70a3a2f9290bcc290a3a306a90ac2e3136d480e50b8a010a2e282a4e8d1f713a2274c16e89dca3cf0b8c5a04ed39da642da10ad10f0619008601081c9042a030a81ed1e7207a27ec5058d6b1a21479e90a920323cd48566868d1d0a22332a901c5070a3a334a8fdc087004e32228fbd0b513cb279457a51e799ce141469951e582320b1a8f0c3b11f09477e35583291fb646868d0919ca3b3101c8ebc46308ca1f2a8eac53f239f04d48e751d38a6e12f28e7c57111c9472e043808906214686235858a93f7149c286852313f5461e2469152a28b443c018913b828e3222899cc87028e44ca28ad13b0a2a14a4669513b93fa144450651338232424a88dcba324ae2e7a887c285050e00c255fc9b705ae2afa878cc1305ae27ca7dfc3111f7e06b40bb50ef86220c3c044868d21412fe68ae8bf891cb23947ed49e585c6279286ac32906a9279616a82e113c9432e0d68174a16b0b6417282e313bd429685a843e93c742944f182e1181942de61f82d51955429616a8aeca1430ca48c28311213b096436e50978d421a8c617509384fe0ccc35b8c8f05a1) (ReplayFast.packedGroup 6 0x1294608855291331b942a9488393e644ca43dc6530ea1154e01081fd094a3524690855317fe04d40a58d3f10f61fcc3ef8883143521ee92b923711c634d22a9c4a503fa29b2010c0210d6a3adc2a9887b113224bc5ff83291fb604bc04381350ae216244f988ff174a2d345d08b590b461214351895e91ff23fc4c5875091ff168c3a8808f11d225d447f8987039a1214351827923a235ba4afc279231924be43d855311da154c44c887b00423adc0fe908b0dce44242d18c9d039a1214483827f21262d3c44a913b13de48a426f85211af238746b34907981a3b4c3518c0891db1b9c5b648998042154c35a895f12c227942a981fd210d21ee0108eb70aa61ad40fe8991174e34f47ff889911da2ffc7ed812f026a15c42c48bf713e615040e68c3f0fe609e43c2828b05a60b5c43d48ed83fa353c2d1899117ee1b7436f863d0caa15c48c281350a821fcc3fa8785102e29445df860c9133154c0fe8d4f174e0ca41998cab187e32d45fb45538dca07f45518899004225ac47686e90aa523b64b580211132278c24281fd0d6a2ffc7ed89f3025e021c09a85710b1215043f987850fbe23b40e6888310f60b4c1458279120e1d4243dc35304a621ec06148ed91da1d422a9c9e3090a07f475b86b5094a24bc65b86dd0dbe023c32a863d0ae2461409a85410aa61fd43438817061a07ec92a49e383fa3adc6498eb7130225fc35a89e2913307f41948a3b03fa1ba41998329179a32dc60a81cd04f23e9c44c880c8f4f43ac464470b8f4e1c2a2a9c5a319460ed436e8c850c7a154a51dc6e916e9282e2c486da92d71b944b549f38d6a3f6c2c483290dba2ffc0438e2b0ea127b606b91c092d7008435a81fd12da25ac83289e58652278e7ed81378dba16243a8402180422ffc0a59133026e278c4f2909713da34c45ce8be9185e34a42d181cd04f20b642428e4893db0084899813713ca425c4f183290a0e120c4f689f3187a27c404790b093e704dc4f189e513da120c2839133212e168c4f88a6f0706306a4f8c27905b23c924f6c4830a0e2fd4537838317ad27964f1802117fe052c09b913303fa353c6998fff187e168c3548bf704f220ac3f1902d142d278e0108bff029604dc89981fd1a3634745c98d0d1a2630a42d19097090e2f940e6892584f20b647244137804244cc5ff814b026a07f43728137124a278c6958c3316ca283a4f1cbff029604d44f18d4318862d9450e49e38906168c59c92570fe6201c94a8b98826f1b9409b8c2c924b2fac5f790c924ad248e94a87f2804307f4010908b210e44242d189231da62494373909716da325460681cd09063022492cd33090621b2491cc8702961eba436cc3f254a2942010c1fd10da422c37286e92212168c64d8b751b6e120c0e680210f5e305413c86a90cfe22663c589e505150086241814b0042321c6428c15070e09e4354890490db07f483247af86661adc846889480430ed4343814b0ace494c8fd9165062632246e881c7004104de6888d15141635ac09b475d9fae12a216ad0a10f0107f616a86af03fa2ffc1948fdb010e46748cd85710f5e1d4233cc3e91759198e13c82d713250b560fe8bff0296477a0fec1fd05aa129459d441b8a3e3faa16ac697094a07f467e86e924ee106c75b929305a9106e25281fd0d2e33f43748c0f178e09e493b8c81195e325c20d8c9f07d22eb42d386011959106e37481fd094a325c20d8c7124ee42ec2b5869719fa303c49289230296123c7b7855f1f7e155c4f89283066a18040838cad25a2478220dc4a50dd207f45e3869719fa303c6468d09193e2d944f842d5993e43dc64641fd83fa3adc93b875d0d2e129467e91d9252621b454d929308360b5433c81cd073a22644f1880d0f16198c7b049e39dbe4a7a44cc9e3186919e6949841b17da2f941ce89eb0cc70e1c1f481db2061106e5c38a3b19e62f740e687871206202475842d58b462db463f8bc51916303464e81cd070e09e476f83a5101614043f188c883fb49dc34b875d19fa07f45d28ca91a062fd461e8ce5039a0e0433141fda4ee1a5c67e875d0b4607f444c82d5169a2e845ce8b5916fa09e4354848707021bdc401888085ab1d7493b869719fa168c0fe889905aa30d45d78c1b07d207341c08eb11006203440986790f16184409a81fb24fd0b563ae92770d2e33f42d181fd1132129420d91d905a9278e5f692b3039a29344e9c8d11d610b560ed89eb13a60fa455982d505da40924e9ca4717d922665c38a3b19ee308467d92a917b9106e2d18b6d18fe2f1464a8c0d18de27b40e686a9090e09e41c08b9a83fb106c93b84a50d2e15ac3558cfd0eba052c2478f6f0abe3ccc2c38fbf080a22649418285066a180400e836903f2078436389d3161e07f44f58a9a83fb3e9c0fe880d175e1e2c4f1829293d7073455941fd83fa291c1c08bd693a731fc5e28c0d1962329c637441ba4ee1d7434b8cfd083621b65d28ca91a36340c5fa8c3d070e0734331ca4d0f0e2024436441b9a1212943ae92770d2e33f48ec85a32562076c1ce8b0f1536240c2d186631102200c40588130f9e274c1f4841b2061274e694850519b5198e48185a31662198c1f482772062073494b4903870e0e0c65f43a58d561b2416983a48ebb1ba493192b90d2e33f42529293120627b48ec928323420c5c4e98b731826)) (q (ReplayFast.packedGroup 6 0x485c2918b5891d31a4c34888e89733096c0f94b8f931a2a9a5c3c46707912dd694e82c696e7385485983d521712dae7a88ddc9323159c24e814913222d7647c855e9323159c4c8855b080a05248a14b599832306c28c8c1e969f2c1c5a0847316292d3635d8a1b0d2927ee1b3895c8a2b27ec28a42e385c62ba255fc2cd14df03a434a4a6d8d7a430250dc281143513962728a5189b61a52526c4951321291e22f847e94370a0c0184a0588ba11fa4fcc25d03e527ce4f989f90a4e332a4f9c5210a3227f2171c2e3155d27c69139203244634724c3c9871565279635e849905061a524f1cbd317c6142c5e849dd8d260b224edd2251859274e81b8a0493a30a2434a42e795ea0b9c4e5499f85ce26c216dcabf154a2a9c16d89b0933303840718694932f0a0c164419d8ada06724c8c5670ab1263e13d82791805263617292149317039c27d4987a3ce2bb24c2c6c721a1260e239898291ff12742ad42dd85ba23fa4c1c37f0a2e43fa4bfc6490c410b7685a82dc92eb1a64748428b9f260a2a4b5cf811b8e0f647bf495585ae272a497c14b0abd248e0e68aa291db405481f8609208d23a61bc910e91bf403481586092049235e1b383ca913300bc1e5488386520c323b7c5a312e912961c384a48df7120c54244a58706331a178c3350caa1b720fec4850df504de19a909d061902fe2b584be804302fc25282f11a8e260c4c281fd1a92008434d8c1117fe0ca41da8137011e04d40a58cff0d1a1ad46a28d3907d20c3469685a703f6121c3b742f1894a07f405f82f10dca354a33ccc2b17620b7c4ed4543837246a2178c6e505e10ece2868d0e85e302fc0fe84a5004226644cb869b17f629b41948bff02960ed409b808f1a7e341c35a86b71aa20fa469a8c410b4e09e45d640bf83fa0ecc3468543017e262c4c6908b026f0ca444140bf817e00842b58543076609fc34682770d2607f417881370cf20ca45ff8fdb0fa204bc043858911323ed4261837b10da073446b875090db274c1454679817e1b9c09b85a30a860ecc13f868704ee07f47698b6d076a073491c828b0f0e2024437907a826f0bc42a183b30d1a07f447588e9026e4422178c0bf0a86052c5ff82f10cf223b2178c14b17fe24ba05fc3b303fa150c5fb8ba7039a09fc61f898f13221a3413b88df017e0ca47ed87d1025e162450b82d7018638e432f8d4c817f150c0fe88df1a7a0ecc5fb8ba7039a00842b5827f050e0a1434686870d26129485b8a5110da1e1c1da88091a0a1ebc1788eb107d240941bd80bf03c1237e0fe854317ee2e9c0a58bff0cf1150e372854303fa267c1d989a10d1a237c845813786523f6c09b87d091bf150c0fe814b17fe422a44cc27f06522ffc0b0904a8f5f43bc5fc45438dca168c1d9868d03fa008444c87af12460ca45ff8fdb025e021c09a85710b1218f44b589550c16237c2a149558d1a3f6c2c48329025e0fa404989550ea125ae4bf875092473adc44cc3b30f5e4ad4447c68d0fa30ca48468fda8f5f07f449786e916ea19e61d98277039a09fc0fe91f707550ece010869b0f5e25ac49183b30cf22e940e680210f5e226469d81fd1a9e34c424386a122660ca40478c3d1a961684492467980421ebc34d896b0fa2168c1d980210f5e22644919133212e19e45ce8ba116b2121c13c809323aa2e1a3b7c88f223119e649187d107663ed449181cd0f5e07f4194830d03f619e43b7822f04c2241e1798352910721ec36e47d1876607f45a047af83fa422c010889912460ecc34d81fd0b46261c3738b6d193a0ed40e6923907d21ebc24686b511063ccc76987d08f5f1b9c64e87af192a121c48349878b46008444c892307661a6c0fe8ba7039a34f41da8d0507d221b424686b511063ccc85b87d1826a1f42436cd3d0b4634cc3d7848710d916ce35c86950b66388a4bac6a313e125861bd8eda92470ecc55948e5871e130a1d9c6e50765238e33e8540910738ac446848d0ad61a6c35e91fb169e424c4419041038e137c07984bd06d645123fac50d0a322e3a1d9c0210d360ecc24689610042238c29d869b245a00841d9848d11c61a6c0fe910923ee422c37485a30d6a0ed45ba8f331256073409a83e90fa319e43f9881511ca150a3e6c5710f9919e63c28292876744cc33c88e30a7600840fe9163026a25d41d98bab16ba2e7c88d85a3090e248a1d9c135039a1f4469b8c330b460ca413c8093061a33e40fd83e9141e184416b83b28fa3495c3f987f5102e261c62187d11439261e24385a3252a0ca4049830d184a07ec7fd497597662fac3e889dc8cf3238c29d87af03fa238c845892f00421a6c0fe85a30dd20ed464d8c15125609e433c492f83fa4422471c0210d36238c497896b891a258619486b5200a04ba497c8e303fa008444c8d430b4634ac4bf8ba323f624bc0e69163065244cc6d3830d186e07ec6e8917f17fa087440a81b90c1a2844061863d020e1b8436e8f5308ce1acc7ac85d71a81257e19986b7191d24be01081fd11322fba47fd1f713a20b9c5e648e3804207f4649889982960c3c34d848f1ede1b5c79948838ad6424c899848d10f2137c82045538c661102010c4a50042154c44c8d471a2e2fc44718bff026a052c69c88ff110630e247fc48506521a8c13c808f1a8a169c40e91d50fe633fc2a0856d0c6615c480048e38042) (q (ReplayFast.packedGroup 6 0x362a38ac71508ed45967b98f6b0491458e17b8928a03f012c80f51458a96054a8a1c42f140928968a1914503360654512514595da064c5175143938626dc0cc89a29ddb03ac0a74cb1954e32c45774dc79dda371c6d6513b891a2472492c6a3124944ce2418507094d39de31b913292431b9c490491583fe022c0428089010e025c74b8e7707d204e448a51338ad20e54616511b84f63fd288cc017004e077a87bc08501124c42878c3e924a214fa875c63b223d254e045808912a5438604b841ca19302140448247010a005c04480270c72077c12150c7817201cc19c4d838112021c6c150c1a396025285dc793248142e642292c7121542de24a8560a16b00bc0168288a16718d49c4416d8ad20e540b68854a163022404586f4a12318e41cd9090a153084c853c0a9049142862d781d510a942762c29346a1273dcc6d586208343164c0c181a0a1170fd430f50898d3614d2843c6e5175d42161968352a0fb1b944e1507b80a2077a832c1571d310ade34380270112005c0428c05056e01ca823c5550b1536fe6df8b3a8a43411c83285210a52149c34d8ccaa0cb1a5c34d89f0a08f411c34b869b2405418620c8020a09701440ef802f0745411e823869b0dca281a823c519138541069648cf8a07f47442df50378dfe01aa3d4c7ad0f5110b621683b69d33032c67c84111d3140c60688c82a04b162409d501f8d321a6c97b4a099a32149c50450158a32148450a4c158dd23052806c6bb05a1400631785b10c41310e194919b18864672185c30b02864012378c69b0de13fb613c83aa857317ec7f682b90d293ffe26e913e9fdb096c4a54feb862e0bf27dfcf35043901ee31e807a9f7b37d41ed90389f73006c9c54fb7808e02ba7dac047006203c40574f938ad20e5425e4a6d94da00c23a3c46b0e8d0a86235846305413e2624a8b9e9f0306dc1be4f7f8d9e091a7b7c48d10f212f4027915a8dfb12142d183870b7e0fa437e4f61809e12f27acd16909064622450c62f04260c44186869101d622843124c0b8b62302a7a9c56b09853d4632382a093bb1a2c4ee4f3b88aa3eda799c0c500dd3bae12c82229dcb116c1e64edf98821b7a195c11d0656253275bceb71cc13b6e00e91289da7399c77581591df13ade77981591dc93a865a18923157537060218e8e928b18244a2406d806e01b265acdc1025a32d26e0cdf70246370215ac1f703e60ad48da4e9b81b60432749c99901e93926231894e9c873cd48b84e2b8bc21a52711c03500d9385622c8fbc9b8700646e14dd184fa0bfa54fcb13012e2a7a6e3c1911dda3cec60741e180a200c41c981e09b8700b41d04db7805e00b4144836a93db112c11689ec9ad7048472d42998532415414f90c685330a6c14c9060935729fc4d5819b14c5354e0df825503e1354607281189a9f11841b783ce9a9b00346a4c011238d35161b488f899e718ac6794d4388ae19126a0c635048934fe1fd84349a7709740fb4d378ac63c0269ac27905b2264a696c44508ed078602881e09a571a3c2ad855f06ee23e2694c5672711347635a86db0b0a34562318402923718b49c4464b9236192c30f4d13893213ea688c585149915068ca85409a1f035c23b4d0982ca054238dc0570e35341604480850486224a67fc5eb225533f602f92d099f7022412a80c299f311341b283b8838f087c10d81c70c3d33de0c6938299e716ac3104cb78ac6390a3dcc7dd0f7132d608f8f5c995332a49214cad919a32a67eb8d6c994f0c5c7dc4ca1819e01ba3c8c5b10e191c66346868b02961c643c84c9b892a161427f4c998d221a241664c978c921e8a64ac69105a1324e31c816d0ba5323e386821315051c36317870c991b0a6c9774c0b8c52302a0cec0a5033924be2b3892e9917186c87048558c6e215204ec0c9013923fe2b388fe98b3158c62c4c8581ba04621bac3751b850a16142830c887701648ff423f830208fa21cc43b0d9e10e2641c3df007201b2640c75b0e0a01ac00181e891eb01fc47a426d84da030a32fc6b30cbe1b721cfc04f073d31fe8d99181248531f636e8259026e0c44075815098f71214253919f2365310e3a3835298830cbc0614c3f9b0a3c5a61bc9bd05ca2ab2619c6211faa17ea616c085011610fa615c0870116157a612c11509f630665c384f896b304541664a6d943629b2077c68b0d1a03ba43ac8750a46149c433487590ea14a449f45f58bea1a524edcb5913b5304e0bd817701be3872608c04f01f52fb61418154976716bc5d94379892e0de25c7c6bd214d267e5f288c917d92636124824b04de088a173c2e7171e26344cf4be38c9a2f8c339422f83fe08ba607ceed1b61237646e860c981b0e4c24884c29817191c3104c098d724302602c08701120c4a5d9c6311765300e83e900d045a3a4a5fed089215208a47554bbf81162efa5fdcbfb210a3a84115901e97f72fec113822d1d352fee744822920292fe605c827491ff052447f4bf7849a087a445c49511152fd6011840a97d7008c2024be3849a094c3104bd3849a086a5e6c1ff05f92f2e01e8fec979306e41104bc581822f0e23f8672978318c42d586670c412efe1b48030977b0da448d84029767006c017854c97633be46de811f1dad2eae139824a974709cc12283571743095c11142038c12080a5cfc37508052e6e08c82cc96b3) (ReplayFast.packedGroup 6 0x4722fac5f1005a3584730811d058a39542eb80e51c9e01fc0c38295240117c607380e508ae11542288e691cc2398c8b08d4e8bdf17bc35c86bb023917be73580e51c9e061c18b82c51caa016c03f80e901ce0364016802b1aba1a542d8833f1cae06d417d85ef0412182473185f10e3a47e40a2853b227a1b8a2f8c0e701ca00b422b844b08aa39a47328e6122c244922f7c07f01b21d9c90f91f924ca051422a84510a7639848ae8e62867f0c3c11142c581ca393c03f80e901ce35747838295058a0afc15986951cba396c0c385f11cc2017495885ef0b6239ac2fa904f08aa395c17d92b3248a4bc4983833b067e4ad60d68e50a567413c72b801f004a4a7c0618e6508b2398c3048ade8be33c1c07380e91aba0b1434a802b0be207ca2fcc5f10bf21a528f3c3f105f2479a715cd5d023a1ae471552b1805607ca783c02b03e117d614180e5057e0c3a2f7c5ef0be917766ae85dc9d8f1b6c344861e91331f2c17a44ed88ca185c78341c3831e39141578e5c8383046472641bf913235742768e690382070c7638e67037e00bc00d83c91cd6395c2308e630c4e18248ca92af8b1a0f8c6724659899e175c32c51db889611542288e651cc2398c04588309deb112c3d8481f80b606d4040929f052e03548e28e4f245e3bd48f08e69031639340729273103e1c5c73341819cba06049618e5080bf097c02f90bf0ca6030a379c45500ba0204379818f0306397472881a103591bce1ec929f08aa017404088010dfe476c37985d71caa3dac729803700dd1bce0408455253e0f6437951dba53e0f642ea86f283430cec94f834f0696394472d818323b60682954c5eb1ca94a968e68f0ca543138c726529f81a2494a94ed12b1cbd4a5e01c8e5ea52b0f44120529388a6398422b844f1cd6398c1b78dd2a507199473540cf819e49fe3388e58a4c73cd41115255819e494e03c8da0a4a317ac0f952399cae394c72c8243044e2a3a916cadb0dd22b52914c45508ae11447308e691ffe398a913c00d1cae0efc2ea8f72a44b0a540f8522381a21c6a90ac4cf23431b64734515588d20f3a800c6711cc90686068812b03413b86222836107d938be3328e6492830d241e441ed8baa095472b825d1cd601640f640d79cd6112c06b85d50182131c4a08e4d00b2062c0078e5504aa395c0f6d2a11e61003e0c58059053e00243d8920b245e003c0f640098012002c7704c8981ae096c12b8e551cae4754729921d22aa15e24a0c3c31c5d1d6e12782511caa39740da829f0cb307b43948940822339ac22a845708a239847348e63181616148ae40bd9c9a063473481851c9e175426381b51cce044472e82511cb2097c73586b9018202f405c8d5d09f60f0c32c8c891cc618248d08e53228200c407591488223062c14f81ed0eb6452c08891948cb317540fd8d5d0c0e196480091a119e64d9c729406d8baa399c02280511b42394c73f80d107c601b437f91f1242a395c12a89731ca9485672985d503f6485472a824f1cb2486612182271525485e72682bf1cb929be0738a6ea42b06cc0f452039cd247fe36c8e6aa3f7047c8fbd25d1c9947d626384cf0f7d47ae2778e68a3cf181c1114d6b852a0ab415f8e4d1ad647d28f0c0810f61207e098881ea3bf0cf40c58f039cb60acc726481fa4e6399a3e9c59100ba396406b803700de1bfc3d691f10fa639540d891b303ce39ac14a846b08ca39a47318f0319f206340c484c71c9a369c72747d38b22396406b803700de1c243ec87070efa1bfc3d687d30baa099e72c80d71ee6099c1138e568fa7110c06b929b1cc61194735807580ea11ea3dfc11b1c991dfe068806e8b230f641e891df1b4115e61138266877b475472a81b701ae1efc3e987a50efe207c90d87fb08aa01741ec847b00ea17547b98f2f1cae096c7988e5d031639341de81f50566396a1dec33d04d501d61ec8455104e4a6c1de85911cc615e403a8e688ed718246dc876b0f4a38228efd1b91cbd3e660408f98a3b3363472751d5a36647469078da08777175c22a921b245e0eec0088d68a367035c8d4c3d91e75385620f8e14a343089c90c519f883e397a644c55522b906be02d91c7248a47040d781b50ff6089472b863f1b1245c4303830519113fce0c781871cd21554727474f9c9a39fc9574075888e1d3c40f87bf24361f4c1dd8d0f06ba00441af840d00ea397a3a7c4470c8501d62238e4911f215543038e4f1fe6061c0c28e531cba393403a8e550bae1d3a03ac0d7057e01d46a98e568b23003406b844700ba1c848f587d90f4a11ec320840d06ca398c1ae860711f216447345195a2523682722c23b1c9e05f40c38e510f3e3972717c44b078e0f2426384ef09c617547348e67031e190c73787f91041206e2eb835f08aa0efa2f1c81b248117762f185dc90c318cc4304ba7818621ec96c813a93e727cc71783d921fd27ce1e883d51c8927c64f889f314ca14a42918a06947728ec5d349eb93d62cea763c4e109b21a52276c4e709da46d26bac127025a3b1a6afcd771aea10546af44f389e61a528c6ca1b1251259e06889671a59462e223859907ae11ea6c5c69704e60bdc34b869b2316148429c8d8aa3171a5c13982e6a3131b9459d47d586c2103c69686090faa1f041f640fd809e03f2696c40f1a594606042911904910b7634b82ef05ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x648ca82c51cb20ebc732802d078e126426383c90022393406c8d5d021e1374734818d0226452c1e7811f1d8a39421e7d2550baa00447268d5d190239542fc85f701d639ac727845711e9043e1628e5924aa00b41e485d5078e12648a6801109f239fc08783bba296320495443af80f236841d782c51cb10ebe01683c7077639a426e8e670022043c395914b1cfe47341f18705075e0e2c72a43bba53e00b41e485d5078e126426380111c9a03646ae818d0892482c03f80091c9e395407585f8875f49546418cff1cbd0c5618a806e8717328418ac00303cd043e0088e4d01b2131c26e8e7f021d0b160088e4d01b200b43e2824f04a2093472a8e5d1cae0f1c1e484c70baa243c100c7291e1907a607580ed229105f6127802b2449039690580b7852a07d202dc737245e06d414f81e6802303640168d5d01ca039c0748e4f00fe02dc0be80111cd6094c12f825904ba396472e8e571caa495417d805b077607a473087671cd213b4731890b089e47a20f4c0b7002239ac12e8e55058a096472b91c5052a047405b80111cd6097472a82591cae06d400c82531cb2016c0728e4f04be397417d925501ce0c540be807f01d203640158d5d247207a40a2873b23f249d438e820108a6089473481dd09e2493a0f4c019016e0044735825d1caa094c72c82591cae0b140da81e92252368402d925502fa0394727807f0a760e2c3809265089a111c1d78e631cca32848939296871714ec05b80111cd6094c12f80e701ca096418a8e4f1cba395c17d801904ba395491c81b522523684060802d0056487c3d582010412089430381dd081616f42e88e631cbe0d941f483d500720e2a162c0b7002239ac12e8e5500b60394727825f1cba096472b82fb036a094c72c925502fa030403f80d9005a1d5c917921f23de1ec41048145089a181c16243bb802239ac07480e70bb900460be80b701ca393c03f80e901ce35740088e59049e0eec1e783ef228e39821f7ce5500b61154932929f20010f3e1dd8757016e004472c824f1caa093472b81b5079e35a473043cf816e030491043bb81ca393c05b80111cb2094472e824d1cae0bec1278e55036a05f406080d9005a487c8f78209028a181c30482c58a76102c7314011816e030407480e7005a00ac6ae80111caa0b1473085f9079e04540fa42c581ca393c05b80111caa096c72e82551cae0bec0be925500fe4e046d0805708aa1c743d082c51cb60cf418f42c581ce03a401582b31c5607d2008d255058a39a422b817d00b60394727807f0f62486c92291cd077639842eb8d692402004414a83bf098e04721ddc0b7018203a4073802d1aba4522195d2bd0e36175401c929c858b00b4162844b08aa39941f78e60858b4954929817d00b60394727807f0f6202dc060802d263e39842eb83bb24020f6c14a93751ccd05f605b80c101ca393c07480e7005a007c01280b1031205f40c38e691ca23974417807904b639ac6d08e55058a398479d83db1cce137c19581ac858b357427782c487df13bc89243198b223cec6d042c5a28e0f3a05bc0b70f89065e30b84f2816f0b1472a80cf07de395c0728e4f01d202dc730846708c211a473485611cc639ac0c4853d0c120c6459b40b7816e39941628e55019e0fbc72b844300b60394727807f032e39ac23584651cd2398c0c4853d0e3a1fe495d4197836a110c0728e4f003235a42eb875f1f321edc0c486bb1cd20d942318e62816f033c1f78e570886065c72e82c51caa0394727802508b602dc22e8e611cd639a42eb81891f31033e94f8e6500f2033c6d043ef88860b1472a80e51c9e0fbc0c48e6908d6119c22e80791cd639847328da10bae16444be43ef88860b1472a805b01ca393c03f80191aba1c7492287b10e4247e43fd921b0f920cfc73583ef08c211647308e650bae1aec1af8e5f104218fe303863e90430364016802b0446087417c81450a76102431d88528d77209c8ca43ef81ca393c03f8443058a395402d871d23f21c843e4833f1cd61ec490d80d9003200ac731831904460be44858e6908ce11747308e650bae4a6c8ca43199cc639ac221807f00b61c843e492450ff6181c3d183ef0a7a39a423383191cc10fbe221802d00320fc41f78361081a0e8472f433f88860364015846908d611947308e691cc614f4485836523cd065e1628e5500b60394727807f01ce03640158317030e065c2be86bb23f21f14221846908d611943908e611cd2398c3e4853d12160d9417d833f07e11f16012900889e7102c20285650ab513b68aa84ed09e51d9e27791548d77065c0728e4f030e01fc1628e5500b615f438e85f5804a007c2f8c443018517be36986948afb007c012929f0186117c732419781ca393c0c38317058a395407380d9003e00940158e6b0bde4a7c0618e6508b6117422c8e611cd2398c2eb853d032e20843e28d4310960cfe303833f1cad065e94f8e6508ba39a422c8e630a7a02cc8fc87f9028215f40ab8197034e39422f7ce6b01ca393c0c382c51caa016c03f85ef0be21c743d887f9243617d426386bb1cc2175c6a483be8d77131c0728e4f030e00b427784e31cd2399c737829d1cc917d60728e4f00fe061c1628e5500b617c492287fb239a00b42fa8e690d76175c1e58e608d770c5c1628e5501ce03940158d430c0e0cfc72b8f0d052a) (ReplayFast.packedGroup 6 0x495414a80111c9a063401581f503da07c2004c0111c9a002414f81451cb900260778e590166398402f8e6b0bae04fc0088e4d031a133c06c80cf0012482a0a2c0ef1cb2017c2b880111c9a0a5414d8e5b0696226209fc0b31cc2004472680d9049a094472b8e5d053e080467b405f81de39640088e4d031a02cc73084cf00b6393c06c82530afa043c905805f052a0a7c7288e5d069e0ce40a381a4821f016c727802d005602040418e57021e398a02fc0ef1cb2094c2be80111c9a06340598e61099e03646e5920b023e0a7c6d0805f1cb903be00c80ef232902de2eb80b681df49540088e4d031a02cc73084cf00b6393c016802b016e175c73580ef0102020c72b8e6304b2043e232861b0446053420540ef802239340c689891cb602cc73084cf01b2372c905811f1cfe0a5414f8e511cba0d349b440b789d635341df405b80b603bc735801f004a094c2be80c301de39ac0088e4d030a01fc0598e6100b2110c232846b08be1c847318e691cca1edc05b405b81de39ac0088e4d030a01fc0598e6100b2396492a813f0e421edc02d846508d6117c7318e691cca02de1b284cf0b220ee202dce5924aa0044726818500fe016409f87210ffa499490f80b71caa043c14d8e5b053e397414a805b01de39ac36c8e69028a395c05b8e55036a02cc73080111c9a133c0778e6b030a00b46ae85810afe14ec29e8e630816100c303861304120be419c834d1ca21b442c984211cc905160598e61002239340778e6b1cb2043c05b8e55053e397436c8e69099e49540c2807f00b204fc39087fd005a160429d853d1cc6186c205413f8022393405b8e55021e0a7c72e80ef1cd602cc73084532341043e72c805b003e00942f88e59021e397492a80ef1cd60044726818500fe02cc73080d9242a482a087c05b24aa03bc73580b71caa0044726818500fe02cc7308059005617d493292ad03d204fc8f787c1098e133c72b82f91cd20cfc11186070c36398c1b288b707e1016e92a80ef1cd602dc72a80111c9a06140598e6101b200b4060825f04b2397472b829f05f6016c0f48145089a14ec731865d081503be05b8e55002239340c280b31cc2175c22a80ef047e396492a810f053e0eec72e423f81de03040598e61016e39542eb80111c9a061406c824d04a2395c72e81b50eb60bec14f8659098e211c734875723de22dc0a240ef8166398405b8e550bae004472680d9003e0094077823f253e495406780c31cca396414f829b08ba116472e8e5b1cd2398c1a58769217108fe0088e4d016e39540598e6108aa061403f8059254d043e0598e6108aa0044726818500fe02dc72a85d7240103be0598e6108aa02dc72a85d7002239340c2807f052a4804067c0b31cc2004472680d9003e009494f80c31cca117422c8e69059e398a05bc02b019e02dc92a8da51cb102de06780ef0056043c12a825b049e395c72e8e59016e07a2087c0cf256103be0598e61003e009422184551cd6097406140cf8166398401580cf04b603bc72c81f1052a0ab4087845508a6480a087ce5b002239340c2807f2426494a077c02b249201fc0088e4d030a033c12d80ef00b202cc73086711cca111c38e914b1ad611bc72840ef8baa02cc73080111c9a036400f802500564a7c92a80c31cca396422e8459249239a47318295059d033e06785d51cba17842f3810f016639847358455002204d40778e4d030a01fc06c802d0032007c012802b1aba482c26384cd1cce08fc72c924905062d341659115271908fe0088e4d0baa39742f38e6b0bc2043c02c80b31cc211540c2807f248a1fec0f48e57027e0be431f904e827f0044726807f030a036402c924525e249948f7823f063a04fc97c8e5083d30044726807f030a036402c924525e249948f78e9f05f64c1c0ab823f067606a4728410f816639847358455002239340c2807f00b20364016802b052a05f472c925503e2354c93292450182395c8f787fb05f6051429d8e710816398c3048644821b116c73240b3802239340168d5d016606340c28e691c9e119c0f440b380223934087810d1caa0a6c72d829f1cba02cc16285d5052a01640168019003e00946ae83bb04d63964418834b1cca0ce494f86b3221e177c2f286951cd603b4727807f254509ae0088e4d021e0a6c72d829f1cba4e046d082c50baa0364016925504d611a421d834d1ca2047c640914b07dd10ee162826b0bda17cc23480b30baa0044726810f053e39741dd8295005a006400f80250056357419c90c3078d09ae92a80b3058a17547cc8e5700223934087829f1cba0a5473581af04d601fc19d91d884d749540d7826b00163d8c3bc43bb84a2095c72c8e5724aa3e62086c5eb058902ce00c91950886043c14a80111c9a007c012802b016639fc9148e6b1c26395414f93291cb902ce05980b508860b142ea80111c9a036401683c7098e0eec08643efa41a04321e7ce5d1bfe395a1d7c0111c9a007c01283ae858b00b416283c8875f11c472e92b7053e3952162c10f052a004472680d9003200ac060844308ce118422d81f91cd2398c7328e55031a020c94f829f0536397472d82c51b9644a43cf8da1023e3942162c02d098e0f2a087c10f08ce39a40088e4d0886063422d8e65253e03642308e630106482c2658e67098e10ec00c91291b4204949428e5a821f)) (q (ReplayFast.packedGroup 6 0x4a241f1812503f2399a008c67100223984732801f1cae022495b823f1ca909ae7228e5a803f07ec1358e631cc201e46d08e6507b200441608e551b56007c95b8627128a39aa160c10d00f2368494d87b5239a4872156c295053e1efa135c01101164adc72a8e651cc208fe33382ad1cd50046730810d088608fc367801104d6199c3388e6b1cca0ab472a91650bfa0b04731846311510b0603c8da107b24a7c94d921b0fae34b423b8e5f081a0e7425a856b1cce06ac8c58e50855b01e46d0929f235109ae1398011821a110c03c8da10cce39ac3388e65253e0f6437688c31ad239541358e53006e0c6c10486ff0f5a4a6c7318463002239a2135cf6b0bfa076a11fcd5d0e71004626780111c9908261ec877e83f325e4726410da00207e43338e6b021a39542eb8e610baa267473184510106019403c8da100ae002494f8209049a4afc13a8467046639a472981b1006e08fc3d891bf245e079c0d6829523f6394211fc1832569082694f81f90cce39ac0868e550bae39842ea899d1cc6114404180791b42395c0da86090402397c1b3912b07962e1c0608a3d1cd23734112862304064abc93a8e6712764a82100c45107be1f520fcc10d1caa1754333867104e209cc7358e650bae398494f91db067601e46d0805703e226742338e631cd2020c0d08e5d031e1c7439087a10f4a0c7c3208e0905f2181c5fb8e5683e3019406180290791043680085d51ee6395c3338e6b049e23540868e6100f236846d583d90de639a423181a31cc61824582410d849e051408641eda36a07ca0f4d1eb1c9906fe3be8efa821f002408c405d9cc2395402e81bf1ca5017602e929f088600248ea8e6b08ca11ac7318e6901060d942c8810f248a20043d891cd0dfe486c1dc91f5052a0c548e8410f8012063472680790022368467c87b50f6e4734384810f062906fe13080790fa636820a4c18d031e485a0a2c8d508d206fc928412b823e04ac781413f8a02002473f81312392396a089d255001248ac9178071071639fc087c29524b903be92a847a81db397c01c83e312ce03964ce8e6281b339340c5874e819f267414e83730cd6187a059c3db07c239848968e5e816316ac2e9405b86ce374a00fc25d0bce2352008c00901a500360048027002e00a40458e63089a39842f2895c8013357401680b31cc2016c72780eb01da0024221845508a611347358e691cc6155420586170bdd002600f8025001239a4008800d227239aa006c011001239a400f805b1c9e4b7473280b31cc2033c72a800d00f20c62008c0e5019e39540598e610022393407780b1021e39ac2eb800f1cba094412b8e591cae322490e8e650ebe1edc789881b1cc6449c72f40b1818203940678e55001239a40598e610022393406c80b1253e49547328e59075e094c12681131cd6395c39585d72549043e07280cf1caa004472680d904be096472e8e5703160a7c96540ef81ca033c72a80091cd2016c72780111c9a03642aa8e63010603bc0878e6b04be39740c592aa821f03bc02d8e4f001239a42aa8e630a7603940678e55016639840088e4d0bae003c78c8e5d0c12095c72b40ef818203940048e690022393406c80b1253e49547328e59075e094c12681131cd6395c39287c101dd03960678e55001239a40598e61098e039494f9255001a399472c80c1075e094c126858b1cd6395c2eb8f0d1dc603ba072c0b31cc2004472684c7019e39540048e6900b6393c00f802501ca05fc0c58e511cba01e436c8da11cd6043c9688e65236611bc72c410f8182162c1978149035503960678e55016639840728e5d021e095c12f8e571cd602040da85d7238d043e0a2810f027e39aa0a2c0111c9a033c72a80e51cba02cc73080091cd2016439087a5028a1b640bec6431cd505162eb91fe81cb02cc73080111c9a033c72a8059053e03940a28e6b021e1ec4915922f02fa0ec4761831523a2394a0bec0cf240239520a2c0cf1caa02cc73085d7240204fe0598e61019e39542eb863d001239a402d8e4f005a020404183011cae398c23185550816187487140e5819e39540048e6900b6393c0598e61005a030407280810106395c73182590aaa102c735861d0bae438c18040e5819e39540088e4d00b21ec491780e51cd609648e28e5681cb02cc73085d703d5033e07280111c9a033c1278e5924aa096c72e818b03d903960048e69019e095472b825d1cd602041278e5924aa0044726805904b639740c587210f9203bc06080d900564de407240ef80b6393c0598e610a7615544258e62819f016c72780ed005a006400f8025005635740f881f30bc22d3202fc463208d003600f8025253e030c22e8e64801300ac0048e5500be096c91280091caa017c12d80111c9a06340598e61099e016c72780ed01d603640158d5d19ee1cb43db80cf24160204041800d1cae398c1df83090baa413c0fc861d05821a52067c02b019d017e0048e550056017c07792551cb2093c067c0cf0baa07ca077c0ef0166398406c80111c9a017c67b872d0f6e48140048e55031a133c02d8e4f01d60164015920b23c2003472b83bf04aa17540fc86b7059503be0598e6101b20044726805f19ee1cb43db9205001239540c684cf00b203bc90591e1244d03be02d8e4f01da357492a8e59049e0ad42ea80ce80bf002472a817d1cb2) (q (ReplayFast.packedGroup 6 0x3942031c00d0022007c72a92550012480414a810c80bb39740c5818f1c9a39a40478702801f000c730899d0baa007c0018e610022017472e836f08b6003472a9255227e4534263800f1c9a13bc371405d800639841b7845b001a019403c8da10022007c72a92551bfe395c892899d0baa051490e8f991cbe47c401c86ff19420f8473384e31ffe39340c68e68801b000c730800d00ba39ac22880e480bb000c7308065001a39ac2288e630886004400f8e5524aa01e46d0805d00c6036472e8dff022244fa006d2931cd2004400f8e5524aa01e46d0805d00c6036472e80031cc20194006882e80c7000c7308065245239ac0318e690892113c7328e63240e19444ce4063a45239ac0018e6100c313742f28ed480bb000c7308009023213bc9498e688007002402e80b500050176004805d052a47dc030805d00c6397400f8e5502fe0a6c728879f1cb501be14a8009020647da02ec01f1caa0174732806f03d61d7c3d2866502f9018600480038006034c030406f8bae4a0a030c06f089a114c73180611cd101be02e8e650022007c72a9255016e4a0a030c05d1cca117403c8da100c20f548cf847e80c301747328011003e395403c8da124aa3cec941400380ba399494180030baa01e46d08011003e39547268c8d00ba399492a8f3b08aa02dc0008f99099e395c734845d1bfe023a001ce4d0022007c72a80791b42495402b80611cd6175c22a80b70602471c90088010006041c81b40619c5e01761d48011003e395403c8da124aa46cc02e83d9088e39ac0378e570112096406180611c9a04ac426805710021ec438d934f0dfe48bc0018071020e079a037c01f1caa01e46d08011236639ac1d4805d00de397412f80750256393480d80871c9e06248d0412b801235740c2818d02fe393c7348e510cc21b440b1854b02a101d600f8e55036a020422380791b420f64008925500ae002440087b1269e1bfc91784c700e2079c08381c080df007c72a81b50102111c03c8da107b2004492a8057001201bc3d8934f245e131c15681e680df111c03c8da107b2004400f8e550012062c726806303ce1d7c8f886ff1942001408c84c70ae9018e0c58e4d003e395414a829704d5007e008925500f2368400f825d04aa39ac72b80751cca112c0a48e6107b201bc72983bd00c61754321406380f236840089255003e097473582551cae096c72e80751cca052473083d900de394c04080631e22397c01c80791b420f6422592550255052603a8e65003e095472b825d1cd60304008925500f2368467f85eb1cbe26741008e628257082438d870723be06fa037c03700de1c1c3be857880eb007c12a8e570102096c72e825d1cd6004403c8da11aba04ac73085eb25320a744ce83731cc6189c228860900ea3c4414a8b8f1e420af472d8e4d0316484a03ace5704c201d2095c01f04aa395c040825b1cba0974735801124aa01e46d0805708aa04ac0a48e631c2a0da420f91270c0e33cc1d08ff300a2491472992751b71052600f82551cae0974735812b08aa0044031876b1ca5018e0db8062825701e46d08e5f07aa04ac00f82551cae004413081491e224864729414980f2368472f83d50072007c12e8e6b08aa095472b808104b63974008925500f2368438d91df1e5a2b8a095c01f04ba39ac22a82550022495403c8da10baa17840f7812b1cc6051472f803906be0f541a0414598163852095ce6b1cae098403c8da107ce18243138b0507aa397c03180759ca6090c1138aa080c7014433b401f80c6007c73292071cc604ac03a8e608257007c732806308b6030c01485eb053901d600f8e6500c60f9c03a8e6908ba33ec0618e570cca39ac30486650cd6188c4634075803e399400880090cca39ac03a8365089a020c92a80791b42015c00487b1248a486c978812b108a0efc72691f505660afc14a8e5b1cba0cf4190412ba4aa01e46d0805708f21dd437f80090baa3cbc72992890e3e394409591fa80eb05240c691f6803f00440a28e61003e17542f38e6b00ea495403c8da1041200cc0028039006e209c72f8e530f6a17440db877d251a077203ac44700f236841ec92550dfe1c243d687d900e9007e0a28e610022098403c8da11e5e394c01b82090e0e1df413340119cb2004493f8e65003e395412781458bd605120c0ce5d021b0a7c8fb401fa4fe399494f8e5900220194086801f1cb6060495f81f90886119c2308e531cd2398c0d8808312e647340e191c68303007c72d927f1cca4a7c72c801100ca043403c8da100ae395c040921d245e47340c081a10186110c23392451cd2070e0e1893b1c99068672b808b118a080c73141819cae020494f80791b42015c12982511cd6060477a401fa4fe399472c801100ca043403c8da1003e394c0fc8e57243a1d5c8f8921f0dfe068411f8e630116030c12982511cd63974225881e847f007c72981f91cae3964086921d0eae487c8f886ff034249fc732801100ca01e46d083e7088a207c72e825101862314101c5df0bca189c7358609118d06860da808124fe399472c801100f2368402b80c10886119c2308469103e39a47318e6b1cba080c0d0927883f349fc7328e590022019403c8da1257e3acc2308e5f1cc600e41ef8966803f49fc7328e590022043400f86ff23e225ca00fc0791b4200dc94f80090efe) (ReplayFast.packedGroup 6 0x14f62c48e408a77053c2af433fa3964612129c253067d13ce34d913a89df112c68744ed8c52192a21dc02b087513ae223929489c308e42a144d98ad22392265c0c51c4512f61398d4088f700d479944798c5225fa23bc635175511a62b1876288c305ac09f414182c2050222dc6b5204911663148f5088af0cd463e44558c6a2e8a227c283157d113631a898c888718c42a6443b80322642218c32f22fd0fc63148be287df0b644aa43ed8b5a3e721f5c2810b690f3e89f8e0d08790efe02691aa877b03d407c804f18b10eee0c28e9a875f155489e438b84b2186c3b0406d80da27cc1ed83d707a638b2036c06d07160f841ee8e34871743e41f18e2880db01b487d437d9232436212dc25b03ed0c562d0850706290dce2c285631e16155c3b1436d8f7a442a1b2c52d04aa46da1a0c6350de10cfe875802084d721fc19682eb235a137c135828312510cf63278f2c8657161c09d41e98c6a09cc0f48baa862b0c548b44321828613ea18fc6c711590c6e301839c86331cc43f643159f521f82180c5a10bb10be61b4886880db01b488241bd837a17241be42cf839a35ba162c5c111a20a2a160cb7524b901de06185870cb601dc3678ec680ef15742ac80770d161a3c7ed90ed0dc6363431342bf8da2450c12542bd93a628346658a070a263432159c569097906fe25c81be855b4db4778429f8b52247214bd0b506910a3e27d80dd252104ae083812a851709ec148426b8d6246b4175887f1e5a0cb4300927305960b1c14089f884cf0b2c166825b03d907060e081f704b6467208fcfd11ebe047c6fc425f96c61ba45be425d8b422d520dac1b50dbd09562468879097a013c1d0802d06da0d9c27d925d1b762232129c62d223d08fe19481b51fb502c631580b0840709f44164201875213ea0fcc67b0b8107be0e688050f060a3c2e041eb8a0620ca0f4c1db03be18d493841a38586068a0f3cc910b7645e400d80f483bb1684352867e838709ec14541c18bce34ea0dac3530e8e1b720d0c1a1036a2c420dfc04f22060e8a0dbc08d0452300a0dacf6503420dfc58041af809e0ac20d0ced11ec9063e3248f2c831b4d5436f418188b2100a0bfc44f1c6505f607190f2829318347d582fc828b18d43a5414181be054209fc047015104ae16b81330e5e2332094c649025d045e316892682271acc355860482230fec840410f8c6a2182086c62f04260922084c3770811040e2b48a3e81df261487f40ed8652466a072c6490db90366323879081af193408b40d3872e25c205ec63b049502de80a8a08816b022c23180c2816702cc114822b2032105480e40b3816608b483f8415210502ce80784152025020613f8bec801b30fc0068ecd024e36c203ac68b0d260b2a038c699113901be139835280db27cc1ef8e3680d71a5c35891ad16ae0b2c1a98dab14a23542032c27b039a0a42031ce750955017631c85d2803f141c41940118ad6474a007c62f04261892006cd85025204c46d4400b81f2303a004c0df1a11001622480cb082214f40a0873d23f21f2438883eb000a026a001c00900063984005800f08ce39a40c68e4d0232002c0018e61001e119c734818d001a3932007c00b00063984032801f1caa004403c8da100ba39340c5817f1cba39446ff8e57001e01bc9668848801f000c730801f1caa002c02e8e4d031639740328dff1cae018c00786ff23e2471408489be80bb018c087400f80c6003c73280031cc201e46d0805d0862397a031c00f1cca000c730806500f23684008801f1caa49540318e5d1bfe395c03585d5243a47c437f806d09c6399c09f871680db01e46d0801f1caa003c73280031cc201940318e5d1bfe395c03585d5243a47c437f805d1cbe002c7268185031a393c734808709ce1374061806d017901ae005800f1cca000c73080791b420034726818d1cd21374733912b01d900360078e65001a000c730801f1caa004403c8da109c613bc7338e6907c6163408987d701dd018e00580031cc2062c0c781e88017003c732800d000639840328011003e395403c8da124aa00240358e5700c6397c01c83df00ba1c6c37f8083001647c473181e708c20a546ff818080c7000c730836700d6395c044800f1cca000c73080650022018c1e48dff01860f1c72e825901ad018e00680031cc2004400f8e5524aa11a42308e6b1cc6020c03883cb0baa018c0d78e5c80e3131c008925500f2368402b800d000639842308e6301061c843d287fd001e39942348e6b238208942338e69018201ac72b8d5d1cde1904733860709b213847df406b801e399400680031cc2004400f8e5500f2368492a805701023e6479887b10baa1fec915805d1cbe0d9c4ce895b1cc63824735405d80720f7c3bf400f8cca000c730845b00ca01e46d08011003e395492a807100ba37fc72b80750baa44b472f8039001e1f0c915922f00d601bc8e2400f8006398422d80750baa0f241ae800f1cc639ac032807100ba37fc72b8609001a0fb420691c280eb003c7318e6b0006398422d806500e201746ff8e570c12007c72a800d0eed01c60078e630106000c730845b001a0194008801f1caa49540388f9900c60f3a038c011003e395492a800f1cc6020c03c8da100ae003473584790eea000c730845b065617548968ee50166397c733803909c646fc726811f0e3e)))) (q (q (ReplayFast.packedGroup 6 0x49dc60d8a4f0afa278212fcaf904be129c14885b50bee1ba45eb84a913f917de520860d14d116d66378a5d0afa27a212fc1f90d2e0e3c87584a70f0a097c148c5f718d9097e2fc825f039a180413d85b50dd227a428d82908b6b338c162c5a10589129e62286e918a10a462428291094d07e630580010f3e07e481e845b0b6a14644a3871e8b6b000481e845b127e1c7a2c7c7bf0ce507e63b985b50ed2163c2da8b010dca2df40fc8bd68b1f33b45c08bdb039a163a3b7c2d90cb11776671833d183507e60e681f9234916d6305838f0f3e17743db87690b6a1dca2eec001119e40f422d871e8b6b16d4535813917b646942ee87db05a61e4c0378317248116d63b5848508421f0409c86e519ca2f5c3b78c1b0bba1adc16985b48843000446782730c6619243dc86730da211f42108c410f42187a3e0c6e514d11efe32786048f73000448686810d06362c072847909da375a3dbd0eb0d02362c05e859503721edc111c2231dd6095c36e47b7800243ac6c590c90b2a1a0c276820f01851ed622c86048f5b15b448d458f8b1e0a2a304c2d70bb907e63f087e510121e2c0fc45b580022f5c49f91a50b6a06d229fd13f186512a6170819318fd08be1178fa6871f000429f86ab071e1edc2548cc5197a24c46268cb9198218243e08c168c1312143dc87b50b46122435387ad0c7a467418b860889532be429f838f0f6e12a43df47c185d60cb40da47bf99ba314c675848507d21efc2b891a70b4e12248788f3d18391efe45c887f19d23074244c5a709111ede00086ab0d2e1924314890d01ca1f2c1978645040a4b4420c438f871e1eda117c22f10191ef67468bce8f73180466147b798ce1ba465f420584ae071c1028e42871f0e3c37e448984fa1a9c40e8489102a349a37ecc690dd2332a1c7c53f0f0a0e3c254cafd0dfa2c121c7c3870d56192415080e50f960c5c32281fb09521edc401838f0f264c545ea47b7870e22fc581438f83f6200c40587930fc64c541c788c88953313c62a8485117e202c3f184a88f0b31c43748ce08c8b420432284788a7f14fc3c246098b4620743ca87ad0c120bf23dac27b179d1eb640e86f7102a200c93e8fa703f607fc0e584bd16ed1e1666386e5197d0a8600088b9011e18a460582a11bfd14fe3b4879f0a7e1814359864f1172023c796832f0f4a1e143b9479d8dca336a3c2c7850c17182c66847858f3a1acc3c286e519c91e9631485b108b20a8427e87a508051e7667885a3090a0e1c440878510061a7435b86f704fa307a305c6e5199514fe66e8ccd19da12143d68ceb07d2182c674864f11723cb43ce8571183a14fc3f9883b0d461ed2305c48519da169c34f860b0c7a3cb43ce8c1d040620e43dac6c105be27fa305c3e921e2182c2b8881510fe207413e8c1c8f5b19240c786050d6616c445c8459011e345427e832f0f4b00bc5d4478f87d21e3a3cfc79f18ee1b9463747a18d1203923cfc6e90dce339a3ced07719c11da63b48c568f23039c8e446fd870e0fa437e91cf0f1d1e161f483870dfa1f343c7477785a63a345ec46ed80564932102c68b173e1bb4102477399b61b9466f476b99da1b9467047698dca3142184c0011a7e1e741fd8629061220bc311476784262a0c00744a599a2129467647638d2a0b0e00082c287ff0ffc03b476180be187a322c5b71a29190632286408ebf1aac0c6475b8cae22a2267c30902a5031e26780c68eaf29bc08c438987aa41aa1afc35f07111d3e2eb90e88e871d24010474187aa3fda269c10704f2134a39fc56312a11cf6168869309f50a368b7828c817b029405e4001914a2524000473b9c1e3dd470b47398242378239bd023200e175c8154731901a1e2c032423f8652472c11f472f8b0e32da396c69f0d462b3a395c6e516611ca613e827b175d1c962b584c48e3b1adc38e47218be613ea38fc87b188204ba38ec0210666039238dc7f5173a141c5c947178dca2bfa388cdbf15651c1e00181591ded1c0e04380c2845f1dcc11746f3844e3a0a041c07d010639e2376c55108c62e7a35dc6bd09f63c1434986ba8dc7445426146bb971e29b233fc00f08ca1c321a2c2132621031e2758345018d19ee0448f9a8cef031479d4659a3621b02328c01508d117ae2f591368c9b2a6c3728aa28c971b743a386de82f705cc0bd856702a91916263851519ce143c5004643870e21445aa46418a2a283c66c85251a6510f621e8d87086d18fe282916b0f720f92313c5ab0c09186e2d0886e8c2f3e4c34788548c1b269c52a827b05c23fd22c7cfd7234915f60ca851b18f50e3e2be838f23ba2f922bec9d513b2145c4eb42558c0609521c7c5250a362f4212ac6af091a14b476c857d236e3dbc12a838f1831056e3ca87990fbe1d0c3fb91a502b6163c91b45f997ae1ba45dd45f78dd2336a2fac6e91a7117ce35a83670a7a0f222f8c465080517be6d981271d9d048e0918da88bd72e1c7824541827212142a08dd0817302e450d85ea8bdb014498e45eb8d7a47cc8c645e582b61d0439f87852322238c14645dd9cea46922dac7db062e42ea2c9ceed2306053a2c8c2ab09f515d62ba8aee8b032fc45248199178d15fe24a85851e021ad40cf84f88afb1abc7b784fa8af312ac7eb828a85233f5c148454d8a9a21c22bacab505c227122a6c4df033e35622a1c6492139) (ReplayFast.packedGroup 6 0xf9c60046458126315c314874b19be0a843228cef19b216843538573090e1fc217cc7170f322e0462b8ced0f3e007c34d856b0de2024c3a48cc719e22f6c3de82f9103e307a17cc1ff0b8615ac13e8303026a1cd466f848f1a6e1cbc2af82f900211cd66118ffc8b87168c3ca8797100e1cd440b85c31ef2104c30847998e2e339c62b8ced128e1e7c00f869b028a0d043d08cdf012629ac60f8cc704fa1fd467785a10f321fdc67883e9104209f45d647f78c9204a497a913508311e6662b8cdf14d604e418b8dd10f321fdc41347f585421fd2413c94719be495c410c71f19b10c2e1858d7c903f3cb400f86610de11fd62d282730c6a1fd23fec6e513f91916324869b0d6a123409486db1c8619123fac6b30c9e22e404787fd08320cbc24091430fe9206e3728cd28a7f18a432486b30b6214fc22c480184f238e23d0c32d0f411d0e1a0869b0ad61d0a3fec1391172023c2b88317232d1fee35a85850dbd0816102864482570654287812a85ab04e416a452794d6269c2938a688ff341e419c454d8b0a15323fad263048d052e2c5867b02960c423f9c58901851fb665a87ed1f9a049c7a147ed996a37623efcb0115522b5c582827b24d1192e1a7864a8fb73e447c1840f1f151aa6363835a89a71aa416b84d28fab1f543ed8411081e3a8a3edd0cf082a3a9a3eacea921be104c86847d39b6e0a241b847cd865a431c3a347c9a11a1b7a3e2c4c30e4a123429b47bd97b607345c047b9845a2a4a00fc0b3003e1ee4194919d01da1ef23e0c1a7250d1ef619491cb0bf51ee600f80b30f6f0ca43d0c08f0c091c6619491cb0e321c7e22d871e8e330ca48e587a10e321bf436e47a18652472c37e87d122ea1b84344845d09da41823c2c6dd0d1a220a371c14302a20a1c802400180021b8a33dc0010cf51c0e00087028d77000435d423f800208fa1dfc001077d192e000864a8173000405c47778002310a0dac0010369068e00081a2816b000405a417d800205f22d9c0010b65035e00080d68e3f000438f47738002481a3b5c001174d1da60008b4c8ecb00043b2475f8002430a3aac0011dbd1d460008fb483c300040f0421580020852136c00104d91d1e0008c408dfb000443d46fb80021d1a309c00111d118360008bbe8c17000450d45fb80021d422eec00114a5166e000900a8aaf00046ff450380023aba254c0010ea911d60008474893b00044174471800211c21ffc00125a10c56000917c818700040614031800200c2148c001222907e6324821303f1017e324870d04261a4434490810626017c36d41f98c8a1b6a032cd510595007e03281f9003e02cc148831515f10a46355832b0d2e12542c28543117221fc148854d0ac215942ab840509fe00b492e4315862a007c059860115fe0ffc57d8b030b42120c5608aa916b61f6c6b643ff8a6246b21c7c6970e910c561c7801e8523053c24e859281672bfc3748ae280cb07e400f869715ae159c859806516f2333437e92770afe0e7418a8cb92712333c29881ff225e234c1a586ef03c62f440ed80b324f5019600f81f90ace42cc56b806524ee15fc1ce9389062a0ffc57f84a90a620af489788d30a060a440f18cd7070e07fc84a45038a064e2434b912f11a60a441a686ef070e3fc42cd90fe895349dc57f8b7716fe2dec241850315090ffe0fc801f00ca49dc18a838f871e2b5a18ac5850951019600f81f90f0a019493b8aff0ace1aac34b8315092a161484e8d11208622e43af88e71d7a21c218ac6e918ce31ac63a90630df501960fc8ad7003e159c3c28aff2166150c18a86010dd2319c5dd8c6b18e6418c1c3827b09061a942d08904803f182c0fc801f0aca17741ff81f9003e177403b879f15ae1dac2fd8cd919ce33c45ed84830b4609ec6548d6d05a61f6c3f286f70f1601943548b81183e0cb403745fb8dca334c6728bd709061a842d1827b105617e63f191328bbb00043cf801f0c6607e42b291210da230ac340832b0e3e07e400f85650f3e18cc368857f0f6e2b5c81e852f0ed617e43728cf117b617745c045f999ca2df45eb85dd83fe07346c08bc91af10ffe2c288b90a9901de000890d07f6044418a820f00ed0c56319864907f6044408b81c70d1207ae12b80e4803f182c0fc81eb07fe007c24a86b50b0a22e42a686cd0b2615842ab85391e15007e1ff879f15ae40f43b5801f198e336437d8cf0803f1b9465f890319a6339418a8483003e1a842d185dd0fb609f437b43ff83d61e7c1ce81f9121a150c1ff903d0a5e1dac2fc80ad0c1a1b9466384a5170217ec535460d997e240c5348b7d0bf7025c75a45f98c9211fc20c45f79ea216c489f85fa83d71e7c0fc856703d61ad42c288b910fe23fc92e887083d700040fc879f0afe159c56b903d0ed607ac35b8f2d065623f43a841eb8bee336467881eb183e120c2d187e304fa1aa441545f78dca240c6698ce51836425c24185a304fa24122bfc0010ace24343a486810656310407243ff800203041ff41eb998e33640f58ce68a9b1ad42a6857e8b6b1594898457d855e0472254c49510fe1f2c355856711fe12a4688429199760a444fb44a9a7124974309855709fd0e3e66a853113fe1ddc897429185a61ef212fc63b271107e657c8ad7071e07e412f8291094f0bac19691991e590a4657e829115522bfc5b289b88523)) (q (ReplayFast.packedGroup 6 0x1f1c0cd8a8085870b0c3cc47c793ea278453347418f8e3d2c1ef8740935b27644d649d79fe2400c1ef8de88e67140439981308bb308ec9ba8cb68a7737744eb8fdc871316842ec8d650b810a6e1be829b071110062008d2106fe0e0c683440187020e0c67a43fd86ea158c200853b07fa3f4a4f0c195032632aa4ecca17033227d24ebc3d51fbd243e4878ddc880300b42b184010a75275632d86e092771ad432d8a0a82430df449d812093a7174430249ab970e26a692f84f8934f0f5481c49918dca30824c5c6e517491ebe3d7802d0811246e48d8b4693131b944e54985892a454a076cc0901da00c24bfc3df07b242ba279c5b109e525ce01683a28a4725cc4e58523138525f631885d292e714a42928b4092e33e447128dce92d741f44e54929880e43bc09d485982de0d5a15cc6050572023a39cc4bb1b5d190631885af0ba5142e4948972884725c46fc429b853625ac42c842282431f1c39c81210847108c6e441318c82145428541278ad210fa092c12520b6049c7af4125826204947b349759bfa0f4c6fd46f58162183437a4973a1b63ec47104971a0aa0f6482c496784e20d2c10e830c92c337dc82283d92075257602783a292ab1154194928692a31b9454d4949a0460f64813490f921e3f8a4a3c32f0ed5250e4a38e0287130e244a14947a0da0f5483940c797fa3ddc8738eab21b6439406390d2928b37c46fa83d11bdd250e7008dfb07a237f21c4c38907be0f648334389871241c249fce0f07a2384249dc12510b225aa39cc73912d521661ef83d51f090df61be88591b8a387a285c93b0a4a142c507493b942e144c69949299252387c1eb8e1a92530f6c7d649278c6e1d3248ecd9b1daa1f2a48dcb1507d22ce2485c90b21a5221e1c18851110d24665078d33032a29da42cc85907a23862487c3df1fb9242e71083d521b524165cc82cc8c7f0dfc31f49038eca182c446400182da39dc1ca85690c6e30348528049000242840534881891e22041b4855e91ff174c34784c091eb18cc47a88fd8112021412448f58d6a116c17880c291d318d4044918091cf18e44ba45bf8b4616fc4b086f691cb0e5439f48e383960eaa288c511151122062478b5d196d128e251888091b306545b648d5a27a0052469c0f301e21d9240fcf2903ee34ec5e245898b12284c83a8ca48feb124471f45a98b52207a3e6c3290f9917ce2f988d6832f1a3c0cb453d85ae233226cc5671285124635a853c887700b421d408380fe020a1bac49109b101ae175806a86cb00b41ba41b78d5e0d920c4c261036d00160c48004832f0ddc0cb47f18c5e42a23a8c0850ea108568e582148b1329844d4819b14f9140e3f8840501fe1fd219ac3350a0504be09785890e8d230e4c586948a1b14344618c288a1b14642868c269193141c5f448c78d421a8c61848c59fce3f8c73e8fdd1fbe031c7a348c38a0e30ba413c635104e12f21d9d193076522de68c85f91a5d22a68378aa505bf0b7c4d84497805a125c94848a58652023a38cc2730e3122764138244913310b4125487b85e608fa438c63b0e9921a61f4878983fe025c74b45f9a48617e43c44861a2aa358436d48479ee6211a426c6b711b1212e2c2856310e10cde19b8655129907462c281d090931b9459e484783e6093c12248458d7e0b9a41dc6990b562792419cc5d0a1a317a417c6bd184920b64d5819303322852415c8f90029209e1a1824690430e6c3b2481f8b5a17aa403c47d018507b63748af080eb01d40f647f7891a13fa3faccb708c61fc20e3c1c70c451fc624785630fbf14ec06f855e833f29340cf90b68f7b1b9438847b7980e2ac23d0c69b0d291e6634d848f0d291e5e02084c287670ecc68b476d808e092a198c3310185166e25f859a8ec3064c777406584fe0194187430b848a0c2c12344bf9ec212fa39ac87f08d63cb235dc1150d750b5616a92428cc309fc64383330c233544168448988d6030a227c1cb2479052618b81488463113c5cd40ed892e16ca067c4850eba490a059c0a50ada05da00fc2310166129c00f8231016618440678329233a03b415fc6610e9503b6355832901ca46741788fdb01da1a6c3e8852d11a6199c23a82bf067f1b8c19f42bf849607a441a80511225033e39a80cf0462007c15f8489236d0afe30882be8e6b033c118801f0d561a6c32486290f961cbc3a58204857f0afc57f472f8c521d32067c0b3012a1c7c0674645848e4504185c04903bd033e00f823101661844300814515ae033c081830b057f289c5608aa9137204ac57d40cf8c6a180413981450d561a6c32487cb0832033c22e82bf0b163c9c296848d2521184600f869b0ad60d043a48021003e1a6c2b58749046249dc35583650682076c308848f023a2a4c3228b0115ae2b0455489b915f62c140e6810703fe3d52322cf350441184600f823124ee1a6c2b587490c222c02244c2d3091118461a08a931552073456b8afd160a2bdc13d87348b87437416844898fbe2a4a102c6490c520814072430b997e338c66d8c1b19a633941f4848709110c0e19486b710fe0c2c79642f98c9218a409480e525ea1a343448761061d08c63cf87b70e2e0be453587991702339c62b8ced0f3e007c0498cc717b61ef41188cf1031e191460f423184f6025c2d181ff0462170c3b68303102604d409c861119be) (q (ReplayFast.packedGroup 6 0x1dd43cd831c90030f546ca46f58dea17ee39a8f2d117a17ea37ac0030d7e1bd431a8273119e241c197876b0fe31acc30247dd83fe3cfa28ec51d14e11e0e10988a11ef91de6194820d08ea194c51c84188deb1bd4150c77914c21ccc4a881cd24d21b9471c8b3f05422cf23bcc32905f2023c5308951039a1b943a98fed15951d4e61e88011a951cce13c827b157909f613e85a10a0d1bd600191888cff1ad443d45078a0e120c792410d8fe204344fa8019003a1cfc33f869102a21eca33fc00f0cfe100a328c1a7115909b63b38c8f08ca09b2315c6bf0c0918461c0801e8a9b37b41ea90228a4f00ac0a84503a16a24d222ac0870116157216fc88b092a0b7a1dbc11504cd000e0018b6686e709fc308830e86b31b9491a43578a9a16143284303a16202c441d8220829b158c0a6888085bf0aec27f40f18d6e039201dc68f11a63d4a001c2df0d7e000c280803b13e221d428a856b0e6621e4078822080770b7c796832d00061404315803b0cce0c0a01dc631250e11dc1db803a860717f416f8f2d065a000c280862b0d321afc4f888750a2a074c1b982b506a6244c1ab82d3192248240c8895b14aa149c3728cdb18a231fc5eb42b5891a0e4c417822187360e4c481400385be000c3338f2c800717f400141798a061cfa076c0ed00621a4c1e184fe800705e47d7800282f30b7c0bc8639048a092c796873504b211d20bcc2df210a0b7c001862b0d7e1cd443f86b7065a0cdc318869903a60c0c3a58357015a05e424682b51422088426f8c9512f90c0e10f911d1789088625a8dae83a70c0c7d240038c56000c0e98639049618e434c8bb30f05074e315800300420b7c35f85390c622ecc11083370d6e293c3b540038c560b7c01d800281930c945d0403b8fba00ea001c2df0192000c5d98337065a1adc0f981b3932e4792064c2df0dea0322001c62b05be1bd4001803b9766069c22a40038d7e0b7c31586f501920cec5d982210a720cb401d8359032202b40018bfb186e287c5478c7b1531032635f853905a618ac19d8bb3044202b4001403b8b0a21fa001c0f90b7a2fec0018efd1e123c3c01d81b3019209a43bc875303a629c453247dd864a1f0237ac325053518ae0c782de8a470cb435b81b485bf148c16f9069210d0b7e16f852392fe148c7d787dd0a4618ac5b386f50c721a643688477176605bc22a47dd8a461bd438c8b668deb148c7d786f48e5710c410f46f58dea09e43ee85230c56008435185fd0dca1cac58d8b3f161e2a6c56d8b3d090a28523eec9330a4518ae3158b6680bb15ac02e88d319251bd62918faf0de91e0e98689548deb1afc5f385230c621a6474886a30d8220e43ee86e517ca2f745eb837f133d18ae291862b0de216ac058862b0d323a443248a690c3e106401188410de9148e454852285bf0b6416f45238f06148c49f4a658dca2e4a3c1ca650a461e0c35f89da94cb2994538c675219a1b02532d0870f071e0c53049d58d7e2f9a3c1c6a314ca1b0441c87831199210619489d48ebb1614420453d8eba2332291c8a90a4618e45b386bf08ee09cc29e8501076e23fe179835a8a7b1b9456586e50bfa29c436088390f0614f455943b7876e118447f4a778c9233ca291c8a90a4529c634f86a318751cb619482f88a4717f439686bf14c21b9454d8aff145e2b2c587809714e20bcc29180ad1d5529c628086c110721e0c29ec53d138529863728ab28a073244281410d8fe2012c0864a078d6a230a4a7c62b0c921d2c4a746f58c5602c42d5923322ce298432e8a0704361bd22e1c5c3061d29be7b98d0a94db28f4339494f8f4618ac5348673147a253a534c665224e1e8a533cbd31781298667987a3043603044a74a5d96ce348a52ac66500d9293e0428a4e94a717844464a518bbe3c12527cbfb1a0927764908f8e89d31adc4ee84e905a129362e4888c8393072434a4a49804e00a42dd4a418aca027a0e4c1c905210d0e1a18f7e90671924419908094232fec3264a0394220fa450144f9a22e437427c4a3988be11743704a27946a2c5404b8aa2941f199c37045f78c921acc2fb49e98aca4c0a1b8c9e90dce28020fcc213141e07e2101d14106e107f65ca8b91172e07f41014a1b8c523dea50bcf350445197e197865e885f18d41378257113a091c217867291cb2394538848714e5277e45486c093431b94614497f8dca2b2a4abc6e51a0124fe3728b1a91cb12142418a74800323940004347a156346a0f5c6490c52420430f868903d50a6e0d3835682f30d342c586de82ab05540bc4121868e048414d89de868f24fc3a0834706f924fe5b9897f127d1f7e1d88a0083d7282c0f58956894b1f7c47c80ff0ab50e261d8838888031004252495786720392165c6b702320b2a48ac9a11122245c4708957122a260250ac1ff07d2428a509c92b070e448a507c68908f128367dc836b0b75282e88e81e30db9282629b897a940f007400d865d0cb6086c201862493ff188431185b7080513a624c84e923921b7a0bec03102fa037427c49f58fe2011c0864209a422429201bc037041121ce1b5887293e71b4c68a861e93ab100c72489d493cb00a41d18c2c9067152436d41938336064a161cecb0585146641985070a3231822a6c5630a99081632482050db5080e2d082028327064c51c49e18336064c54049d993c2) (ReplayFast.packedGroup 6 0x153481047978506460a229c6b7065a06ca0b6c16d000508c6345823085fb4154229905c85cb44a48dc879685c30bf4170889710b60b9446542e18c060b8446082fc900b0ec404b8eb8879b3b941e68ed514d90b8e1718b2e8e0f1c1c7744801973227e48ce47f1834e0d521dbc6bd0c160edc01847e78c7216bc0ea85d28f5332444b1425f8aca097a38dc6bd0e351e3e34b90ea8e83008c68a45799566154617289c289ab1a6435b864901ca29dc36d87a30666390c23185510b150bf626a82fc8a0f1a8434f8d2e822f16ac08b44d589aa141a01dc821007515d62e3803a8a0f0b84301857487230e441cc860a85c30b8428388cb05c20bf626a82e685c30bf444b885b05c2228c035889f235a14042de82d30e8222c445383830af2218c46788928e833b2c8db867e8713270457582e115610bf617e84d50f521d0416986b10c021b24280878f0fce0e0c374838915e11f9e3f88ae28f1f2b9c17089bc8713214445f42fd85fa0b4c29183370f520e243a0c6e9154d0e261a08a2505a646dc300891d03521ea42de801f225e1d043c782e115e20ec41b68ae51de606fc40383888f1f1a5c54387668e8326fc1708ae88aa71ba457943898c6615a42a9843725aa353c3a042fd8f1e129c30082fd0f5216f400f86e9154e2b9c578838322ee35ba17ec2d3236e18043d485bd003e247440086010b7a076c17e819b05c22abc55b83b1035a3f1a17ec2d30d6218043648501137e26c44e386a50b4235bc1c483b1100618f43c987e7101e25343e585db062e0ccc2b882fd1369200616991b70b7a007c34b8ae915e20db45438ae48fe30b844dc47a993862acc1708aec8f4b1ba44db478f894e16f425187798dd21c423b3c9c3137e271c4dc836d13750b1e55c81cd154101d6358869700ea0b1a3a9c83d0da11ca64dd83871379143628689ae859700ac14082ca8e370a0c5ac46f78eae45e408c406b84fe0c940358fa48d4732441ba4409926a1022064c247049606e4064467f8e6a162c43f467d839a0e22118c68f0d2608c2323c51f09550c061c1830086db0e041b6861a8c234ce41d084c08bf3120c28289008bef11d4123430187621a948b48f590fc215c440883010db50f3e89f83cf087d17062db85ea8a8b40bc81983d9128914fe79a90a6824f029c093451987021e3a283c8bd0a0d14360e689b08a0f211426ac2d30a4513461fa81c6860318f418042fd89aa1344920932d05f9128e2de8cb086bf1ea41af4309938e0b9455b42a187060e0463c427d802e27920fec807143505de0528b66828f051c18940a5915207a4052869b076a07f2052c1e903fa15b435f82a10c7644c47d9918f0d0e02f4052863b22e615b47d9834701ae1d1a05ec329026e3f6c24486dc814b15b431d918f1f6602f432580a4817b165413e80bc814b15b431d80a51ae205dc06f8308868f0bcc0374345805e0efa136c26d06890c2660980fb0036263217fc8011b3100be01790f483fb1afc2de86f503fa44641398907065e1fc431a82730ed509f60dc822283fb076c37a40d78c5a035c845415b82b60bfa0f4c8a903d107be32481290e9210bc19c41e983d22d9a03bc90d0c9201dc08b868f0d120c2407241e983de024c0f441ef83de07f41a384a304fa1b94614842104f2238a251c34703fa07bc84386a30842072c7d38809107e27543604421897a1de423b434783de0d1c13e89a104f21b949348b9284fb108413e434783fa07bc35f90870d461b941a3867f10f10d1e2de86c1107220143888fa683fb07bc0fe83470dca2c6c210c2790d46168c4668a710f0e1e0440484a30ded0d1e0fe89a104fb1afc44541fd83de168c84386a30dca23ac5f28bb70e52141c38f8be883df07a40f7863b0e9a07bc0f4827d03fa108419486e5011e346c3a98a71039623d41a3442183de09f40fe86e5119e346c63185f90e3e34c213ec1ef157207f621081e883df07a404981ef03fa1cb44c581cd0dca22943a941fd8e5a2ae20f7c27d03de16f43728d1b0a3a007a0f7c07303d216f428686a30a8a07bc38f853f0e3629c43608b6103fa20e20f7c2790d4601cc31981ef248e073437288390f0e38e436088090b82167c23c8fd50e3e17dc45b85188a8b01dc0f4450d80e61c7c2868a71134109f60398ab9210e1a8c38f853f0dca2f945db8be904fa2fca270c3fb001e1d9c347830883d316f42a283590c22151432881cb0cfa09e416c8e3912ae07a437283ab1a0507a660584590c8e076c270841903d200740c0909d108119f62a289908c2315143728bdc8a8b2d9c454865114c2076c0e586e5110205142a2867d0c22297a33ecc3b0d66197c04788b906521e944c783ab1879151635f85d51c7235bc33e8279131e200c61a867f00be46442a283e90ea5220637288810d7e30a4445c9db14e1220652f87871012171641d85c490f704fc4c6487991922f92078c33301e118463c388090c221712420c6291816354c2fb46518ca22d9a398c279207d194600191890ca20cf442046518dea0b4c32886f50006210453086e505a61adc11f887915361cc456d48798e2221d66b78b3c9097073404b8e84908322a437a42558c02095241dc5bd0c2111ae34d9186832f11940cb414b88d6052a3d2c6470f49209e1398826905f1ad4425482d867620b23cdc32d10991dd62468f40863b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4202cc04702d6456a02bd1bd008e05ac23092ed25ad001e00280091fa235ec77f88bb08c10016003806720a6001409288dc800b00247e881ad00ae00247e880071ebe35ec0339053237237e477f846f20a2062c02c8e8b0196069c0ab81611afe3e8406d807d20ba112400282e920ae412430a824d046e073a03ec0cb00fa478c82a844705d2412412680b520ae47f471e4007917a001c33c40fba25237e2003ceff0e36131c0048fd100ae019c8298e8b009e46e407d807f010e02240458fa12092415c003815701e9001e6fc8035019611b471e80070e1e417c90d805b20aa108c67c40fb9bf200d402784c708da0da41b3905720aa108c832915a80ff013c23788a480af019c8298e8b237237e401a811902ae015c82d812507c63bfc642807f013b131c1b2836720ae3a6482a407f8232019c82991b91bf2015c82d8eff07c63a2c065807e806f022c82a804f1af613d41df8763006e10346a2407f809e055c7458df9006a02741d0840d013611ec387405780ce414c8dc846d1af6015c7af807f08460d9c47184e307960474118914680ff04640ab8e8b00ce414c8dc8df9006a413403f900725be496c3bf407f8232019c829807f20ae0da402885d103b60e84808859480ff04640ab8e8b00ce414c8dc8df9006a1044222807e80af04640ab806720a646e40048fd11dfe05847d0818509723a2c6fc803508da015c82a8423088e02741ce840d00fd015e6fc8057209a01f402d85ed20be27b4803409da09a3a2c2e885cd200e092c3dc407f81961c5404d406780fe0f7c033407f9d1610541bd846d00123f4404e807f08de03ea03fc07f082a032c08c81570e2a2f2a08cc009034e3f4207dd051010e022404591cb1f42412421c82fb1211027603c8df9209a3a2c07d84150e1e1f0c3eb8825013a13bc1128229200e417c82481b90716096410e90570c0e3b8207dc47b1bf101fe225844920be1bec82e40098012019e03c8df880130644033812d023e3bfc82d80dd12f200240338191025a416c46080fb1dfe047c06e8d7b0232136c272807f1d16021402385b30eca3324183860480ff3e8417e905520ba060c06680dd0232131c03f81588013019c0c8812d20b6230417e80fb20ba060c77f811f01ba033411d8d51058200240bf8e8a8013021c488816500120cc4103813e82ff415403e8d51098e03740acc057113e0ee41ae905281f7019c0c8812d20b6230482e81831dfe047c06e80cd00ae35ec346869101f63a2c03e8035113e414c1dc815920aa0bf43ab87b1098e486c120415989c635447d0815902fe234a1dcc0dd113e414c01a8067075a0f7c271913f20b244946a8905719223e840ab817e86bb23ac12040fb80ce0644096905b118241740c18eff019a015c02380850d221a34460811f01ba35ec45b8757057609fc45284c709c6244407d835d20aa0bf47d084b900fe0eb41dc88eba4361ec2471c0e712f123768dc8df8919313344644037a09a401c01b925b013900de6fc8037200d11ee915847a91a744fc82b48c9990a3d7a460c11f09be22f66428efe916f047c33cd25f1dfd15de35583390db90eae403857684c30b840528678845f09ec0e68fa703fe08bc1d5880304c20b4c3c98feb06a522c60648352914f0bcc3f848a58c1649b223cc69105f20c1423c4475866e1cd41118a0b037211d423b416380424a1c0b185a48e171c2c55782d7137d1c2e1708ac682ff0d84209817f0e16026a44fc4b91821208641088d707963b94016811b12e1225e00d8df290f321e444b8de707ae37a244bc3d907b6400a43ccff71bc60f8c7fc481b831e00823bdc53913e23c5a3bcc923168506de2b581b6817f123429686af250202fc1c989ab051d148e17585228e83065463f473d8a923354301881b19b11c960ff88dd248515262de801e89b31de465843f192c23ef41f183d71be1075e78f8f2a83ab075c0ea803086ef0ddc97a84630b56022c26c83f1018513661bb92f508c611fa232c631080f483c8dc85d286ef13641b48377080e43bc2a48dae880f18c42e9872503aa1b8400a84651dd6199c20388e70c62227226cc4d908091c968dd8beb09b323e423286e089471af439e449380a2012c4c641558ad625ec05f8725092605520bbc3410d7e024c0bb82e10b7a076c37a82f70ad61a6c37384a30dde01e400f90271bda0f8c1ec83df2052408c81091e311710d16285801e843f44641a241cf8042087a0b9c1b910f218a43bd874122e205cc2e48daf0c920ca430f8567237606042018a3d143505ce0dc874122e236243bd88791b22391c00e804d009213640b981cf03021ed20e7c6290c92073c339474190f219243a085671b5e1d043bd88790c5206e4723804d0092136410d8ec117891d0643c877b0e82076a445ca3d09d91d063d187410dc122066d781da90f300845e4426d865209b2007c7b30d22003a43bc687062519be337824a90cb180c00f46ed888a103c8ac450f8dda4502091cbb11aea048c6d645098a12143c58d4851841e0922420ce0b21320f5484a483f940a1b6a2f7c5ef1e3520f600c897290732b2c0838b2685230a44260482d90ee1c1c1ec8eb690433b6c1e5481190ca242a3b0cc7714d61d8450047df9b363b5436d47c7826214dc3e38c910796436a3e3c1310a6e06a47f287c7123227843ef882c8a9b) (ReplayFast.packedGroup 6 0x26d44d789c9045e26c216ac9c30dca1e3c4e542558a0a0c020b4c60312d502364d8885b05aa26fc8db86af04aa085416985630702186c4e189c11016203442f84730f9e1e2c1f4841d0dd2272404689b702d211dc22789b485ab10342ea84c70ecd05060a0882a806b006401a42c9921a1c7a160c62f10a10a8e2d885c08483123c120429f86b224aa136c261108903b635c80ec82a71b8c0a942698d7a0b7a044c089149d096634489f2849b0aa45374241805a0ff211cc51f110d08de242813905aa329c2f142318fba1e02114c51b16aa0e1c3d3421d8cca20fa10ac865041b1c5c58341cf85d646da0b3c60302ce2d020c5c51d1635059e35f88cf15660bcc03785fd062e2cf44e1869f15962bfc29489df106e1e340b3871f1071061625a839c82d3084c7ed832904da22840b483108307116c32480e5085e12a40fe417f929237b20b7c00306ee0cbc75f416b8d32192453b8daf0f463a942128a1b1d8202c203dc8b500f62f320b3c2d905450596192811080cf019c0d441619e2a1b1c79b415985ee24120abc67f0129055642a80028283005446a41379b6e2172097c02102a903a6496833304fe13a443580e9109904b622982cb13f104960c780a4823f22d455c411994062872088c27f0b8503ee17088a881c3008c89e40dd8b5a174a04ccb45165e0ec45834015813215944408014819b1a6414f40158aca36bc00a40b7954a2a340e68acc802b02dc08880cd0aca18cc00a83f7075e21dc36840cd819a18cc2b280dc819b03ec40380b70aca18cc04c8a3f0da223c407083270199043e28689c4821728c43888199196103ee05b81110c66026401085650879038e0f68b3c81c31b44343830c81bb005c76589e481b70bdc16440b7816e0fec2b2863301b6026451f86d117fe321c066c2e705de03346b940db8aaa005205bc6330aca02dc36840cd9d421b9c65840b78d021a1c04480b7026e201a05bc685125e02642b28633087902663198565016e36bc36888e91b160334122820d0cf60262066c0cd0c6615943688daf11d202dc06d820d04720eaa06dcd8b0d0e23a4319830d093a19cc23e8334819b02dc31985650aaa0fcc3688687061e155c18940b78aca115405b85650c66426c2ac40b789c2005205ac2e111522aec1f78ad28157011c06f816501e9027636383f08137199419b86330133201c339407f8c6619cc8ce847d0e8d001e7c4800680fb09cc31a87350d6e0cdc0c784750bed01668aa90b5247d015e3de8ea0807b1da44a54039825e4d1a01bcb45061202dc78b4035804a00ac35d400982a2054c00c802d042900160028efe800f13f427a4005800e00144dc4007800e3f44904803520a635ec05583ad20b219ac3a991c2800f001c00480f8800f48246fc8037006a414c0028157000e416401c87591d1500e60c8816502e200f2003c191241237e4066803902e2001a01ec10f271100e602b803520a648246fc803902ae00dc0028e8b1f7600f404d870f2456132c1d68601238626742b6843e80af35ec0b386ee807b103420989e70ee6415a01bc037001214e201bd05b001227c47c6905b00120af201ac035006e00246bd80e301ba20f401e80570b52281a02bc03d001220f429c8d7b0d5e171c4cc403d801203747af803720aa013c01e853120b500f6266873d07b603ea01bc0350012013c97b85c701c603841b38d7b133217a48a983ca806b3044004c0050012416403e905b007a27f401a905500ae0d9c259800920b248246fc807d20b600dc7af803d000a35ec2cc858d1fa241742338b87078e453426380591f420eec8a58705099615ec7454059809e021c0b080df0bba03fa02bd2091bf2002482c807d20b600d482a80371ebe00f4250800520a6316481886ff0e46015c2cc80991fa2131c08f4057800a40c438487d90e0a1fbc29586ed098e234a01ec3dd07c6414c6fc804f225100de03e905b0012416401b83dd07c6414c6fc84b309760b9201bc07d20b6002482c803520aa00dc82e858d01b500de0858c59229d00d603e905b00124164250800507520f5c05a84c7091a049406e81190b3216347e8905d2412016492f84f11bf23a2c43381a7007a00d402b815701e6414c04e90570c1601fc01b4125816a123403e83a922a1047e1dd81411f41046603e905b001241641eb80db800a27f205ac07d20b6002482c83d711921cf204cc58d20ba119c2c5403d89d600f420a835e80fb002482c80b5081a01f42968098816b002482c84b920a602ac2508005241237e401c90310e021eac2a4838c81570f7c9048df8813312e48298005082a3a2c230804725aa02ac6fc88ad07be0dc203ec4b920a6002482c84a1000a01f482a9209227e37e482b83df007240c42078361013101f625c9053096e002482c83d100f902667a4870080fb00144fb8537082a3a2c02390b301550026004807d20a6470c23f8a0508be026422d87cb0a6d026682e905520b60f4c26487750e7901f625d800680af0f6c82084ca801315a4003400580123f440d3815700ae3a2c03c8df9006a0314002905900123f44338904d00fa0264389877d259a09a203ec225045208b48248173200d019e29c856b0f89015e0048fd1023205bc0029059000f35ec3774005800a4b54002846d00123f446bd8df9000e3bfc23091bd0c76016409280570852)) (q (ReplayFast.packedGroup 6 0xb4c55788cd0f0e20243c082790c362c2c2b485bf0e5e2cb2009c05b017e180c89780ef235a066473682d302c218040db8b1f158a2c7446687870f02202400982cf1529004e736912f235a2b1458e8b1f0b4222bc45586af011a0b4c19d822504be2c645ad810106c6122c0f28215070a09cc009877d024a099478741b782c203bc897808d05a646b434b82150a3e0e0c3198acd2462468c599416182c2023407791ad033239b479181250429058689780ef235a1abc0cc8e6d05a61a5c1bd8601036e081c0eb8b1f158a058458e41d7811a0b4c0eb8228840f08ec24a82071a7e44ac92e917906c908a6564827916e2146c59841d784760b4c24280cf0a7a2b3455e8f9724960c44546821315a106de8dc808d01de46b40cc81a702450666357869701f2066424682b3072e068c2ef8e9281df023407781b70a4a08520dbc6010c061abc8d681a30d5e06dc1ce81a11e4506de0d18913054a0da46e18fb906bd068e1b0819881df44bc16991ad15962c3c4668787101203ba0b0c331119903be3008603167a2cec30d8214817f016c897808d05a646b40779277017e058430183490e6608540d0812516e105868d68b1b017f06dc2ff80be81df058493b8603225e023410a852505a646b40db839d03422c2423980ef0cca279c30081a3220207dc58f829d20da175c87d416180b649dc0b0912f011a128410a852505a646b456182790c0606845b84161a25e023425082150a4a0b4c206847306fe12ac3f087e50f761e2c1f29243063608541bf840d011a14948d689830cca279c3008349220207dc56e85d720d9016e046869700b605845558ab30c02180c55b81b7156a0854556839d0b4208a44c18ab10ace1bba0b0d27700b71abc8d6805b033218041b0405ba25e085403c808d07160c840b08aad0a3e36f40eb805b06ce17b477e86010c06106478e8673170e2a2c1a88f3913d5058610a82d31cda2aac55984730a4a0582190c38b085a085451086af011a46b41c68321054a2ab428f81a71da50a962469291054a13ea1c6c60122590e2e10a808d12262ab428f8f2307060e1e3018ab486e340ec81a83d120890c8611d832109ed0a9607382a486bf0d7c4fd42a5893200b400c82a512250c46189879106210da6246872112250d9624c88c286c3324407c8b87091a26a21afc01924b906660cc80f886bb0f2c46b8962854b1e842e38610840346e490484c4820309e4353878d101e2d6c15285db0902040410043498e320b520d1c6af0c0646b434b8029005a007424b83c1005e0d2485a83590346008413984bd08ee0c1442c41a3933a068c10b81f086b31a5c3a490b300410cfe08383b10a2620847c387271e550cc646888be864f250c4ba83e107b6419a186c30d220e44041ea8e4a861b0c3487e83db1c610c361e983e11c750c1e8568306861318d413988ad11621d3423043079272007a104c6a304110bf637e80c30dba09443394199891a0a3a0c9c491128103464eb8de707c23fba065c0cb134a27340cc89ce8197064c46c8a36818b031406880cb1b4503166f380c51d010bee53186e914fd0be6333919d04a215da174c6cf17bd08f611e873a85bf02ec32d803885b3009c00b81d8851b475c202422f88b6081619b80c283d31ba456d41c38dca2b6a0bbcba105a105a61c181c282b7007c30187fd14010496292851f163502364b582d900d614040ad86c905a604940b489c5011a1ca44de89bb13620974405880d0fc61e2c146415b824a05a44e2808d0e5226f44d8869d0d5a1abc35889c7137e26cc2d084830e6102364b58169138a1804092876702d227140358601138e04944dd82150c36202c3e78381036e268c04689af1386165c870406b82d2271409289b100d626f439484ab0fca1e2c0ad89cb016a1b9c4ac9243136e072c08784211369056e092815b024a05a44e2806b0e5226f425587e1101226c44b28b7080d701ac0b48125137605dc16981e9137e270c37289cb251e15ac117808d021d07a60bb82d3024a26c40f489cb05ee1a8437a86c103963b220f4c1251376270c0b489c5042a0db416c417783d205dc4df41e9938646dc4c4417782d2271409282050c02272c3738177136e0cf40f44205898e05a43b389c480d701ac05a812502b7180405a82d3137605a44e289c70b42190c4de91b70ecd01ae0ad89cb024a26ec03580f9040a02360b489c5011a0b6630089c6845f26c414988d102d217144e2420581f205a441a89a3137626c44e289af021e3edc04b8e89097208541c0884a80d7056c4e58125136205a4035810f05261e1c3c088170f2608bc4db89af0d2e26c40b489c510b61aac29189b304f20b544da807b139215fc10242d58e5a0082035c06b136e08be37489c280d7056c4e58125136205a44e2822f137a1ca45b8827b04f226d403589b2845f15ac859415b82d2049437389b70dea076c7938e1d068220d2092c9c30f4a26c442d8125134641f44e586ab045e26bc291825f10e226cc4e089bd138609e416a885b047e06d44da83170272056a16ac9b105a648c428b8214845f41f44e586ab045e26d434b8225024a0ca48ce8fdb05e2005417c833e845f26c40b489c5039a41f44e586ab04f618044e385a11eae0e943ca881500f6272439782c90a6104960b489c5045e1eb409289ca845f05a44e282d50042) (q (ReplayFast.packedGroup 6 0x243c0a640338c5e1d2c019862f005a1a44246803d01a613f430f801d1ba500ce016803d0d22424424680d3003a18bc06880b9008a00cc11987b509da100a019c62f005a1a4401e801d091a034c05c8045041e034413f80ab002e0b843288033007e012c0a680530c3e291c35e82e106fa0aac24484fe80a70b8468a818111660aac1be40458c4217c43124033891a00f4069802d0156194405c80d1058200cc022807900a5011600b827f0d7a0b842468045096a053442b84fb05560ffc28540b98c5e1d2a055c62f0de100f631786f1005a0a04141862f007a23f401880ab06ce0344348860d0c3e0dd413f82e10ca2090406281a9029a04cc05c40d18d7a12342968591236d03160168281050600f4055860d0606073c3da40b98c5e02e43348898817318bc34d917b0cce12d412592d510f102ae0168281050618bc01e88fd00620dd4181827f0d220b84246869b0e7e0a447a9852d0ca205340559129017203140768604818b0aec15587f0817306a417b81330c0a0f0c29d40ab84fe429c141828111fa00c434884dd06f2322c35e82b8807b00b4082803c81070df46e3815a807b0a040ef40338d360e9a016c02d0a5a00ca016c02d111a16dc2d585b90c5e244c01e811520f623f4018804b049624ec254403d85462232019c4f30c4e2232016c88d09e600b42968626805b02e435e888d0b7216dc016803d015616ac279862f05c2123434d821f108e23f43b18033009e010402380f30566092407f86190c3a05648db8671054649bc04181a9144a03147ca8fc31f9a37647e48fc51f9e3f2c0c383e108a2488a062c0c5052a035410a89d707c6034206acddb1bd637946ea8ddf0362114406a41598ca206a417b81331fba3f8473e8413162900f6246869b21ee1d8c079803c817300b435e888d0b5602e20a6ccdf02b62f6c62b8ce70e8229aa05cc62f091a1a6c10f88fd0ec6011c23b402d911a16ac2dc84f30c5e1af408a802d065a02e2016c88d0b5600b205cc2d11f02211a055c62f091a1a6c60287b30426037c05583bf049100f631790f719220efc3b680f4805b0454141802d00320094015848d0d361af401e852d1a2618447ad817c807b0064012802d022a123434d86bd029a0bdc05c871b0bc200f20a6c115050600ac35e815922c504ce4ec89ac825f2acc91e8ada825716140cf8c9a8247174400186031a450416082822e819f2ce45918ae1019e2aea083c3d71da504160828107065a3cb47a286670535041e0828fa31b061adc17089210c0639dc4778981122e25b411b8f451121041630189dd0c06233c16c80031195040604580850faa0df4498403985be1ad43aa80390cba1fca077c5cf0de1025e0a881ba80d31c4408781951461016e894806c8027004c046810100d2016c89781b710e20534097808d00260b4c8d68215012e2b2c5648ac3032a11cc2b984870b3a1ffc3f58601235e2b3a04bc09704f204ac4668b310f02121c3c684d31dba15c418b9042812f041c5588ab3032a389c18c813280d30584046801301de46b48978013036e02340978aa5012e2b3402d887115863b5c082897b15920894169833b042a0e0479191b9024636f40c8834d06a201a463f85ef1e1e0c741314097898e075a02dc1b7011a004c26391ad012e04740cc805b03af17fc567821506ba427a0ccd1ad0026131c04b811d011a03be0838ed6812f04bc0db80ef011a004c26391ad0e4e225c64888230332025c0838f5d03ae2a2c0958dbe83af46b48978013011a06dc09784c70e4e03bc44b8c911046066404b81071eba075c7a781950e21075e1a891bd1ce608b47b64097a25e46b455280ef05a6004c04681b7025e131c39388971922208c0cc80b705261e1c4048a8d159a482443e91bd1d12025c5618fa70e5e2b420ccc4c70bfe185c10a83cb0ea206645618a8d100a2b3a0ccc4c7020e0cfc54f8e72825f03bc0468013098e46b4511810703321c9c44b81d710463d7451885ff025e28ca0ebc0ef145e004c04691ad1446066451081b710e2053451684870ae6134a0a6c0ef192206dc34b8563077a123c62c83a7029a12920ccc0ef235a004c0468a23020e131c0cc41b781de44bc0468013098e46b407c8509036e288c5178a29020e265476b85710afa410a0dbc013225e023428480ef01f20b4c8d681b703ae2b14565902d1d1a264c0ca87e5157a09dc77c8745069a431473d41d78256198c58d41b7811a131c55281070333047476b41618026131c8d6811c81df004c04680ef0203144c10a40ef8c0649dc0808601162603bc0468013098e46b4097c33f0429040693b8101073a49dc1a086970ad61d24097912f235a1b141ac8136820304048d68013098e49dc08e86971f0606842b5896918b21d24345869308121bbc3ed40efa35a49dc5618acd01de2b2a080c013011a041c8d68acd24ee2b0c263883901df46b40098601159e0db410a40bf8dfa467202dc1db1dae3bf408380b68027004c05f80ef00b63d14594405b811a004c02d8b17017e03bc08087ad165a2abc8d68ac704f21a5c12985a315b21824592825f152e07341d241018a3e1cf2077c013011a016c58b8a2b01f22c9c28d81951e9902fe8978013155e023402d8b17235a2b1c1698b0b04f21cf41bf851f16e1016e009873d225e004c3018b29235a2b1c3008b2b0d4e) (ReplayFast.packedGroup 6 0x18d42de88e90d560bf208ac47f140a42f2088c0131d0d0436363823e82031e74080801e8213247c37489768203180c66f405580aa01f207fcf2702a102f635b827f017903ce40d81d281db1aac16588010365037e1968f2d05d604b206ccc03031208ac80b40d5883e0e7a069c6b70d560bcc03740d18b0e0c52037c6b721821a043458353017201bc13880d50aca0ddc06986e10ac2194c381406f817202cc1a986ab0d02034406c86d10aca01bc05681db0dea3a845138e8281b319b41a940d584e20c8c37080d38b0e030a068c6810cda3a42066c0a5231102e605c83530ae2283a064cb39168215cc59740b98d6e1aac0668b3916822b4c55d80b916462d944e540b98d5603340598abb0d6e2b4c1aa806f1546064405c80c916722d0406892471686121c4938faf144e02b451a8ead02ba04e42c586d308c604d457087a317fd03463558abb0d6e2b4c13c84870f021e2c8c88b5b03ba44442d38b4307ce325c5a340cd8d6e1b945658ab30d6e01bc35580b9014a1b945988487167603240668b1b1a6a0232066c689124e05540e591bb124a169c59f862904b24bd2064c6ab0d6603164248b4481732cbc3728b26816f28d45518b1512362d1c3c48ae0816700e404640ab81f206a40998eee81032ae45f08a4b17de2ee44348b5280bb1d3c86d40558d323e940c7832502c61f02029cc870a962252027c64908b6150c094855713fd00e601c82d7016a014c3018ab500720b5c05a82d30c022adc10a912f0a02013c2d0805515560db4321870b236e2ab202ac21500720b5c05a82d3006644bc2b48aad0a6208e41648ab880a700e416b80b5070e00e416b80b505a6180455b8053157208540278239155a46dc557836d01262aaa029c38f0169013e01c82d7156500e617080b500721804567404b85a602d489786c3047d00e605a803905c200cc169889b0eed00e605a82e105a61aac019889b157a06d401c803d84e618d44a34039807202d41708603159a02dc162403985c22a92019c2e105b5003e00780ab0079003e01e802d000e1a6c0f7803d0d3618bc3688039002e00ca003c03d0e5e00f431786f1007a0364016800703f2176441740078d361ad4246803d021a450400385631a6e166c0e84007807a084c31786b512761e0c4ff86d909f2001c00740498c8a091201ec02d006a14b40098fd8806b00b424686b5006a2d9c43883410d360bcc01e4035868200b4179803510e21ad4246869b007b08fc50b8826806b1ad4016848d05ea06a401e823b0096024c31a80490e96037c3d780352252371a025c019009318d43a58150807b1a6c2468d37005a1ad4543813303520bd417387af12363f8201dd271049500d617a82e703522d9c08c81331fc100ce01390b1006500b6025804f006a00f4016848d111a014c01d8051009a1bac02489131ea61b3c02a827301921f0202ac2f71932137c45c403b891a1a6c01d86bd24d6013a029c03d14a5013e31a88fd045d012e01d80350c09011e35e869b141a2232020c545128a0f7c4d3403b807a2234025863911fa011c08a803b0082472401a81a700a5011e01e888d0b52011c25a8070808f00f424680cd111a012c023863911fa01042d78035005a1af402e873f05ee211c25e816502ed011e01e888d008e16a2025c03d1499011e25b8070808300f444685ad0b5e12340668035005a1af4170869b04ce045403885690ad6158c0848041076e08840ea804b008e0c240ac404b807a223424680cd006a16b434d82e10d7a099c08a80710ad2010403c81d5044215ac489816d09c6069c45680458ec204cc29d40418c72005c05d90bf11fa0fb423f85cb020100d601a8639008214b401e848d111a03342e588fd056900d685980410a5a00f401686bd091a1a6c36785690ad6158c25d91b7111a0dac02283eb006a124c30840458b76080c00d853e806b1af48a385e114a200d48e48110808314b401e802d0d7a123476c92810566244c62c86cf236e223444b81bd0f5221ec02281e70bc2010452840458d7a033442385eb008349bc088403d820a00f4022804b05060a0413f802d091a14b4020896f122500f60228341007901160258283050209fc0168045009d00f601e9119045d014e94382f6807b09fc016804b0502123401e84c30c6a21ea01ec2e104fe00b402581790ca2053401e82810d9e263447e92d500a608d402a882705ed015602a88ad02650156487853b13ce20c2029c6cf050209fc01686bd091a1a6c18592631dd62f12022c5690c7630b40228055006203d41b7819c809f012c01e8283050209fc348802d0ad218ec616804500aa00c407a837901660fdc040404b8d3618d441486350e9600f4040804b0ad605d2025c63500960a04141804f010a00c41b392d50442123434d842d126e1af417084fb05560d12027c02d04fe0a0422685d1050200b413f844d03be012e140827f005a0144025844c808b123431d80a301a601344c64041891a12fc367856b0926244c8af887a807b18d437881a680671b3c0ef88fc805b00f401682830c5e00cc37880f4807b00cc317869b009e0134023803d0ad219bc220403d806600b4026862f0d22011c05c824b007a14b48db82ab05520a9c25184fd0cce187a01ec033009a03cc32882e1005a09fc027862f008e02e4125804108ee0bdc0d481330ce2)))) (q (q (ReplayFast.packedGroup 6 0x5142fe8603009a00da02cc273068612f202ac827174247b45d9404d80861b940b3404380aa0092014c45b02590096301804d066e04140088631207a17f4014802500b9009e0368214804b009c01282d903e61e6c5fc8088805318c434884070d6e04142fe87df0052174410a86b705c2295440882a70db900a60828011207a01643498691005225f41c880428053004404380170052022c16c8443086a02240ab8bf880bb0cdc35b80c30ed61cd451e405b969628ea02ccd8306661bf44a6404d80220414299404585ce0bdc05540438022180c2fe8003006f08545918b2f162a2d3c04c863e802300345b386031f1e18c401b801107260372008c02b0022123408285fd006e180c011809308b62fac00683c900860a3c30182e70c6212e42e986410aea1d440ac40438022116c2fe83c9020a00ac1528011020a003417782e700462d9c049802b006e116c5f5807900864dd492e86df0032039c9ab846b004202bc2e38158808706b40ae40378bfa0034008810516ce123422d802b0d3245049b680371b8246ec0f089131ea60f24296806705ce0bd40224011809a180c049802b001a18c42fe83cd00b2004410e86730f3e010c00d853700b5010e0ec80430105004631885fd001a024c02c86030006174c29b868f00220b9c26082f70f8d0166006809302450136015800d0c62199c51e86db0e96162a015c0930c621acc00686b5079a008c35b8b670d561a2c307802b0ac6157c2348da70dae207c17782e7168202647b88299182900ae011800d0c1e1acc35a86b70d5618c41e682ef05ce2d9c48d809921ad00360158395073618c437880230d3217f430185c713a60554006868b0d26123424787d101821cac48a81c90cfe07da006c04d0c0617f431886f1004600341ab8a08801b180c01585c70bfa274c0aa89cb237201342f98393073618c437886991b5e12d400686b7020a074c34a81570c150036179800d023a1ad4152404d8e7200ae31886f1004617f4015835718b2180c29b4037809a3a3a015c02b0c620304011877100ba041405b402b806e19940608023006e194c5fa86310ee201740ab80a701620c5401585fd0d320cb402c86d90de2180c47f80ad069a047405a81310a6e031a058c80722d9029e3e4802b8c62008c0608771006e01742fe86890d3a1aac35a897d1daa072c0158b07080e020e29b8a5480bb00244478882806f008c31880c10ee200dc19487848057145401540378c62029c4be86991e5a01cc301805d01aa17f48dd83cb01061a2c378936d01ea00da041d36d241e3cb406086dd1d1e046c3b586d10962020a053c05d0c06030401186310ee21bc434c868f0d123a3c36d80e1024e029c05840d59e5a02de039871e80bb008c02e86890db6038479680730c06030431887710de20ffc8b685c9015a02c600180b680bb3cb400d80190512007430186310de217f4011897d11f611ac1e5920f000202c408d80830ce6281402e86da805703ec01540838ce20d3c1a5815d01f6020a058c63111f63cb4301801b00320a2423586dd00bb1a2c01bc537098100ae53086590385008e2d58a77006e0174396802312fa499c75f88190861008e2d5864900ba1cb4232818f0c6200dc3788603192e008c53b869907360e5468e837702de45c401581c502363b9c0588bbd196e1b5c16140b1869e0d2c36884bb02b9017601b805d072a253a02ec037192e008c53b85ab216225f444592671032100c0b5821702c500de53b85ab00ba25f40b982ad02ca00da02ec05d192e008c3248a770b5642c434c80b10d6a04a40828d1d04ae0ce41cc82190ebd02c602e86490c06325c01185fd14ee13546a7884f006e444c2d582e705de109c81e80d508ca00147108eab21d2436c285867680bb325c53b90b10e5a045c058805d1436299c38f801b00562ecc07b8036822f29dc85881730e3e0ab401bc84f192e192453b85ab006e1cb40ba897d03723afc8b88431022e0dda0bac603109e325c01b872d14ee17f4318869913a6017450d8a6710a62eca02ec41f13ce48cc10d403789aa192430182ef14ee17f488982e7000a325c6a78037168a40f402e40378c0640f453b85fd09aa444c64b8d4f0c921afc42282ef000a436c87485d7006d059664b80232162192453b81291a3a095c164816384ea07f2060c0c1065e19548ba4161a3764db424f415f9a4a0dca004c6b517fe0ca43ae802108ae05440af800882bb371c4e5410980aa0d1a03fc7e701622e82019cab102c200cc3db810902ba35bc406878b00fe0e249238ac882c300cc3db81091ade20343c582e1052505760198a9882331aac34b8193123904263008b3482031a9433e407f8c0200cc3db807f15622cd45648d6f101a1e2c47989c080ff09ac33f4033823200cc13988cf0dfa01fa019c109006503f65b586c710f100ce08c878f0c6a040435585bd0d2e180409680c108fa116c85e91d72336119c0d2876b0066420406b84cf046a1a440498439035e46e44168a7514e6095453c403382320404096847d0c6a1e3c0d290bd08ce475c22d803302ba10e48dc81190f1e04042de8093107a03f40a8882d14ea29cc2fc8a7a82bb1a5c96a899b02b701b409cc6c706f904b606184a90c6a1aac34b865505fa467412b84af048d046608c860102022c945988b0d06da2cd208cc11508b6) (q (ReplayFast.packedGroup 6 0x345204049801a0122084c00d052d0416006813681f700348bd40f7801a1e5a07ac00d0ded03ce006826881df003450b40e7801a21ca070c00d1d210376006815281b7003475e40d9801a164a06ac00d035d034e006874881a300346db40cd801a0ac2063c00d0b4903060069152817b003434a403984da00e205cc00d0da1027e006809e816f006c00e85ba8163003435e85910d2902be32486da80c300348754033801a0ed2000c00100c2180c2fa803300c100060308603000200cc64f40618002018464e86e51945018637486e71a79001e003805e807300e44e5400180020182031c63d0e49018659c80330c062cca006c0790a4200346b18d5a801b1a6434d80b1001a01846ca836712ba359a030c06100c50036058821507be0034057866500c6018434d86990d961b3413e8467016d018634b869b09ba14ba006c063001a1b2c33980611b3d02c605c82150d321a6c1ce8d57016102e605c8d631b3102e634d86990d961b3413e821507b2355c6cf866500c6117405bc6810132016416e40b185fe0f841ed8d8e80c71a048ab800d0d9619cc3278062801b362c03c869903b602f4338800d017244fc36686990d2e1a6c36586051b1611640ed80b7079e0e7405880571abd02c60588215001a1a6434b869b17062e345c48b8b0a222e1205cc215001a1a5c34d86710182365c1f180b8818319c410a86990d2e0f646c581db00ae35da058c699044a076c05840bd8d2e015c6aa40b78d320034366869b0d9602dc05e913f203e10dc0d08d92817b085400686970d36365c1ed85351b3d02de10a800d0d2e1a6c1ec83df07c602dc05cc5351b3102de00686970d36407c29a8d94816302c4112800d0d321a5c34d903d00ae35e2058c697001a4222057c6990d2e1a6c055c083080100360318683001a02bc05b800d00c61a0c05880ab00c61a6434b869b078a09cc0ed831513e235e44318892816f138c058c667221902be00680af0156018c3408687059a0d2c806400d815e02ac0068062815f02ac15b871e815702ac6c5869705de0b9c34c81db00ae35ca055c6810d0e1a5c0558251049e036a055cd8b04e901ae658810f03361c42031c6990d2e181200fc0a70152004c280801f007201aa00fc0a7164216f400f80a9002614041c18ab900c6256456f81cb08420b1a054c083168d029e2a98b3e814b18b432d84d0813712a431a876a80db01b4041c00116cd01ce344868d00e501fe02190d480db01b43558aba80e7160c36a870c8097012c173406f80aa008a036c6ab00da02d43558b230d6a2cbc6568b4080db1aac35b8ad280cb1a4c77690b516b9010e021832923961ad43258003017a241a021c0030652010c43f806d1fb5010e19480430d6e3cb403283730bce0932021c0030652010c0a586dd00db01bc48340438652229a001c0130d56043430180430c02004c0018d9d140a007c03c808d007204e435580130d2e3ee41ce8dc30a5a12b406f87d280871f2c43f80950df900362f38f2c8007000c359865712a6192c3ad865f001900162eb80048057300c06c86f31d39000e01580030c0900ae00986ab021a1924796919d0f9602541978ebb001b0ffc50d4003809a008a000c001009a020a000c083004a0004052802b00e6000c22d86650131000e0418003014a0034036802b0d32010c03f916d0d7e026c169820d0dca062c559409b8106000c052800d1e8a01b40158699008601fc8b686bf016a03e43bd404388b60006041806d00063d140068001013618dc2b4816d072a0822000c00d0106000c7a2936d00864a2c0004043814a020c015869900da17ec2e480a6801b008c04140038106000c0368699001a15bc47b400d801a020a001c0830086020c00185c90151029e9b680a68153020c00180ef00da020c00180a526da0b6401586990e3e029e287816113a10296015823f01061a64079926080571ad4041802b01371b94559857916361454538408381060332037c6b506a201ba044c711025d021e19480b9047d020e19e862a80ff140c205406d8d7e01b43df80870b0a01b479680a5060e021c044858500da3cb405288c7028a01fc372871101050226044809b0ca2072c043858500fe01b4053864f0a2a1b945598adb0a0e098432c40a780da022404d86510396021c2c2807f1e5a029446383b30dca020e0418ab28137021c04485850a2a1afc52080f90a66359a04cc7470db902260448091010e161c35f874701860cdc483408981220344043c87f014a01b48c4408398721dbc56d407f8652472c3ae86bf01a601fc36e82f3031e35f413f866102be0844967407f81a606d2038c6b51a223e7c0958eed0fea2612036c06d0d7e27c403881cb0dca2acc58d8551052619d442140718d3227a4001406d8ac601c400640678fd22c6a02cc67101350156301804d14b901165b3804480772274775801b015200ea026c043009a180c1a3404d809a239c34c85b5028a0cbc19480670a860152026c8cf0e3e180c08483290bfa01b413986390de2180c021804d00b219cc05a82f300f214dc76a850b0299016603682730d32169431c86f10c06042449380c100b201fc8f685ab09da11fa03fc477085a01fa036c083009a01b2041c0c10d321694467856f100e09cc46786390ce6180c3298747021101b67a285fd0c0600da033c6990b6a) (ReplayFast.packedGroup 6 0x8c56a406595662b6c0118a9a80af319450c911b1a8d0146053808d245a09ec0118a951fea2a6a024c17902d6008c0bb40318062016c0119108808b1adc1958204807702a4041816d02ce008c0c0401782a2445c0758044801b01544744003801a005c001803b00a100f63748ae8802f000c00686ab0072116c088803d002e135c0c6403d82120f2200bc45b001a1aac30180170c6a23a42548029009e03bc0244017801a1aac0018111002e085430186c703b602cc0d680790a7601ac2a64017801a015c00186ab0c0600e41ce80d1107a0e8c319801b002e0a2401480c1016e03940f5803d083e033a031c48109ce08f409b806280af000c00686ab00ae14b47434057800600ec00680518d561f243fc818c807b000c17c800c8007003402b80130a5a047404a803d062a01440818002807b004c36386ab016600e4296891d042a180c09d919b00f2117401e837d03b612d40df817f021e371c04f800280af003400980950e3e14c2022d179017900ee00686ab02220034355803b065601bc8ce90c7008a0c5409e4045801a00e43558045021a019402b8531007200340e086c700761aac022810d00ca015c48e82150c06123c2b1855f023a036421d8071022a06b41728121020a3da40bd407180060d6a037c2bf007200343558045021a01942988057a13a015c09540658d56045c1464063952a2a8454d90cb153900ee086803b022a003201dc065001a1aac01c806300ae00ea032c045001a1aac30180390682123c2b180d91a56156c032879880af04244ad403b801a180c1ce821500c600ec907805680c718d400684190ce609bc2bb40578166015a01dc00d0c060e7410a803b00c64b54013c129004d018e25e800d048609bc33385768077011400686ab01de282c31a803b2086151c9c440578272295201dc10d008a003435580ef1416088c10580570aee1b646c6863509360a342ae85670cce00ea02bc01304be000c18f4045801a1aac486832b024e0112028c6a90025011600686ab1066034a01bc06100ed008e0e6923d0f0e1e0440b879304f601ea006c067001a008c008c0390c0900360b08039018a02a42d3800d0022020c0c588db0089003601c80c50b4e0034036816f02e605940ac87330c9a050c0ff86e902be00cc0ba803700a202cc03186dc80a315c418b86d90a8202641958000806f1b6c36f863d029100360b1803900a201bc02a8215002201b4054863102e6050c01b923b08b600045f580e1001a068c05982f30ef50146028805700cf013452e4051810600e40628cb302c2011614581648073193c02285fd00a2085403386010106015c01c82c9213a02a40008fa710161f3c0b1818900e100e62fe808f00a20cb4300806703b6015c01c82f30a6e04c4814406780a2180402640518c022972022c6330c020144026806100890146300808f00a2094431988b90c9e1d3403383290f9a02940f1845b08c617f4054852f207a076c02b88ec80cf180404f856d0c6601163a6804480a30144319808f0c9e19cc23e86010aae091c3e68a5c80a318cc047864f010a18040288673100e0cbc52e40518c66021496a8601011e22e423882510fe6030c233874d013e14bc2198026807f3f6c06e86dc806b1ba40b9403183d205f2003c0ab009a18d40338031000e02a402a8333068200d4438829f00a20924853803f027e0064177811b02b9014631a874b00020fa402683410106072c07f827710763ac4884880310da46444c3911105c5001e00380318062025c31a8067016a091412488fd006202ac02680c7066601b437e82ef09521b6c22d832b21de119c2b7805105d202840b8811b062605748dc8612816b00c40e5809701520154041804d0169026e22d809a812f18d4027805e80a30a1c0a3403180c2044a017c05511d20054793802f012e050401880a300a210e207fc0ff0625044e026804480cf013410980a902260054000887100aa019c242821501060e0c9254113809a0a7c10a82130152015404185a3060a07ec437880310260cd47fd800102260caa067c3390caa19ca05ad109030e2da489140ab835a01360c88215009a020c31a896b016a14e44f880b9015603e40b0814311120e0c0e58f2308ee10cc1ce40ab832202d44b58215009a020c139814d00c20004055816102e6050c0b188892476072c0678db501510646139804d0c6a163c0268871140a22e4302408381062d0a01bc083006d0206041808082bb020c0ae40c981060322067c083019d04ce04181328317020c3bc418981062d3a0c3c0831425060604188ee82fb020c625417981062e320bbc08317c105d60418a3482e7020c5a0416f8106232a0b6c08311c105ae0418c5a82cf020c48b416581062b820b1c083162905860418aba82bf020c57a415981062b4a0a1c083164503de35b8333110a023c13f830f00aa031c0a1805301ee05420aacd5303ea096c14241538ade02e20a6c63501c1052e0a68dee828b02cc07c893c820f1c1c0838eb6826f04dc0a2814b044e053681783db2069052e84783db1081051609b83e107aa2104113903a826f04dc09782271c160f4c70341379bde089c702412f9be20f4c6fb412d86e204b481983d3207104b61eb83dd205d04a60598138824f030c2ab92588247002c04640718702105a006c00d00e1045e0068502821b))) (q (ReplayFast.packedGroup 6 0x1a000c009000e001400586351a520004242800f042a1ba40068ada801f002430188e9066602fa006cab305c209ec20d89c280170b8400482150c06001c00586e915662b6c38881691675002601a8007800e057c002804d05aa000c17086b7066e009439a818f0076030a003c0050c06001c47480090e32148c0014009800a001c1a08061042a0024150863501c200045738485007200345a8864713dd00363f0880915e2097457240098c062bba003c6030012002c007800d0022001c18b8cb105c2004c5538cb11ade20343c582e1247a2b52009cc49178e2dbc657827b046248f2008c0090016003c3018aef0012002c00786030d5603944a6863d001a32c46b78803102600445da811f16910046004800b05c2180c0078cb1001a35bc406878b1146253431e8885066e085491e8b5f02021fcc623400f800a148c135809102ad003601c8af080171c7400240098c06076c10a86ab000a00e4001815500660b54010874305e211e46028cb10c9202bc1ce81190166003c5784005801200e4071800d0072002c3558009002200143ef895b003a3a1c36384e30a5a02cc0d4912902450016006860300221994002800900261b1c00a821503b602cc0d491b902fe042c5b54015842a076c26c80790081004e00686ab0016002474340118166003430180050012136400686ab0db600e40058009002236747434011801a001430181db0072002c0e0800905da1cda007c7370d8e003c67e812c801f1534363830d029604bc19385d707c240ea006ca5d0013002c00180050e5a0ca45ff8009001a010c74a86670cda02e436e86e10a961a342938966801b002c001872d000a2ffc1948015012601b401f4009800a002c001872d0012021c086807e8017002c07d800d1e5a029c35b8005004a00344a6833300163cb41708215001e076c00884d9035202342c48fc10d8e0abc3f68fcd04020492008c94d06660b8435b8f2d000a008a007c0a90062020a005c6cf000a0cdc35b800b001e3cb436d80110656043413a8bc28023162c05d805c801f001435b800d001e00e401286050d8e257c50581db00161f7c10a82e10cca199c29880df035203b425a86d9027203d437c802b01962312007c6b70072002c3ef800d000a00940078665042a076c3028013035200448dc86f922524824096801b003202dc51892cf01d2053c083401183b600b443c400f80161b3c0068005004a0cdc35b894d1e5a1b6c199800f0ad2281413a8672801f0af4008800f003d004607c81a90b123be2007c6b705c2008a005c0390016116c19b81f0801700440068005004a1adc01c80270002005c6438029001e024c01784df00161b64302833700721b1c03a400b800a1adc0068a0b004a0b84796803d0d8e076c03c80510352002c08788de805f003c0498029000a1adc0068039004a00440138017190e282c10a8037129a00f4364802f03b601e415786710856018c27d403d9e5a297201bc005004a00e410a86650c0a00be002802505c2129c0ed8079035203f4016c06907e1003e0028039001a009435b8011004e005c6438001042a0b842b7848d005a1b7431e8665001e00bc29680b1236d00be05480830a320122007c691016e011c007402d8022009c2b780050072003401286b7002e321c19680ad005a1a440f38047122614b452e402d865a003400280250d6e282c170888d04ee0a9c8db80a901060204934805a8053004401382150d6e2214014802d0ade123406d87f6805b21fc0498a5d0d6e1b6c332887f000a009417081db00f206a407e814500d20272014c00d000a009401c8a49045d009e35b80530255004601c899d00221fec2c2909d0a9e065c079401180722674045845b001a001401286b71252102c02c8425003a003e10a82e10c0a44a40ad400d800a001e19b86b70c52192448680f1015e071c23180c2800b18d405c8007001e063c078833705c2003405780e5062e243432480550c6a00e48a28005006e07f41fc8183012601642c581a510c20fd406b86230b3e1a440fd8235087246e410a860501aa03f441688e505f6009c0088ab313c629142c083011485009e52c8a5b04aa295a008c27b262a1e5440e86a514550016003800f121a01140088007001e063c19b82e1001a02bc324890d0c6a00e42c5876b0356119c8498027018a04cc17b8fe9000a3f7a013c007001a02bc0078337121a00442c58467031e06ac1ff82e1042a01e451280fc8023003c00386350a8600b2007c007001a243431a8003018e017c0c1804e801b1adc0398002800f18d4006868d0d6e1ad403686ab0006001c026830f0e9604d4000804b02ea058406481330bc90036008800305e2003406380550c6a00e400780150126009c36e86db000e201c00b8673005e00a43ef858b23ae00f41898235087220f406680b701cd00f618280650492028c3094027801a1bf2007c0110006031c007856f06560bc400680c2801f00440018635001e1d2c3e88011001e019c10e8215007224740638055007a01e4013403d830a3a1a008c055007a0042016c02d02a500f607b805700790196219904b0491015e02a88e9045d00f6046821500720b8403e87df00ca14940d48a2500ae07b41d8803c80cb06a459e8a25164e144c1d880579fbe1b1c7fc40519572014402b8d1e804701943748a91154e) (q (ReplayFast.packedGroup 1 0x1e0048003000a008435580af121a1d0c17881110fe614c2000c0090c06001401c82e10002001c58d874306821c440448787101221d459d40078dd2) (ReplayFast.packedGroup 0 0x121aac30180050002000c3a182f1000e23a4088809b0a61)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36362 : (runProg 6 (evenMask 217) (s36362,get4 s36362 0) p36362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h10 h20 h23 h64 h72 h76 h79 h84 h90 h94 h100 h112 h116 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36362 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7478,(R u1 Z5 1)⟩,⟨(R Z1044 u23 23),(R (R Z4847 u76 76) u100 100),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1914,Z5418,Z1914,Z1914⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6813,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,Z7637,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5040 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z5602,Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6941,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,(R Z4344 u112 112),Z7814,Z493⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5132 u20 20) u84 84) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2242,(R Z5733 u112 112),Z2242,Z2242⟩,⟨Z3352,(R Z7099 u10 10),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),Z4644,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z5256 u100 100),Z1724,Z1724⟩,⟨(R Z2427 u63 63),Z6478,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3563,Z7267,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3822,Z7523,(R u65 Z26 65)⟩,⟨Z1074,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1074,Z1074⟩,⟨Z1952,(R Z5457 u112 112),Z1952,Z1952⟩,⟨(R Z2767 u125 125),Z6844,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z290,(R (R Z4138 u20 20) u84 84),Z7677,Z290⟩,⟨Z1361,(R (R Z5069 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2136,Z5628,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z6988,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z552,(R Z4444 u112 112),Z552,Z552⟩,⟨(R (R Z1578 u23 23) u63 63),(R (R Z5153 u20 20) u84 84),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2258,Z5777,Z2258,Z2258⟩,⟨Z3390,(R Z7147 u10 10),Z3390,Z3390⟩⟩,⟨⟨Z783,Z4716,Z783,Z783⟩,⟨(R Z1761 u100 100),(R Z5285 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2509 57),(R Z6713 u10 10),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7322,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,Z7554,(R u65 Z63 65)⟩,⟨Z1121,(R (R Z4940 u90 90) u100 100),Z1121,Z1121⟩,⟨Z1976,Z5497,Z1976,Z1976⟩,⟨(R (R (R Z2849 u23 23) u56 56) u63 63),Z6871,(R (R (R Z2849 u23 23) u56 56) u63 63),(R (R (R Z2849 u23 23) u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4168 u20 20) u84 84),Z7720,(R u71 Z332 71)⟩,⟨Z1385,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1385,Z1385⟩,⟨Z2186,(R Z5657 u100 100),Z2186,Z2186⟩,⟨(R (R Z3095 u52 52) u58 58),Z7026,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z621,(R Z4492 u100 100),Z621,Z621⟩,⟨Z1614,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1614,Z1614⟩,⟨(R (R Z2318 u46 46) u61 61),Z5830,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3454,Z7185,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z5343 u90 90),Z1802,Z1802⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6750,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7401,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3992 u76 76),Z7598,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,Z4985,Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z5552 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6894 u10 10),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,Z7755,(R u65 Z421 65)⟩,⟨Z1406,(R (R Z5113 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2223,(R (R Z5687 u100 100) u112 112),Z2223,Z2223⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7058 u10 10),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z679,(R Z4564 u112 112),Z679,Z679⟩,⟨(R u1 Z1666 1),Z5225,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2347 u125 125),Z6078,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z7219,Z3517,Z3517⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4801 u76 76) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,(R Z5371 u90 90),Z1833,Z1833⟩,⟨(R u116 Z2643 116),Z6785,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3712,Z7447,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z7493,(R u1 Z12 1)⟩,⟨(R Z1049 u23 23),(R Z4863 u76 76),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1922,Z5434,Z1922,Z1922⟩,⟨Z2735,Z6823,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4088,Z7648,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1282 u90 90),Z5052,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2097 57),Z5609,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2955 121),Z6955,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z512,Z4380,Z7833,Z512⟩,⟨Z1487,(R (R Z5138 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2246,Z5745,Z2246,Z2246⟩,⟨Z3359,(R Z7114 u10 10),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4655 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z5262,Z1734,Z1734⟩,⟨(R u127 Z2444 127),Z6546,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3569,Z7278,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7527,(R u65 Z30 65)⟩,⟨Z1079,(R (R Z4911 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1959,(R Z5466 u112 112),Z1959,Z1959⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6856,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4148 u20 20) u84 84),Z7693,(R Z295 u72 72)⟩,⟨Z1369,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z1369,Z1369⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5634 u112 112),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6996,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z556,Z4451,Z556,Z556⟩,⟨(R u127 Z1583 127),(R (R Z5159 u20 20) u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2262,(R Z5789 u112 112),Z2262,Z2262⟩,⟨Z3427,(R Z7153 u10 10),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z4745 u76 76),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z6731 u10 10),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7347,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7568,(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z4946 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),Z5515,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6878,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4182 u20 20) u84 84),Z7735,(R u7 Z337 7)⟩,⟨Z1389,(R (R Z5094 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2194,(R Z5663 u100 100),Z2194,Z2194⟩,⟨(R Z3120 u128 128),(R Z7040 u10 10),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z632,Z4516,Z632,Z632⟩,⟨(R u64 Z1626 64),(R Z5195 u90 90),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2323,(R Z5841 u112 112),Z2323,Z2323⟩,⟨Z3470,Z7195,Z3470,Z3470⟩⟩,⟨⟨Z859,(R (R (R Z4764 u20 20) u76 76) u84 84),Z859,Z859⟩,⟨(R Z1814 u100 100),(R Z5347 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2590 116),Z6757,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3670,Z7405,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z159,(R Z4006 u76 76),Z7606,Z159⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R Z4995 u100 100) u112 112),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u71 Z2022 71),(R Z5588 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2914 120),(R Z6898 u10 10),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4286 u90 90) u112 112),Z7765,(R u65 Z428 65)⟩,⟨(R Z1420 u20 20),(R (R Z5118 u20 20) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2228,(R Z5693 u100 100),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7063 u10 10),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z687,Z4576,Z687,Z687⟩,⟨(R u65 Z1692 65),Z5238,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z6202,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z7232,Z3524,Z3524⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R Z4826 u76 76) u100 100),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1879,(R (R Z5383 u90 90) u112 112),Z1879,Z1879⟩,⟨(R u116 Z2647 116),Z6789,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3718,Z7452,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,Z7506,(R u1 Z17 1)⟩,⟨Z1054,(R Z4881 u76 76),Z1054,Z1054⟩,⟨Z1928,Z5438,Z1928,Z1928⟩,⟨(R (R Z2744 u54 54) u61 61),Z6832,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z263,Z4116,Z7661,Z263⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z5060 u20 20) u84 84),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5613,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6968,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z518,Z4400,Z518,Z518⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5142 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2250,Z5759,Z2250,Z2250⟩,⟨Z3376,(R Z7130 u10 10),Z3376,Z3376⟩⟩,⟨⟨Z758,(R Z4668 u112 112),Z758,Z758⟩,⟨Z1744,Z5269,Z1744,Z1744⟩,⟨(R u64 Z2462 64),Z6606,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3585,Z7283,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,Z7540,(R u65 Z34 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4915 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,Z5475,Z1966,Z1966⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6862,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4152 u20 20) u84 84),Z7706,(R u7 Z304 7)⟩,⟨Z1374,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1374,Z1374⟩,⟨Z2169,Z5641,Z2169,Z2169⟩,⟨(R u121 Z3048 121),Z7010,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z566,(R Z4472 u100 100),Z566,Z566⟩,⟨Z1590,(R (R (R Z5165 u20 20) u84 84) u112 112),Z1590,Z1590⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z5798 u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3439,(R Z7159 u10 10),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5321 u90 90),Z1773,Z1773⟩,⟨(R u121 Z2544 121),(R Z6738 u10 10),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z7370,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3942,Z7588,(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),Z4962,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R (R Z5525 u100 100) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2858 120),(R Z6886 u10 10),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4212,Z7743,(R u7 Z341 7)⟩,⟨Z1393,(R (R Z5098 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2210,(R Z5670 u100 100),Z2210,Z2210⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7045 u10 10),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z647 u79 79),Z4535,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1649,(R Z5204 u90 90),Z1649,Z1649⟩,⟨Z2332,Z5855,Z2332,Z2332⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4784 u76 76) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,(R (R Z5353 u90 90) u100 100),Z1819,Z1819⟩,⟨(R u116 Z2602 116),Z6761,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3679,Z7413,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4020 u76 76),Z7613,(R Z166 u20 20)⟩,⟨(R u120 Z1217 120),Z5012,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2032,(R Z5592 u100 100),Z2032,Z2032⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6911,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z473,Z4316,Z7778,Z473⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5122 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2234,(R Z5703 u100 100),Z2234,Z2234⟩,⟨Z3321,(R Z7074 u10 10),Z3321,Z3321⟩⟩,⟨⟨Z696,(R Z4594 u112 112),Z696,Z696⟩,⟨(R u65 Z1700 65),Z5242,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z6326,Z2401,Z2401⟩,⟨Z3531,Z7250,Z3531,Z3531⟩⟩,⟨⟨(R Z964 u84 84),(R Z4832 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R (R Z5397 u90 90) u112 112),Z1897,Z1897⟩,⟨Z2655,Z6799,Z2655,Z2655⟩,⟨Z3733,Z7464,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,Z7514,(R u65 Z21 65)⟩,⟨Z1067,(R Z4890 u76 76),Z1067,Z1067⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5444 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2758,Z6840,Z2758,Z2758⟩⟩,⟨⟨Z268,(R (R Z4130 u20 20) u84 84),Z7669,Z268⟩,⟨Z1347,(R (R Z5065 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u121 Z2125 121),Z5621,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6977,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4422 u100 100),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1554,(R (R Z5149 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2254,(R Z5769 u112 112),Z2254,Z2254⟩,⟨Z3384,(R Z7139 u10 10),Z3384,Z3384⟩⟩,⟨⟨Z774,Z4688,Z774,Z774⟩,⟨Z1757,Z5273,Z1757,Z1757⟩,⟨Z2472,Z6638,Z2472,Z2472⟩,⟨Z3595,Z7295,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,Z7547,(R u1 Z39 1)⟩,⟨Z1108,(R Z4930 u112 112),Z1108,Z1108⟩,⟨Z1972,(R Z5488 u112 112),Z1972,Z1972⟩,⟨(R u126 Z2816 126),Z6866,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4160 u20 20) u84 84),Z7713,(R u71 Z325 71)⟩,⟨Z1378,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1378,Z1378⟩,⟨Z2177,(R Z5653 u100 100),Z2177,Z2177⟩,⟨(R u121 Z3058 121),Z7018,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,(R Z4480 u100 100),Z609,Z609⟩,⟨(R Z1600 u79 79),(R (R Z5170 u20 20) u84 84),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z5817 u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3446,(R Z7167 u10 10),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5338 u90 90),Z1787,Z1787⟩,⟨(R u121 Z2551 121),(R Z6742 u10 10),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3653,Z7383,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7592,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z4970,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z5538,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,(R Z6890 u10 10),Z2864,Z2864⟩⟩,⟨⟨Z387,(R Z4228 u112 112),Z7749,Z387⟩,⟨Z1398,(R (R Z5106 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2217,(R Z5678 u100 100),Z2217,Z2217⟩,⟨(R u127 Z3257 127),(R Z7053 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z654,Z4554,Z654,Z654⟩,⟨(R Z1657 u128 128),(R Z5215 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2342 u125 125),Z6006,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3501,Z7208,Z3501,Z3501⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4792 u76 76) u90 90) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5357 u90 90) u100 100),Z1825,Z1825⟩,⟨(R Z2634 u52 52),Z6779,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,Z7429,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4036 u76 76),Z7620,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u57 Z1239 57),Z5031,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2054 u56 56),Z5598,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2945 57),Z6926,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4330,Z7798,(R (R Z489 u76 76) u90 90)⟩,⟨Z1447,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1447,Z1447⟩,⟨Z2238,Z5723,Z2238,Z2238⟩,⟨Z3326,(R Z7078 u10 10),Z3326,Z3326⟩⟩,⟨⟨(R Z703 u94 94),Z4628,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,(R Z5248 u100 100),Z1706,Z1706⟩,⟨Z2408,Z6386,Z2408,Z2408⟩,⟨Z3547,Z7254,Z3547,Z3547⟩⟩,⟨⟨Z969,(R (R Z4839 u76 76) u100 100),Z969,Z969⟩,⟨Z1903,(R Z5404 u90 90),Z1903,Z1903⟩,⟨Z2659,Z6808,Z2659,Z2659⟩,⟨Z3754,Z7470,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,Z7479,(R u1 Z6 1)⟩,⟨(R Z1046 u23 23),(R Z4857 u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1919,(R Z5424 u112 112),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6814,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4064,Z7638,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z5043,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z5604,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),Z6949,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z499,Z4350,Z7819,Z499⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5133 u20 20) u84 84) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2243,(R Z5734 u112 112),Z2243,Z2243⟩,⟨Z3353,(R Z7101 u10 10),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4650 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z5258,Z1726,Z1726⟩,⟨Z2438,Z6510,Z2438,Z2438⟩,⟨Z3564,Z7268,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,Z7524,(R u65 Z27 65)⟩,⟨Z1075,(R (R Z4906 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1954,Z5458,Z1954,Z1954⟩,⟨(R Z2769 u125 125),Z6847,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z292,(R (R Z4140 u20 20) u84 84),Z7689,Z292⟩,⟨Z1364,(R (R Z5071 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2138,Z5630,Z2138,Z2138⟩,⟨(R u57 Z3022 57),Z6993,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,Z4446,Z553,Z553⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R Z5155 u20 20) u84 84),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2259,Z5779,Z2259,Z2259⟩,⟨Z3422,(R Z7148 u10 10),Z3422,Z3422⟩⟩,⟨⟨Z784,(R (R (R Z4733 u20 20) u76 76) u84 84),Z784,Z784⟩,⟨(R Z1762 u100 100),Z5290,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2512 57),Z6716,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z7326,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,Z7556,(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R Z4942 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,Z5504,Z1977,Z1977⟩,⟨(R (R (R Z2850 u23 23) u56 56) u63 63),Z6873,(R (R (R Z2850 u23 23) u56 56) u63 63),(R (R (R Z2850 u23 23) u56 56) u63 63)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z4170 u20 20) u84 84),Z7722,(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1386,(R (R Z5091 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2187,(R Z5658 u100 100),Z2187,Z2187⟩,⟨(R u116 Z3105 116),Z7027,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z623,(R Z4495 u100 100),Z623,Z623⟩,⟨(R u64 Z1615 64),(R (R Z5181 u20 20) u84 84),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5833,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,Z7188,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R Z5344 u90 90),Z1805,Z1805⟩,⟨(R (R Z2585 u54 54) u58 58),Z6754,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,Z7402,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3996 u76 76),Z7599,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1203 u20 20) u23 23),Z4986,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u71 Z2018 71),(R Z5568 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2908 120),(R Z6895 u10 10),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4256 u90 90),Z7756,(R u65 Z422 65)⟩,⟨Z1407,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1407,Z1407⟩,⟨Z2224,(R (R Z5688 u100 100) u112 112),Z2224,Z2224⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7060 u10 10),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z682,Z4568,Z682,Z682⟩,⟨(R u1 Z1668 1),(R Z5235 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2380 126),(R Z6138 u10 10),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,Z7220,Z3519,Z3519⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4806 u76 76) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1836,(R Z5373 u90 90),Z1836,Z1836⟩,⟨(R u116 Z2644 116),Z6786,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3713,Z7448,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,Z7495,(R u1 Z13 1)⟩,⟨Z1050,(R Z4866 u76 76),Z1050,Z1050⟩,⟨Z1923,Z5435,Z1923,Z1923⟩,⟨(R (R Z2740 u54 54) u61 61),Z6825,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,Z7649,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2102 57),(R Z5610 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2956 121),Z6961,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,Z4384,Z514,Z514⟩,⟨Z1490,(R (R Z5139 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2247,Z5748,Z2247,Z2247⟩,⟨Z3372,(R Z7120 u10 10),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4658 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z5264,Z1735,Z1735⟩,⟨(R (R Z2449 u79 79) u112 112),Z6554,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3570,Z7279,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,Z7530,(R u65 Z31 65)⟩,⟨Z1082,(R (R Z4912 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1961,Z5469,Z1961,Z1961⟩,⟨(R u126 Z2803 126),Z6857,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4149 u20 20) u84 84),Z7694,(R Z296 u72 72)⟩,⟨Z1370,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1370,Z1370⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z5636 u112 112),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6997,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z563,Z4454,Z563,Z563⟩,⟨Z1584,(R (R Z5160 u20 20) u84 84),Z1584,Z1584⟩,⟨Z2264,Z5794,Z2264,Z2264⟩,⟨Z3428,(R Z7154 u10 10),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u112 112),(R Z4746 u76 76),(R (R (R Z808 u72 72) u79 79) u112 112),(R (R (R Z808 u72 72) u79 79) u112 112)⟩,⟨Z1767,Z5308,Z1767,Z1767⟩,⟨(R u121 Z2538 121),(R Z6732 u10 10),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3633,Z7356,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7572,(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R Z4950 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),Z5519,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2854 120),Z6880,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4184 u20 20) u84 84),Z7738,(R u7 Z338 7)⟩,⟨Z1390,(R (R (R Z5095 u20 20) u84 84) u112 112),Z1390,Z1390⟩,⟨Z2196,(R (R Z5665 u100 100) u112 112),Z2196,Z2196⟩,⟨(R u126 Z3204 126),(R Z7041 u10 10),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z635,Z4520,Z635,Z635⟩,⟨Z1637,(R Z5197 u90 90),Z1637,Z1637⟩,⟨Z2325,(R Z5843 u112 112),Z2325,Z2325⟩,⟨Z3471,Z7196,Z3471,Z3471⟩⟩,⟨⟨Z864,(R (R (R Z4766 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨(R Z1815 u100 100),(R Z5348 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2596,Z6758,Z2596,Z2596⟩,⟨Z3674,Z7406,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4010 u76 76),Z7607,(R Z162 u20 20)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R Z5000 u100 100),(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨(R u71 Z2023 71),(R Z5589 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6900 u10 10),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4288 u90 90) u112 112),Z7769,(R u65 Z430 65)⟩,⟨Z1427,(R (R Z5119 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2230,(R Z5694 u100 100),Z2230,Z2230⟩,⟨Z3317,(R Z7064 u10 10),Z3317,Z3317⟩⟩,⟨⟨Z689,Z4582,Z689,Z689⟩,⟨(R u65 Z1694 65),Z5239,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),Z6206,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3525,Z7242,Z3525,Z3525⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z4827 u76 76),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1893,(R Z5388 u90 90),Z1893,Z1893⟩,⟨(R u116 Z2649 116),Z6792,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3719,Z7455,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,Z7507,(R u1 Z18 1)⟩,⟨Z1058,(R (R Z4883 u76 76) u112 112),Z1058,Z1058⟩,⟨Z1931,Z5439,Z1931,Z1931⟩,⟨Z2748,Z6833,Z2748,Z2748⟩⟩,⟨⟨Z264,(R (R Z4124 u20 20) u84 84),Z7662,Z264⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z5061 u20 20) u84 84) u100 100),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6972,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,Z4403,Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5143 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2251,(R Z5761 u112 112),Z2251,Z2251⟩,⟨Z3378,(R Z7131 u10 10),Z3378,Z3378⟩⟩,⟨⟨Z770,Z4675,Z770,Z770⟩,⟨Z1746,(R Z5270 u112 112),Z1746,Z1746⟩,⟨Z2463,Z6610,Z2463,Z2463⟩,⟨Z3589,Z7287,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3841,Z7541,Z35⟩,⟨Z1103,(R (R Z4916 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1968,Z5479,Z1968,Z1968⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6863,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4154 u20 20) u84 84),Z7707,(R u7 Z306 7)⟩,⟨Z1375,(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),Z1375,Z1375⟩,⟨Z2171,Z5643,Z2171,Z2171⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7011,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z569 u10 10),(R Z4474 u100 100),(R Z569 u10 10),(R Z569 u10 10)⟩,⟨(R u127 Z1592 127),(R (R Z5166 u20 20) u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5800 u112 112),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3441,(R Z7160 u10 10),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1777,(R Z5325 u90 90),Z1777,Z1777⟩,⟨(R u121 Z2547 121),(R Z6739 u10 10),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z7371,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,(R Z3947 u112 112),Z7589,Z87⟩,⟨(R u71 Z1165 71),Z4964,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z5526 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6887 u10 10),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4220,Z7744,(R u7 Z342 7)⟩,⟨Z1394,(R (R Z5100 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2212,(R (R Z5673 u100 100) u112 112),Z2212,Z2212⟩,⟨(R u127 Z3254 127),(R Z7046 u10 10),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z649 u79 79),Z4536,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5206 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2334,Z5858,Z2334,Z2334⟩,⟨Z3491,Z7202,Z3491,Z3491⟩⟩,⟨⟨Z889,(R (R Z4786 u76 76) u90 90),Z889,Z889⟩,⟨Z1820,(R (R Z5354 u90 90) u100 100),Z1820,Z1820⟩,⟨Z2611,Z6763,Z2611,Z2611⟩,⟨Z3689,Z7415,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4022 u76 76) u112 112),Z7614,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u120 Z1223 120),Z5013,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2041,(R Z5593 u100 100),Z2041,Z2041⟩,⟨(R (R u120 Z2928 120) u128 128),Z6913,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z484,Z4318,Z7782,Z484⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5123 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2235,(R Z5710 u112 112),Z2235,Z2235⟩,⟨Z3322,(R Z7075 u10 10),Z3322,Z3322⟩⟩,⟨⟨(R Z699 u94 94),(R Z4596 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),Z5243,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2402,Z6362,Z2402,Z2402⟩,⟨Z3534,Z7251,Z3534,Z3534⟩⟩,⟨⟨(R Z966 u84 84),(R Z4834 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R (R Z5398 u90 90) u112 112),Z1899,Z1899⟩,⟨Z2656,Z6800,Z2656,Z2656⟩,⟨Z3737,Z7467,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,Z7516,(R u65 Z22 65)⟩,⟨Z1070,(R Z4892 u76 76),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5447 u100 100) u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2761,Z6841,Z2761,Z2761⟩⟩,⟨⟨Z269,(R (R Z4132 u20 20) u84 84),Z7673,Z269⟩,⟨Z1349,(R (R (R Z5066 u20 20) u84 84) u112 112),Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z5623,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6978,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4430,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1565,(R (R (R Z5150 u20 20) u84 84) u112 112),Z1565,Z1565⟩,⟨Z2255,(R Z5770 u112 112),Z2255,Z2255⟩,⟨Z3385,(R Z7141 u10 10),Z3385,Z3385⟩⟩,⟨⟨Z777,Z4695,Z777,Z777⟩,⟨Z1758,Z5275,Z1758,Z1758⟩,⟨(R u64 Z2474 64),Z6654,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3606,Z7297,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,Z7548,(R u1 Z41 1)⟩,⟨Z1114,Z4933,Z1114,Z1114⟩,⟨Z1973,(R Z5489 u112 112),Z1973,Z1973⟩,⟨(R u126 Z2818 126),Z6868,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4162 u20 20) u84 84) u112 112),Z7714,(R u71 Z326 71)⟩,⟨Z1379,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1379,Z1379⟩,⟨Z2180,(R Z5654 u100 100),Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z7022,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z611,(R Z4484 u100 100),Z611,Z611⟩,⟨Z1606,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1606,Z1606⟩,⟨Z2295,(R Z5819 u112 112),Z2295,Z2295⟩,⟨Z3447,Z7173,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R (R Z5340 u90 90) u100 100),Z1788,Z1788⟩,⟨Z2556,(R Z6743 u10 10),Z2556,Z2556⟩,⟨Z3656,Z7384,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7593,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z4973,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z5540,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2865 127),(R Z6891 u10 10),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4232,Z7750,(R u1 Z398 1)⟩,⟨Z1400,(R (R (R Z5108 u20 20) u84 84) u112 112),Z1400,Z1400⟩,⟨Z2219,(R (R Z5680 u100 100) u112 112),Z2219,Z2219⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7054 u10 10),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4556,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5216,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2344 u125 125),Z6014,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3503,Z7209,Z3503,Z3503⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4793 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,(R (R Z5361 u90 90) u100 100),Z1827,Z1827⟩,⟨(R Z2637 u52 52),Z6780,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3707,Z7438,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z194,(R Z4042 u76 76),Z7622,Z194⟩,⟨(R u57 Z1242 57),Z5032,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u56 56),Z5599,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),Z6932,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4332,Z7799,(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R (R (R Z5129 u20 20) u84 84) u100 100),Z1461,Z1461⟩,⟨Z2239,(R Z5725 u112 112),Z2239,Z2239⟩,⟨Z3339,(R Z7089 u10 10),Z3339,Z3339⟩⟩,⟨⟨(R Z704 u94 94),Z4631,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,(R Z5249 u100 100),Z1712,Z1712⟩,⟨Z2412,Z6410,Z2412,Z2412⟩,⟨Z3548,Z7259,Z3548,Z3548⟩⟩,⟨⟨Z1023,(R (R Z4840 u76 76) u100 100),Z1023,Z1023⟩,⟨Z1905,(R Z5406 u90 90),Z1905,Z1905⟩,⟨Z2665,Z6810,Z2665,Z2665⟩,⟨Z3756,Z7474,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,Z7483,(R u1 Z7 1)⟩,⟨(R Z1047 u23 23),(R Z4859 u76 76),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1920,Z5432,Z1920,Z1920⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6821,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4070,Z7639,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),Z5045,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5606,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),Z6951,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z500,Z4356,Z7823,Z500⟩,⟨Z1484,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1484,Z1484⟩,⟨Z2244,(R Z5736 u112 112),Z2244,Z2244⟩,⟨Z3355,(R Z7110 u10 10),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4652 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1728,Z5259,Z1728,Z1728⟩,⟨(R u127 Z2439 127),Z6538,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3566,Z7273,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,Z7525,(R u65 Z28 65)⟩,⟨Z1076,(R (R Z4908 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1955,Z5462,Z1955,Z1955⟩,⟨(R Z2770 u125 125),Z6850,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z293,(R (R (R Z4142 u20 20) u84 84) u100 100),Z7690,Z293⟩,⟨Z1365,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1365,Z1365⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5632 u112 112),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z6994,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z554,Z4448,Z554,Z554⟩,⟨Z1580,(R (R Z5157 u20 20) u84 84),Z1580,Z1580⟩,⟨Z2260,Z5781,Z2260,Z2260⟩,⟨Z3424,(R Z7151 u10 10),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z4734 u76 76),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1763,(R Z5294 u112 112),Z1763,Z1763⟩,⟨(R u57 Z2515 57),Z6721,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,Z7329,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7557,(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),(R Z4943 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5509 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2851 u23 23) u63 63),Z6874,(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4172 u20 20) u84 84),Z7723,(R u7 Z335 7)⟩,⟨Z1387,(R (R Z5092 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2188,(R Z5659 u100 100),Z2188,Z2188⟩,⟨(R u116 Z3106 116),(R Z7037 u10 10),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z625,(R Z4500 u100 100),Z625,Z625⟩,⟨(R u64 Z1616 64),(R (R Z5185 u20 20) u84 84),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5838 u112 112),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,Z7190,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R (R Z5345 u90 90) u112 112),Z1808,Z1808⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6755,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3666,Z7403,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4002 u76 76) u100 100),Z7602,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),Z4987,(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R u71 Z2019 71),Z5573,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6896 u10 10),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4262 u90 90),Z7759,(R u65 Z424 65)⟩,⟨Z1410,(R (R Z5116 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2225,(R (R Z5689 u100 100) u112 112),Z2225,Z2225⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7061 u10 10),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z683,Z4571,Z683,Z683⟩,⟨(R u1 Z1672 1),Z5236,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),(R Z6146 u10 10),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,Z7221,Z3521,Z3521⟩⟩,⟨⟨Z932,(R Z4811 u76 76),Z932,Z932⟩,⟨(R Z1839 u52 52),(R (R Z5375 u90 90) u112 112),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2645 116),Z6787,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3715,Z7449,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,Z7502,(R u1 Z14 1)⟩,⟨Z1051,(R (R Z4869 u76 76) u112 112),Z1051,Z1051⟩,⟨Z1924,(R Z5436 u112 112),Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),Z6829,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4096 u112 112),Z7654,Z247⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R Z5058 u20 20) u84 84),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z5611,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z6963,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,Z4392,Z515,Z515⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5140 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2248,(R Z5754 u112 112),Z2248,Z2248⟩,⟨Z3373,(R Z7122 u10 10),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4660 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1738,Z5266,Z1738,Z1738⟩,⟨Z2459,Z6578,Z2459,Z2459⟩,⟨Z3572,Z7280,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7533,(R u65 Z32 65)⟩,⟨Z1088,(R (R Z4913 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1963,Z5471,Z1963,Z1963⟩,⟨(R u126 Z2806 126),Z6858,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4150 u20 20) u84 84),Z7699,(R Z297 u72 72)⟩,⟨Z1372,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1372,Z1372⟩,⟨Z2164,Z5638,Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z6998,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z564,Z4462,Z564,Z564⟩,⟨(R u127 Z1586 127),(R (R Z5161 u20 20) u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2271,(R Z5796 u112 112),Z2271,Z2271⟩,⟨Z3430,(R Z7157 u10 10),Z3430,Z3430⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R Z4749 u76 76),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z1770,(R Z5314 u90 90),Z1770,Z1770⟩,⟨(R u121 Z2541 121),(R Z6733 u10 10),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7359,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3903 u20 20) u84 84),Z7578,(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),Z4953,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R Z5521 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2855 120),(R Z6884 u10 10),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4196,Z7741,(R u7 Z339 7)⟩,⟨Z1391,(R (R Z5096 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2198,(R Z5666 u100 100),Z2198,Z2198⟩,⟨(R u126 Z3205 126),(R Z7043 u10 10),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z644,(R Z4528 u112 112),Z644,Z644⟩,⟨Z1638,(R (R Z5201 u90 90) u112 112),Z1638,Z1638⟩,⟨Z2326,(R Z5845 u112 112),Z2326,Z2326⟩,⟨Z3472,Z7197,Z3472,Z3472⟩⟩,⟨⟨Z882,(R Z4771 u76 76),Z882,Z882⟩,⟨(R Z1816 u100 100),(R Z5350 u90 90),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2598 116),Z6759,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3675,Z7407,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z163,(R Z4014 u76 76),Z7608,Z163⟩,⟨Z1210,Z5008,Z1210,Z1210⟩,⟨Z2030,(R Z5590 u100 100),Z2030,Z2030⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6902,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4306 u90 90),Z7770,(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5120 u20 20) u84 84) u112 112),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2232,(R Z5696 u100 100),Z2232,Z2232⟩,⟨Z3318,(R Z7070 u10 10),Z3318,Z3318⟩⟩,⟨⟨Z691,Z4584,Z691,Z691⟩,⟨(R u65 Z1695 65),(R Z5240 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),Z6210,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,Z7244,Z3527,Z3527⟩⟩,⟨⟨(R Z943 u23 23),(R Z4830 u76 76),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1894,(R (R Z5390 u90 90) u112 112),Z1894,Z1894⟩,⟨Z2651,Z6796,Z2651,Z2651⟩,⟨Z3724,Z7461,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,Z7508,(R u65 Z19 65)⟩,⟨Z1060,(R (R Z4884 u76 76) u112 112),Z1060,Z1060⟩,⟨Z1937,Z5441,Z1937,Z1937⟩,⟨Z2755,Z6834,Z2755,Z2755⟩⟩,⟨⟨Z266,(R (R (R Z4126 u20 20) u84 84) u90 90),Z7663,Z266⟩,⟨Z1341,(R (R Z5063 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 Z2121 121),(R Z5618 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6974,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z535,Z4408,Z535,Z535⟩,⟨(R Z1499 u125 125),(R (R Z5146 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2252,Z5766,Z2252,Z2252⟩,⟨Z3380,(R Z7132 u10 10),Z3380,Z3380⟩⟩,⟨⟨Z771,Z4676,Z771,Z771⟩,⟨Z1755,Z5271,Z1755,Z1755⟩,⟨(R u64 Z2464 64),Z6614,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3593,Z7293,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7542,(R u1 Z36 1)⟩,⟨Z1105,(R (R Z4919 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1969,(R Z5481 u112 112),Z1969,Z1969⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6864,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4156 u20 20) u84 84),Z7708,(R u7 Z315 7)⟩,⟨Z1376,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1376,Z1376⟩,⟨Z2173,Z5645,Z2173,Z2173⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7012,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z599,(R Z4476 u100 100),Z599,Z599⟩,⟨(R u127 Z1594 127),(R (R Z5167 u20 20) u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5805,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3443,(R Z7162 u10 10),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R Z5327 u90 90),Z1779,Z1779⟩,⟨(R u121 Z2548 121),(R Z6740 u10 10),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z7372,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3955,Z7590,Z88⟩,⟨(R u71 Z1167 71),(R Z4967 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z5527 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6888 u10 10),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4224,Z7747,(R u7 Z343 7)⟩,⟨Z1395,(R (R Z5102 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2214,(R Z5674 u100 100),Z2214,Z2214⟩,⟨(R u127 Z3255 127),(R Z7047 u10 10),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z651 u79 79),Z4546,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5209,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2336,Z5974,Z2336,Z2336⟩,⟨Z3498,Z7203,Z3498,Z3498⟩⟩,⟨⟨Z897,(R (R (R Z4787 u76 76) u90 90) u100 100),Z897,Z897⟩,⟨Z1822,(R (R Z5355 u90 90) u100 100),Z1822,Z1822⟩,⟨Z2613,Z6764,Z2613,Z2613⟩,⟨Z3690,Z7417,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4024 u76 76) u112 112),Z7618,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5021,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2052,(R Z5594 u100 100),Z2052,Z2052⟩,⟨(R u57 Z2940 57),Z6914,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4322 u100 100),Z7783,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5125 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2236,Z5715,Z2236,Z2236⟩,⟨Z3324,(R Z7076 u10 10),Z3324,Z3324⟩⟩,⟨⟨(R Z701 u94 94),(R Z4622 u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),Z5245,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2403,Z6370,Z2403,Z2403⟩,⟨Z3545,Z7252,Z3545,Z3545⟩⟩,⟨⟨(R Z967 u84 84),(R Z4836 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,(R (R Z5399 u90 90) u112 112),Z1900,Z1900⟩,⟨Z2657,Z6801,Z2657,Z2657⟩,⟨Z3738,Z7468,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,Z7517,(R u65 Z23 65)⟩,⟨Z1072,(R Z4899 u76 76),Z1072,Z1072⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5448 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2764,Z6842,Z2764,Z2764⟩⟩,⟨⟨Z270,(R (R Z4134 u20 20) u84 84),Z7674,Z270⟩,⟨Z1355,(R (R Z5067 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u121 Z2128 121),(R Z5625 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6982,Z3018,Z3018⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4434,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1574 u23 23),(R (R Z5151 u20 20) u84 84),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2256,(R Z5772 u112 112),Z2256,Z2256⟩,⟨Z3386,(R Z7145 u10 10),Z3386,Z3386⟩⟩,⟨⟨Z779,Z4703,Z779,Z779⟩,⟨(R Z1759 u100 100),(R Z5278 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2476 u46 46),Z6662,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3608,Z7301,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z7552,(R u1 Z42 1)⟩,⟨Z1115,Z4935,Z1115,Z1115⟩,⟨Z1974,(R Z5490 u112 112),Z1974,Z1974⟩,⟨Z2825,Z6869,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4164 u20 20) u84 84) u112 112),Z7718,(R u71 Z328 71)⟩,⟨Z1381,(R (R Z5088 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2183,(R Z5655 u100 100),Z2183,Z2183⟩,⟨(R u121 Z3060 121),Z7023,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z615,(R (R Z4486 u100 100) u112 112),Z615,Z615⟩,⟨Z1611,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1611,Z1611⟩,⟨Z2310,(R Z5821 u112 112),Z2310,Z2310⟩,⟨Z3449,Z7178,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5341 u90 90),Z1790,Z1790⟩,⟨Z2560,(R Z6744 u10 10),Z2560,Z2560⟩,⟨Z3658,Z7385,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3984 u76 76),Z7594,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),(R Z4979 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z5542,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2866 127),(R Z6892 u10 10),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4236,Z7753,(R u65 Z415 65)⟩,⟨Z1401,(R (R Z5110 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2220,(R Z5681 u100 100),Z2220,Z2220⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7055 u10 10),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4560,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,Z5220,Z1659,Z1659⟩,⟨(R Z2345 u125 125),(R Z6030 u10 10),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3505,Z7211,Z3505,Z3505⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4797 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,(R (R Z5366 u90 90) u112 112),Z1829,Z1829⟩,⟨(R u116 Z2640 116),Z6783,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3708,Z7445,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4050 u20 20) u84 84),Z7633,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5036 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2059 120),Z5600,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2947 57),Z6936,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4340,Z7802,(R Z491 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5130 u20 20) u84 84) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2240,Z5730,Z2240,Z2240⟩,⟨Z3341,(R Z7091 u10 10),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),Z4636,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R (R Z5251 u100 100) u112 112),Z1720,Z1720⟩,⟨(R Z2425 u63 63),Z6426,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3550,Z7262,Z3550,Z3550⟩⟩,⟨⟨Z1028,(R (R (R Z4842 u76 76) u100 100) u112 112),Z1028,Z1028⟩,⟨Z1908,(R Z5408 u90 90),Z1908,Z1908⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6811,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3757,Z7475,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3778,Z7491,(R u1 Z11 1)⟩,⟨Z1048,(R (R Z4861 u76 76) u112 112),Z1048,Z1048⟩,⟨Z1921,Z5433,Z1921,Z1921⟩,⟨Z2719,Z6822,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4084,Z7646,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),Z5047,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5608,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2953 121),Z6953,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z503,Z4362,Z7829,Z503⟩,⟨Z1485,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1485,Z1485⟩,⟨Z2245,Z5741,Z2245,Z2245⟩,⟨Z3357,(R Z7112 u10 10),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4654 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5261 u112 112),Z1729,Z1729⟩,⟨(R u127 Z2441 127),Z6542,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3568,Z7274,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,Z7526,(R u65 Z29 65)⟩,⟨Z1077,(R (R (R Z4909 u20 20) u84 84) u100 100),Z1077,Z1077⟩,⟨Z1957,Z5464,Z1957,Z1957⟩,⟨(R Z2771 u125 125),Z6852,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7691,(R Z294 u72 72)⟩,⟨Z1368,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1368,Z1368⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z5633 u112 112),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6995,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,Z4450,Z555,Z555⟩,⟨Z1581,(R (R (R Z5158 u20 20) u84 84) u112 112),Z1581,Z1581⟩,⟨Z2261,Z5784,Z2261,Z2261⟩,⟨Z3425,(R Z7152 u10 10),Z3425,Z3425⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R Z4739 u76 76) u100 100),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨(R Z1764 u100 100),(R Z5296 u112 112),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2518 57),Z6725,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z7337,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7563,(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R (R Z4945 u90 90) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),Z5512,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2852 120),Z6875,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4176 u20 20) u84 84),Z7734,(R u7 Z336 7)⟩,⟨Z1388,(R (R Z5093 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2189,(R Z5661 u100 100),Z2189,Z2189⟩,⟨(R u116 Z3117 116),(R Z7038 u10 10),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z631,(R Z4508 u100 100),Z631,Z631⟩,⟨Z1623,(R (R Z5188 u20 20) u84 84),Z1623,Z1623⟩,⟨Z2322,(R Z5839 u112 112),Z2322,Z2322⟩,⟨Z3469,Z7192,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u100 100),(R Z5346 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2589 116),Z6756,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3668,Z7404,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4004 u76 76) u100 100),Z7605,Z141⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),Z4989,(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨(R u71 Z2021 71),(R Z5587 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6897 u10 10),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4280 u90 90),Z7763,(R u65 Z427 65)⟩,⟨Z1413,(R (R Z5117 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2226,(R (R Z5691 u100 100) u112 112),Z2226,Z2226⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7062 u10 10),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z685,Z4572,Z685,Z685⟩,⟨(R u65 Z1689 65),Z5237,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2384 126),(R Z6154 u10 10),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,Z7223,Z3522,Z3522⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z4822 u76 76),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1871,(R Z5380 u90 90),Z1871,Z1871⟩,⟨(R u116 Z2646 116),Z6788,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3716,Z7450,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,Z7504,(R u1 Z15 1)⟩,⟨Z1053,(R Z4874 u76 76),Z1053,Z1053⟩,⟨Z1925,Z5437,Z1925,Z1925⟩,⟨(R (R Z2743 u54 54) u61 61),Z6831,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z261,Z4103,Z7660,Z261⟩,⟨(R (R Z1312 u10 10) u58 58),(R (R Z5059 u20 20) u84 84),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨(R u121 Z2115 121),Z5612,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6965,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z517,(R Z4396 u112 112),Z517,Z517⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5141 u20 20) u84 84) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2249,Z5755,Z2249,Z2249⟩,⟨Z3375,(R Z7124 u10 10),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4666 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5268,Z1743,Z1743⟩,⟨Z2461,Z6602,Z2461,Z2461⟩,⟨Z3579,Z7282,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7539,(R u65 Z33 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4914 u20 20) u84 84) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1965,(R Z5474 u112 112),Z1965,Z1965⟩,⟨(R u126 Z2807 126),Z6859,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z298,(R (R Z4151 u20 20) u84 84),Z7705,Z298⟩,⟨Z1373,(R (R (R Z5079 u20 20) u84 84) u90 90),Z1373,Z1373⟩,⟨Z2166,Z5639,Z2166,Z2166⟩,⟨(R u121 Z3047 121),Z7003,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z565,Z4464,Z565,Z565⟩,⟨(R u127 Z1588 127),(R (R Z5163 u20 20) u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z5797 u112 112),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3433,(R Z7158 u10 10),Z3433,Z3433⟩⟩,⟨⟨Z811,(R (R (R Z4751 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨Z1771,(R (R Z5320 u90 90) u112 112),Z1771,Z1771⟩,⟨(R u121 Z2542 121),(R Z6735 u10 10),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7364,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,Z7582,(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R Z4954 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R Z5524 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6885 u10 10),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4200,Z7742,(R u7 Z340 7)⟩,⟨Z1392,(R (R Z5097 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2207,(R Z5668 u100 100),Z2207,Z2207⟩,⟨(R u126 Z3207 126),(R Z7044 u10 10),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z646 u79 79),Z4532,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1640,(R Z5202 u90 90),Z1640,Z1640⟩,⟨Z2330,(R Z5848 u112 112),Z2330,Z2330⟩,⟨Z3473,Z7198,Z3473,Z3473⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4777 u76 76) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1817,(R (R Z5352 u90 90) u100 100),Z1817,Z1817⟩,⟨(R u116 Z2599 116),Z6760,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3677,Z7410,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4016 u76 76),Z7612,(R Z164 u20 20)⟩,⟨(R u120 Z1212 120),Z5010,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2031,(R (R Z5591 u100 100) u112 112),Z2031,Z2031⟩,⟨(R u120 Z2920 120),Z6909,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z436,(R Z4308 u90 90),Z7776,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5121 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2233,(R Z5700 u100 100),Z2233,Z2233⟩,⟨Z3319,(R Z7072 u10 10),Z3319,Z3319⟩⟩,⟨⟨Z693,Z4592,Z693,Z693⟩,⟨(R u65 Z1698 65),Z5241,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2396 u112 112),Z6270,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3530,Z7249,Z3530,Z3530⟩⟩,⟨⟨Z956,(R (R Z4831 u76 76) u112 112),Z956,Z956⟩,⟨Z1895,(R Z5395 u90 90),Z1895,Z1895⟩,⟨Z2652,Z6798,Z2652,Z2652⟩,⟨Z3729,Z7463,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,Z7512,(R u65 Z20 65)⟩,⟨Z1064,(R (R Z4887 u76 76) u112 112),Z1064,Z1064⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5443 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2757,Z6835,Z2757,Z2757⟩⟩,⟨⟨Z267,(R (R (R Z4128 u20 20) u84 84) u90 90),Z7667,Z267⟩,⟨Z1346,(R (R Z5064 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u121 Z2123 121),Z5619,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4416,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1553,(R (R Z5148 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2253,(R Z5768 u112 112),Z2253,Z2253⟩,⟨Z3382,(R Z7133 u10 10),Z3382,Z3382⟩⟩,⟨⟨Z773,Z4686,Z773,Z773⟩,⟨Z1756,Z5272,Z1756,Z1756⟩,⟨(R u64 Z2471 64),Z6634,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3594,Z7294,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z7546,(R u1 Z38 1)⟩,⟨Z1106,Z4924,Z1106,Z1106⟩,⟨Z1971,Z5486,Z1971,Z1971⟩,⟨(R u126 Z2815 126),Z6865,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4158 u20 20) u84 84),Z7712,(R (R u7 Z317 7) u23 23)⟩,⟨Z1377,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1377,Z1377⟩,⟨Z2175,Z5648,Z2175,Z2175⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7016,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z605,(R Z4478 u100 100),Z605,Z605⟩,⟨(R u127 Z1597 127),(R (R Z5168 u20 20) u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z5812,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3445,(R Z7163 u10 10),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R (R Z5333 u90 90) u112 112),Z1782,Z1782⟩,⟨(R u121 Z2550 121),(R Z6741 u10 10),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7377,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3976 u76 76),Z7591,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z4969,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z5530 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2862 127),(R Z6889 u10 10),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4226 u112 112),Z7748,(R u7 Z344 7)⟩,⟨Z1397,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1397,Z1397⟩,⟨Z2216,(R Z5676 u100 100),Z2216,Z2216⟩,⟨(R u127 Z3256 127),(R Z7049 u10 10),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨(R (R Z1656 u94 94) u128 128),Z5213,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2339,Z5990,Z2339,Z2339⟩,⟨Z3500,Z7207,Z3500,Z3500⟩⟩,⟨⟨Z909,(R (R Z4789 u76 76) u90 90),Z909,Z909⟩,⟨Z1823,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1823,Z1823⟩,⟨Z2632,Z6773,Z2632,Z2632⟩,⟨Z3691,Z7428,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4030 u76 76),Z7619,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨(R Z2053 u56 56),(R Z5596 u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2941 57),Z6920,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4328,Z7784,(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5127 u20 20) u84 84) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2237,(R Z5718 u112 112),Z2237,Z2237⟩,⟨Z3325,(R Z7077 u10 10),Z3325,Z3325⟩⟩,⟨⟨(R Z702 u94 94),(R Z4624 u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5247 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2406,Z6382,Z2406,Z2406⟩,⟨Z3546,Z7253,Z3546,Z3546⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4838 u76 76) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,(R (R Z5401 u90 90) u112 112),Z1902,Z1902⟩,⟨Z2658,Z6802,Z2658,Z2658⟩,⟨Z3739,Z7469,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,Z7518,(R u65 Z25 65)⟩,⟨Z1073,(R (R Z4904 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1951,(R Z5452 u100 100),Z1951,Z1951⟩,⟨(R Z2766 u125 125),Z6843,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z271,(R (R Z4136 u20 20) u84 84),Z7675,Z271⟩,⟨Z1358,(R (R Z5068 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2131,Z5626,Z2131,Z2131⟩,⟨(R u57 Z3020 57),Z6986,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,Z4440,Z551,Z551⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5152 u20 20) u84 84),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2257,Z5775,Z2257,Z2257⟩,⟨Z3388,(R Z7146 u10 10),Z3388,Z3388⟩⟩,⟨⟨Z780,Z4714,Z780,Z780⟩,⟨(R Z1760 u100 100),Z5283,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2507,Z6674,Z2507,Z2507⟩,⟨Z3609,Z7314,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,Z7553,(R u65 Z62 65)⟩,⟨Z1118,(R Z4939 u90 90),Z1118,Z1118⟩,⟨Z1975,(R Z5492 u112 112),Z1975,Z1975⟩,⟨(R (R Z2848 u23 23) u56 56),Z6870,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4166 u20 20) u84 84),Z7719,(R u71 Z329 71)⟩,⟨Z1384,(R (R Z5089 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2185,(R (R Z5656 u100 100) u112 112),Z2185,Z2185⟩,⟨Z3071,Z7024,Z3071,Z3071⟩⟩,⟨⟨Z620,(R (R Z4488 u100 100) u112 112),Z620,Z620⟩,⟨Z1612,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1612,Z1612⟩,⟨(R (R Z2316 u46 46) u61 61),Z5826,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,Z7182,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5342 u90 90),Z1791,Z1791⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6748,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7387,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3988 u76 76) u90 90),Z7596,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z4980,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),(R Z5544 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2869 127),(R Z6893 u10 10),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4240,Z7754,(R u65 Z418 65)⟩,⟨Z1404,(R (R Z5111 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2222,(R Z5685 u100 100),Z2222,Z2222⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7056 u10 10),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4562 u112 112),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5222,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2346 u125 125),Z6046,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3506,Z7217,Z3506,Z3506⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4800 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5369 u90 90),Z1831,Z1831⟩,⟨(R u116 Z2642 116),Z6784,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3710,Z7446,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4052 u20 20) u84 84),Z7635,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5037 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),(R Z5601 u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6940,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4342 u112 112),Z7808,(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2241,(R Z5732 u112 112),Z2241,Z2241⟩,⟨Z3351,(R Z7097 u10 10),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),Z4642,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z5254 u100 100),Z1723,Z1723⟩,⟨(R Z2426 u63 63),Z6470,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3551,Z7265,Z3551,Z3551⟩⟩,⟨⟨Z1032,(R (R Z4843 u76 76) u100 100),Z1032,Z1032⟩,⟨Z1911,(R Z5413 u90 90),Z1911,Z1911⟩,⟨(R u116 Z2694 116),Z6812,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3760,Z7476,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36362 ok36362)
