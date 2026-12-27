import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s31294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154362793995) (lf 57349) (lf 57349)) (node (lf 3422871587) (lf 1008926173768187994) (lf 3422871587) (lf 3422871587)) (node (lf 5436465223) (lf 136347495727176) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 7231889363602151653384) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1138699) (lf 100064618414134) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 123152013983784) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 65427317907479) (lf 9371981937213971415130) (lf 65427317907479) (lf 65427317907479)) (node (lf 25233924214) (lf 7305604288900155785236) (lf 25233924214) (lf 25233924214))) (node (node (lf 1543675923) (lf 1144030862041055243) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1080983768879988826) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 1103472078725873686) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 882790194729222170) (lf 3195163) (lf 3195163))) (node (node (lf 10671595675) (lf 126454307012648) (lf 10671595675) (lf 10671595675)) (node (lf 14161633475) (lf 116561118134344) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 134706147819630) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391835) (lf 909818389563260966) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597573) (lf 123155772399712) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 1080990364876013670) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750412361) (lf 8634058127770183745620) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317723467824) (lf 7231979435594699227144) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 11611021453) (lf 117660630179926) (lf 11611021453) (lf 11611021453)) (node (lf 11745452199) (lf 954863188104085558) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571270) (lf 1144040757645852772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884026638398) (lf 7305703368091958116372) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5704425477) (lf 119856096378970) (lf 5704425477) (lf 5704425477)) (node (lf 12013887643) (lf 1144040760733057126) (lf 12013887643) (lf 12013887643)) (node (lf 122610245099679) (lf 1103492969715548186) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244331) (lf 101165807829024) (lf 3244331) (lf 3244331))) (node (node (lf 990878240020267148) (lf 105565331357750) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56629748359235) (lf 981902379396579414) (lf 56629748359235) (lf 56629748359235)) (node (lf 1966310) (lf 134705073340496) (lf 1966310) (lf 1966310)) (node (lf 3506533) (lf 891809488611885104) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630585349) (lf 119855827861544) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 128654404042792) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107586579) (lf 9371999948313946046548) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 999873890375827464) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 116557292929096) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 126456723505254) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867454570708) (lf 1103492968507588616) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326211) (lf 118757188567060) (lf 3326211) (lf 3326211))) (node (node (lf 10671546515) (lf 1144037459715145824) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117047) (lf 1008906378532159542) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025212121) (lf 1103489671851704356) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 972874287541518372) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 123158188490848) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 128655746220132) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690218) (lf 7305577260705321746440) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3408241) (lf 111063023091786) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221798021) (lf 117659288035414) (lf 13221798021) (lf 13221798021)) (node (lf 11745452195) (lf 136347495497768) (lf 11745452195) (lf 11745452195)) (node (lf 119311307530437) (lf 1144031961552814166) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 747674509326467084) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 963886877550231636) (lf 3288473613) (lf 3288473613)) (node (lf 417829) (lf 1053958872580833364) (lf 417829) (lf 417829)) (node (lf 999920078253801626) (lf 134704671064076) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 101165136740374) (lf 3293453) (lf 3293453))) (node (node (lf 12416360585) (lf 1117021359509012586) (lf 12416360585) (lf 12416360585)) (node (lf 106115624272048) (lf 9150566945342316298294) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 134702523826218) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 828759099599880230) (lf 3342667) (lf 3342667))) (node (node (lf 15100813471) (lf 963886878959517780) (lf 15100813471) (lf 15100813471)) (node (lf 8634058124478159274122) (lf 1008923970718318664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 6125039683181291503624) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506553) (lf 118760409792580) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548869) (lf 10470088744) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 1080983767806247002) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 1144040757645852744) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452495) (lf 7231916385199915925512) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 614411) (lf 1008906381149601846) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 126450683117608) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419007622332438) (lf 9150666044325327929434) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130745) (lf 972865490374623252) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812127763) (lf 117656804687958) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1035951071141085280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 1103486372377247766) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 828752502127362080) (lf 3211553) (lf 3211553))) (node (node (lf 14698143899) (lf 12886311068) (lf 14698143899) (lf 14698143899)) (node (lf 46734143692867) (lf 12885721160) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007335) (lf 1103512763341062206) (lf 15504007335) (lf 15504007335)) (node (lf 3162463) (lf 101166478917674) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597575) (lf 126454307012619) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 1144042958682570858) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396716465226540187664) (lf 1008922871475208276) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507124990128) (lf 882780299124572168) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11611119757) (lf 123158188318816) (lf 11611119757) (lf 11611119757)) (node (lf 16040452263) (lf 100067101671478) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061472918) (lf 1103463281693196296) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204243271902) (lf 891813891221798932) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 117108525670547) (lf 1117012562409111563) (lf 117108525670547) (lf 117108525670547)) (node (lf 11946770586) (lf 1117024660526923888) (lf 11946770586) (lf 11946770586)) (node (lf 140202699579551) (lf 1103475377931894816) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244337) (lf 972885282389524512) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 981884784794615862) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1008926176184107098) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 6124949611188743929864) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 891817192172601406) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483200005) (lf 126452897726504) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 963870381587218472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916691) (lf 8265123247394833252438) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8781650052977196253192) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 119855827861576) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 139650863038590) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275530) (lf 1103512759717183496) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 972865490508840982) (lf 3547567) (lf 3547567))) (node (node (lf 14429905047) (lf 128649974808587) (lf 14429905047) (lf 14429905047)) (node (lf 12819292319) (lf 8634031089679745056822) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 134704671260708) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227973) (lf 101166076264484) (lf 3227973) (lf 3227973))) (node (node (lf 12819095703) (lf 131954281513072) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 1080990367291932774) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 5903633718300100444168) (lf 16175177963) (lf 16175177963)) (node (lf 3506545) (lf 130854232637520) (lf 3506545) (lf 3506545)))) (node (node (node (lf 319495) (lf 11543543819) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 1008922871206674472) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 9150639020528540401750) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 999900281742016524) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 1008922873824018516) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 981902378054402134) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810651) (lf 1103472078591655956) (lf 1810651) (lf 1810651)) (node (lf 3244303) (lf 7305793441184017317910) (lf 3244303) (lf 3244303))) (node (node (lf 14563942537) (lf 1117024657037197323) (lf 14563942537) (lf 14563942537)) (node (lf 1597507) (lf 9371954895824997842998) (lf 1597507) (lf 1597507)) (node (lf 1053968771877191842) (lf 1103512761998884906) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3260753) (lf 882806693175001126) (lf 3260753) (lf 3260753))) (node (node (lf 106113677893777) (lf 1053958871507091540) (lf 106113677893777) (lf 106113677893777)) (node (lf 14832722061) (lf 1080981565829988424) (lf 14832722061) (lf 14832722061)) (node (lf 110621361578709332299202606) (lf 7305631303900850290696) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3416479) (lf 118760544010310) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 12886179851) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1053965468576858208) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 1117024657037197384) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 855785093397463048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1663115) (lf 1035927979182309430) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 139646433263656) (lf 7449468971) (lf 7449468971)) (node (lf 135804653084887) (lf 1117015860944076896) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007261) (lf 7305649324896429572116) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 1053959967663112203) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 1144037462198173792) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 134704671146006) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 7305658338692754096160) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 119858311430234) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 139650862661704) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577781959) (lf 1103512763743715396) (lf 16577781959) (lf 16577781959)) (node (lf 3440993) (lf 882806693846089776) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 139648446816382) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 100067101294632) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839167571) (lf 9371954912317672259668) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 7453376393276635529224) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 126456722931723) (lf 253963) (lf 253963)) (node (lf 1369121227842846736) (lf 1116992774689718326) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564384981) (lf 1103472077786349576) (lf 14564384981) (lf 14564384981)) (node (lf 1148553160883421374) (lf 7305793440084505690132) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117108525670533) (lf 1035951068658057312) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216672799) (lf 954868686333313078) (lf 69823216672799) (lf 69823216672799)) (node (lf 9371954918371161129118) (lf 134700912476192) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 972888580924456992) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 1053942378832674870) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 1080983770222166106) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 972854494452875272) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457387) (lf 107764488208452) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 136347495235595) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 12885491752) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 9150566962934502342742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 6272586616372495335436) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 9060515912) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 128654404042824) (lf 450611) (lf 450611)) (node (lf 12765570287405265141786) (lf 1103469879031496716) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 747680006884605974) (lf 3227913) (lf 3227913))) (node (node (lf 14563860629) (lf 139646433263627) (lf 14563860629) (lf 14563860629)) (node (lf 140200551833775) (lf 8265105215404137693238) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 1103478676869480486) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7305793448880598712356) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 119857237147720) (lf 1318945) (lf 1318945)) (node (lf 13893198019) (lf 1144042961098489962) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 675614716265152520) (lf 16175177901) (lf 16175177901)) (node (lf 3473779) (lf 7305793463174249873470) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1368199) (lf 128654404042763) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 117654455762984) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 1008926170010091610) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783959) (lf 891789697402585100) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731940489) (lf 116554944118795) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 1053959972092461142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 1103486372243030036) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 972886381230080022) (lf 3195157) (lf 3195157))) (node (node (lf 972865490509791368) (lf 100066027552808) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 6644359235) (lf 1144014369366769718) (lf 6644359235) (lf 6644359235)) (node (lf 1603336999258325028) (lf 1103503966308384816) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 118759605190694) (lf 3424597) (lf 3424597))) (node (node (lf 15100813457) (lf 981902376980660310) (lf 15100813457) (lf 15100813457)) (node (lf 129757137682628) (lf 119853479051336) (lf 129757137682628) (lf 129757137682628)) (node (lf 132507192090831) (lf 828752500516749320) (lf 132507192090831) (lf 132507192090831)) (node (lf 3441023) (lf 122060286967888) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 116558702633044) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 131951865233508) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 9150548947436481200212) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 101164197216264) (lf 1974385) (lf 1974385))) (node (node (lf 147335631970314) (lf 12886007880) (lf 147335631970314) (lf 147335631970314)) (node (lf 11879702699) (lf 1144042956669141032) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 9371981940512506298464) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438225983) (lf 7305658332095684329492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 1117010363385823243) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 139649520484452) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862863) (lf 1103475377529241626) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 828759099197227040) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230797) (lf 128654404452458) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295801989) (lf 1053958873923010644) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 1103503967784779846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 1071957878195994672) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1089541) (lf 12885229579) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 117659287601192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107619411) (lf 8634112170965712289876) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 8781541966586139164680) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 136352327852152) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 117660630483030) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930389) (lf 134702523547656) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 891794095449096212) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856606773254) (lf 1053965465221333003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575599) (lf 1053947878135644214) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 1103475378200330276) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 747687703466000420) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 12886179912) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575395639430) (lf 1035951072483262560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407546245323) (lf 6124985639985762959368) (lf 131407546245323) (lf 131407546245323)) (node (lf 3285391) (lf 108863999836230) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 11543830600) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 131954281152552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 186922681647124) (lf 9150593984532266614870) (lf 186922681647124) (lf 186922681647124)) (node (lf 8121147447) (lf 828752500785184780) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842271574581133446) (lf 131950455947336) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 981901278542774356) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 134702523580428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7305703369191469744150) (lf 3178765) (lf 3178765))) (node (node (lf 14563860617) (lf 1144040758250029158) (lf 14563860617) (lf 14563860617)) (node (lf 106115691389089) (lf 8855401025763917086774) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806307) (lf 134701315129382) (lf 6778806307) (lf 6778806307)) (node (lf 3490121) (lf 972886382169604132) (lf 3490121) (lf 3490121))) (node (node (lf 10805829789) (lf 128653330301000) (lf 10805829789) (lf 10805829789)) (node (lf 15772246211) (lf 1053958868151468104) (lf 15772246211) (lf 15772246211)) (node (lf 69826572574827) (lf 7231817306008113594376) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408249) (lf 118760007139390) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740061023700435124228) (lf 136350985707640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 792728653582860428) (lf 1144031961552699432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470535) (lf 1053962166686482522) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577650871) (lf 1071933684510752780) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456905) (lf 1080980467862077524) (lf 11879456905) (lf 11879456905)) (node (lf 135802505339063) (lf 1008926174841929818) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 134700107169812) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 972867689800564762) (lf 3227927) (lf 3227927))) (node (node (lf 972878685320413320) (lf 117658213859368) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15235326147) (lf 8855491097756464660534) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 134703731900490) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408215) (lf 882796791798988838) (lf 3408215) (lf 3408215))) (node (node (lf 1335331) (lf 1053959971018719318) (lf 1335331) (lf 1335331)) (node (lf 1062970471896088716) (lf 123152013983816) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507192058031) (lf 7305658325498614562824) (lf 132507192058031) (lf 132507192058031)) (lf 9060024331))))) (node (node (node (node (node (lf 90117) (lf 126452897726475) (lf 90117) (lf 90117)) (node (lf 6644097059) (lf 119857237229658) (lf 6644097059) (lf 6644097059)) (node (lf 6376005711) (lf 139646433263688) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 7305676339897124077576) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 106507) (lf 954863185621057590) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1035951066443415592) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 8855491117547673960538) (lf 65426780905495) (lf 65426780905495)) (node (lf 25233924214) (lf 693635711844433940) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812111379) (lf 981902375571374166) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 1117012565899018330) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001951) (lf 1103473178237517846) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244315) (lf 891797393983979546) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 131951865233448) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 117660629778504) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012120989734) (lf 1103490773108179006) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440987) (lf 118758396526630) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138823) (lf 10469801995) (lf 1138823) (lf 1138823)) (node (lf 11544076450) (lf 1144040759659315302) (lf 11544076450) (lf 11544076450)) (node (lf 62128917192777) (lf 8855419056655101018196) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 7305766411889671651336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 95118293049477) (lf 117660629778443) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 963870387358842934) (lf 12819226795) (lf 12819226795)) (node (lf 8191327264458147414166) (lf 9371999958209550696550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310388927) (lf 792714903646765076) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1243039678052057092) (lf 1035947770123173978) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12752142506) (lf 1080992564973011050) (lf 12752142506) (lf 12752142506)) (node (lf 140202699612367) (lf 134704671178778) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309867) (lf 118759605141536) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489035404) (lf 100066027700278) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 47834058006599) (lf 117660629893206) (lf 47834058006599) (lf 47834058006599)) (node (lf 2031846) (lf 134706147213392) (lf 2031846) (lf 2031846)) (node (lf 3539301) (lf 972886382974910512) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409392645) (lf 123154362794024) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 131952938975272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430150867) (lf 9150666041026793046100) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 1071931485487497224) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 117653516124167) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 128655746760810) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 134699301863432) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 999917874464931860) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 1144037459110920203) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117039) (lf 1053942375476953142) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212065) (lf 1103490771363348516) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 855785095276511268) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 12886179940) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 131954281152612) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458493610) (lf 666607517010395144) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3441009) (lf 1071967774337515594) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1105927) (lf 119858310889479) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 139646433034280) (lf 15772016811) (lf 15772016811)) (node (lf 121510330785989) (lf 8634112172065223917654) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 828759097855049740) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 963886874261880843) (lf 5435957261) (lf 5435957261)) (node (lf 303125) (lf 1080980470345105492) (lf 303125) (lf 303125)) (node (lf 990912328639266970) (lf 1103503963892465676) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 118759605059606) (lf 3326221) (lf 3326221))) (node (node (lf 14563844233) (lf 1117021358502264843) (lf 14563844233) (lf 14563844233)) (node (lf 106115624272032) (lf 1008906378800791606) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 1103490771766001706) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 792724799251415078) (lf 3178833) (lf 3178833))) (node (node (lf 10805813393) (lf 981901277469032532) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 117654455763016) (lf 14832722117) (lf 14832722117)) (node (lf 69826438324303) (lf 6493974564656153624584) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539321) (lf 999906875724660804) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 11544002699) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 1117012564825276506) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 1080992560946430024) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452463) (lf 792708306576998408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155211) (lf 100064618643510) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 128649974808616) (lf 7449485359) (lf 7449485359)) (node (lf 122610110882003) (lf 9372026973210245202010) (lf 122610110882003) (lf 122610110882003)) (node (lf 16711884985) (lf 6125057704176870785044) (lf 16711884985) (lf 16711884985))) (node (node (lf 10134659219) (lf 1035945571099918422) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1053965469650600032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 1103489670912180246) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 7231862355198526914592) (lf 3244321) (lf 3244321))) (node (node (lf 14698111123) (lf 11544002632) (lf 14698111123) (lf 14698111123)) (node (lf 55530236715075) (lf 126456722931784) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577847527) (lf 1103490773510832196) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 891806190077001770) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 128653330300939) (lf 1204363) (lf 1204363)) (node (lf 11544076420) (lf 1117024659453182064) (lf 11544076420) (lf 11544076420)) (node (lf 12396716473473078771728) (lf 8634085149367948017748) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974947) (lf 972885280778911752) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 123158187999243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 1035927981396901942) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 1103464381204840456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204243271870) (lf 101165002522644) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10537312389) (lf 1144034161180262490) (lf 10537312389) (lf 10537312389)) (node (lf 104465551409306) (lf 1144046258291196016) (lf 104465551409306) (lf 104465551409306)) (node (lf 9371954918371161194702) (lf 134702523744288) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3309873) (lf 891800692518862880) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 1008906382558887990) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 119859653148762) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 828739306377019400) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359083) (lf 104465953325118) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630683653) (lf 126453166161960) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 1008906378532012072) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698602707) (lf 981902373222563926) (lf 14698602707) (lf 14698602707)) (node (lf 1108019663920054450) (lf 7305577262904345001996) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695883) (lf 123151745351687) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880016) (lf 117659287601224) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558297154224275482) (lf 1103463281961631756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707))) (node (node (lf 7896026205551422750854) (lf 131950455947364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 8855392018564662329398) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095008) (lf 1103503965503078436) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162439) (lf 118759605174308) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 136352328024184) (lf 14966579351) (lf 14966579351)) (node (lf 12175256455500754599946) (lf 1144040762075234406) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941739) (lf 828744803935240200) (lf 1941739) (lf 1941739)) (node (lf 3359091) (lf 122060287705182) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 126455380754443) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1117009263874179112) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 9371999949413457674326) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 855760900383555596) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288604689) (lf 1008922871206674443) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 1008923975818674262) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 1103473178103300116) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 882787995705966614) (lf 3260687) (lf 3260687))) (node (node (lf 14564139169) (lf 1144050653854679160) (lf 14564139169) (lf 14564139169)) (node (lf 4765294659) (lf 1035927976699265078) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542276) (lf 1103490772168654896) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342673) (lf 891813892429758502) (lf 3342673) (lf 3342673))) (node (node (lf 123705863938193) (lf 1080980469271363668) (lf 123705863938193) (lf 123705863938193)) (node (lf 15906463885) (lf 1117010363385823304) (lf 15906463885) (lf 15906463885)) (node (lf 110621361574202983892762670) (lf 720650712538939400) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3359103) (lf 999917877820375110) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 10470088776) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1080987066341130336) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 1144046255204073544) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762365821102) (lf 882806691161735176) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1206973497100812292) (lf 1080963975456096310) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228243495) (lf 1053968763756265512) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 1144037459110953056) (lf 122610110881943) (lf 122610110881943)) (node (lf 1941725) (lf 738671708118220820) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 1080981567373705302) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 128654404042852) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862875) (lf 1103512760656707606) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 747685504442744864) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682651) (lf 123156846313568) (lf 121506840682651) (lf 121506840682651)) (node (lf 11953868501719538221060) (lf 981901279884951636) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781927) (lf 1103492972668338246) (lf 16577781927) (lf 16577781927)) (node (lf 3473761) (lf 891813893100847152) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597587) (lf 11543052299) (lf 1597587) (lf 1597587)) (node (lf 30239724199971) (lf 12886310952) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107603027) (lf 1035944469373681748) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 891787498379329544) (lf 679987) (lf 679987))) (node (node (lf 647179) (lf 128655746220043) (lf 647179) (lf 647179)) (node (lf 11216124826914795094032) (lf 1144014372453990454) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930391) (lf 1103473177297993736) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162371) (lf 882786896194338836) (lf 3162371) (lf 3162371))) (node (node (lf 954848892909928580) (lf 1035951066443415563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1432179319744348190) (lf 963875885588070454) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 9371954918370892693662) (lf 134704671227936) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3473717) (lf 118757993873440) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 1080963976596946998) (lf 6375596059) (lf 6375596059)) (node (lf 127008023109831) (lf 1117012567241195610) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098538) (lf 5534689829625983565832) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506539) (lf 118760410644548) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074084997) (lf 139647037456424) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732491784) (lf 116561118134312) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1744981) (lf 9371927891819419615318) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 8781343810401557757964) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433759) (lf 126452897726536) (lf 1433759) (lf 1433759)) (node (lf 417827) (lf 136350985551944) (lf 417827) (lf 417827)) (node (lf 122610379350171) (lf 1103472078054785036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 972868789043773462) (lf 3260681) (lf 3260681))) (node (node (lf 12416458903) (lf 1053968765702455398) (lf 12416458903) (lf 12416458903)) (node (lf 140200551833759) (lf 963870382527004726) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 134702523793446) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 882795692287361060) (lf 3293511) (lf 3293511))) (node (node (lf 158331889238032) (lf 123155772080200) (lf 158331889238032) (lf 158331889238032)) (node (lf 14698537163) (lf 1144046259633373296) (lf 14698537163) (lf 14698537163)) (node (lf 1941677) (lf 972859992011096072) (lf 1941677) (lf 1941677)) (node (lf 3506547) (lf 972885284402790462) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1630343) (lf 131952939163760) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 1035945568885194792) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002017000365523092) (lf 8486511200076538052698) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 972886380558991372) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805715085) (lf 1035944471588290644) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 1080981569856733270) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810645) (lf 1103489670777962516) (lf 1810645) (lf 1810645)) (node (lf 3227925) (lf 8191246163922941165590) (lf 3227925) (lf 3227925))) (node (node (lf 972878685320429716) (lf 12886179880) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13356277955) (lf 8634112154473037873206) (lf 13356277955) (lf 13356277955)) (node (lf 195719848296484) (lf 134702926594110) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473749) (lf 999900283486847014) (lf 3473749) (lf 3473749))) (node (node (lf 15101075617) (lf 1008923974744932438) (lf 15101075617) (lf 15101075617)) (node (lf 120959836651660) (lf 1053962166686400584) (lf 120959836651660) (lf 120959836651660)) (node (lf 132507192090799) (lf 972867688592605192) (lf 132507192090799) (lf 132507192090799)) (node (lf 3473791) (lf 130856380121168) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 117658214260822) (lf 1138821) (lf 1138821)) (node (lf 6778298403) (lf 136349911810148) (lf 6778298403) (lf 6778298403)) (node (lf 16040714439) (lf 9371909876321398472788) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 118759604944904) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940485) (lf 12885491723) (lf 9731940485) (lf 9731940485)) (node (lf 11879702695) (lf 1117024657037197352) (lf 11879702695) (lf 11879702695)) (node (lf 118211661586583) (lf 9150639026026098540640) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 747678907372978196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 1144031962157006934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259563) (lf 1053968768185483366) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862815) (lf 134702523695130) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457321) (lf 7305703374689027883040) (lf 3457321) (lf 3457321))) (node (node (lf 88521223348365) (lf 131952939335792) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561454579844) (lf 1080980471687282772) (lf 116561454579844) (lf 116561454579844)) (node (lf 16712081639) (lf 1103512763877933126) (lf 16712081639) (lf 16712081639)) (node (lf 3391845) (lf 7305793455477668479024) (lf 3391845) (lf 3391845)))) (node (node (node (lf 872488965) (lf 9060286504) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 119858310889512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839151171) (lf 9371981933915436531796) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 909801896888844296) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 136352327729163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 119859653738586) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101272277) (lf 1103486371437723656) (lf 15101272277) (lf 15101272277)) (node (lf 3260675) (lf 972886381095862292) (lf 3260675) (lf 3260675))) (node (node (lf 10256777031044682629126) (lf 1080987064931844192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575583) (lf 1080969475899916342) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818512) (lf 1103478676735262756) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522871) (lf 972868789983297572) (lf 3522871) (lf 3522871))) (node (node (lf 10805829787) (lf 116561118724180) (lf 10805829787) (lf 10805829787)) (node (lf 1035945575865442438) (lf 1053965470992777312) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962027) (lf 828743704423596040) (lf 131407411962027) (lf 131407411962027)) (node (lf 3309935) (lf 118760544862278) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221601413) (lf 116559775956999) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 139650862661672) (lf 11745468587) (lf 11745468587)) (node (lf 1531270608053633044) (lf 9371954913417183887446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 738667310071709708) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 136348502523976) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1008922876307046484) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 1103489670241091596) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 792716003158392854) (lf 3195149) (lf 3195149))) (node (node (lf 14564139159) (lf 1144040757645852683) (lf 14564139159) (lf 14564139159)) (node (lf 106115691323553) (lf 9150548930943806783542) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 134704671277094) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 118758262308900) (lf 3162443) (lf 3162443))) (node (node (lf 106113677910173) (lf 131951865233480) (lf 106113677910173) (lf 106113677910173)) (node (lf 15772377291) (lf 1117009263874179144) (lf 15772377291) (lf 15772377291)) (node (lf 62129856929839) (lf 7305604282303086018568) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 999917877283504190) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205138888510980100) (lf 139649520558206) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907620) (lf 1008926169741606952) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641470487) (lf 1080983764853358682) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957162926262) (lf 999917873928060940) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11879587985) (lf 1117009264881107028) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 119858310971482) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 134704671129620) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 828753601236353050) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 119857237147688) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 9150639002936354357302) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 16443179088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 891803991053746214) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 1080981568782991446) (lf 2617548835) (lf 2617548835)) (node (lf 129757137633420) (lf 1117015860944044104) (lf 129757137633420) (lf 129757137633420)) (node (lf 140203907735759) (lf 747672310303211528) (lf 140203907735759) (lf 140203907735759)) (lf 100064618266635))))) (node (node (node (node (node (lf 155653) (lf 131950455947275) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1035947771532460122) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 1053968763756265544) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485263) (lf 765686708812726280) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 221195) (lf 963870384875814966) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1053965465221333032) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672326) (lf 9150639022727563657306) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3080313) (lf 7305631310497920057364) (lf 3080313) (lf 3080313))) (node (node (lf 3422724115) (lf 1008923973335646294) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1144034163663290458) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701903) (lf 1103475377260806166) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 118757591220250) (lf 3277083) (lf 3277083))) (node (node (lf 10537361555) (lf 136349911810088) (lf 10537361555) (lf 10537361555)) (node (lf 8338874188302428700867) (lf 119859653066824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 134702925742142) (lf 16040911075) (lf 16040911075)) (node (lf 3473755) (lf 999890383050244134) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204359) (lf 10470121572) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 1080992563899269226) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750363153) (lf 9150566961834990714964) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194289) (lf 972881982243979272) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537246853) (lf 119859653066763) (lf 10537246853) (lf 10537246853)) (node (lf 16040452267) (lf 981884785868357686) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 9372063010803357253738) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310257855) (lf 972874286467776532) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10537312403) (lf 1035947767908483083) (lf 10537312403) (lf 10537312403)) (node (lf 12752142490) (lf 1117021361992040554) (lf 12752142490) (lf 12752142490)) (node (lf 140202699612319) (lf 1103472079396962336) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178801) (lf 7305793446681575456800) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 954863187030343734) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 1035945574925123670) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644964582) (lf 134705074339934) (lf 16644964582) (lf 16644964582)) (node (lf 3359079) (lf 118759067615280) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483134469) (lf 9060515880) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 136350985551912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698586323) (lf 9372026969911710318676) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 999917873659625480) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 117656804573256) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 131954281644144) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905995) (lf 134704671031304) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 7305631311597431685142) (lf 3482023) (lf 3482023))) (node (node (lf 12282224791) (lf 126452897726564) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117023) (lf 1116992771199664182) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025179297) (lf 1103492970386636836) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178821) (lf 882806693040783396) (lf 3178821) (lf 3178821))) (node (node (lf 12819095707) (lf 126456723374182) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 136352327729252) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062978719843958954) (lf 972858892499451912) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3457393) (lf 14497022032) (lf 3457393) (lf 3457393)))) (node (node (node (lf 73735) (lf 119858311258202) (lf 73735) (lf 73735)) (node (lf 15771984035) (lf 963886874261880872) (lf 15771984035) (lf 15771984035)) (node (lf 117112149942421) (lf 8855473100950141190230) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 891813890684928012) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731785) (lf 981901276328181844) (lf 2214731785) (lf 2214731785)) (node (lf 169328146415636) (lf 1117009267364134996) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101305051) (lf 1103512759985618956) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 999900282413105174) (lf 3162383) (lf 3162383))) (node (node (lf 14564139157) (lf 1144042957273284714) (lf 14564139157) (lf 14564139157)) (node (lf 106115624206496) (lf 8486511180285328752694) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442819) (lf 134701583564842) (lf 15772442819) (lf 15772442819)) (node (lf 3211601) (lf 972874287675736102) (lf 3211601) (lf 3211601))) (node (node (lf 12953329821) (lf 1008922875233304660) (lf 12953329821) (lf 12953329821)) (node (lf 15906463941) (lf 1035945568885194824) (lf 15906463941) (lf 15906463941)) (node (lf 110620845065368920025317422) (lf 828750301493461000) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3187075) (lf 999917877686157380) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 100066028216374) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 123155772112992) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 1117021358502264904) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017742) (lf 972874285662470152) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269899) (lf 100062269456395) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 131948912345128) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 9372063002007264231514) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531563521802424) (lf 6493992585651732906004) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403094675) (lf 1035945568885194763) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1080987067414872160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424395685918) (lf 1103490770423824406) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 738678305187987488) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 116559776546900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021443) (lf 128655746220104) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911047) (lf 134703328395332) (lf 16040911047) (lf 16040911047)) (node (lf 3375457) (lf 8781541985277836836906) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 136349911933048) (lf 1335435) (lf 1335435)) (node (lf 30239321546787) (lf 1144046257217454192) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553901350691461298454544) (lf 8855446078252865290324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 8191237149027105013768) (lf 974931) (lf 974931))) (node (node (lf 139275) (lf 12885721099) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 1053942379906416694) (lf 1450033) (lf 1450033)) (node (lf 123709622509781) (lf 1103466580228128776) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204243140798) (lf 999900282278887444) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14295474325) (lf 123154362826848) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 1144050656337707128) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 1103486373048336416) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326257) (lf 972886381901168672) (lf 3326257) (lf 3326257))) (node (node (lf 6375612447) (lf 100066027929654) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 1035947773948379226) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 7305541231908302716936) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 118760007991358) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630814725) (lf 131950455947304) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 1035927976698888232) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134467) (lf 8486484176279750525014) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 666609716033650700) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 123154362794056) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 119858310889544) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558297154224209946) (lf 1103464381473275916) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 828753600967917590) (lf 3178761) (lf 3178761))) (node (node (lf 10805764245) (lf 131948912345099) (lf 10805764245) (lf 10805764245)) (node (lf 17114325167) (lf 9371900852629469298742) (lf 17114325167) (lf 17114325167)) (node (lf 123709958062240) (lf 1103512761596231716) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211591) (lf 999900283352629284) (lf 3211591) (lf 3211591))) (node (node (lf 14966841503) (lf 139650862907518) (lf 14966841503) (lf 14966841503)) (node (lf 12175328513094792527882) (lf 1080992566315188330) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 7231799291609604079624) (lf 15906726061) (lf 15906726061)) (node (lf 3391859) (lf 130856380727406) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 128654404042759) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 1144030862041055272) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406084) (lf 9372026971011221946454) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 7305793435686459179020) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 1008922874092453972) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 117659287715926) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 1103475377126588436) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 972885281718435862) (lf 3293455) (lf 3293455))) (node (node (lf 14564139145) (lf 1144050653250650123) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 1053942375477182518) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542244) (lf 134701986218032) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375445) (lf 909828290939273254) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454621) (lf 1117009266290393172) (lf 123708011454621) (lf 123708011454621)) (node (lf 14832672909) (lf 1144031961552699464) (lf 14832672909) (lf 14832672909)) (node (lf 132507192090855) (lf 972865489569316872) (lf 132507192090855) (lf 132507192090855)) (node (lf 3383707) (lf 118760812445770) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 10469572619) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1117015863360159840) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 1144050653250650184) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762097385646) (lf 891813890416492552) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1206973497100812292) (lf 1116992771199516683) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468967) (lf 1144040757645852712) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415303) (lf 8634112177562782056544) (lf 135804250415303) (lf 135804250415303)) (node (lf 16376496348) (lf 972867689397911572) (lf 16376496348) (lf 16376496348))) (node (node (lf 14161207443) (lf 1080981567642140758) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 131952938975332) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 1103472078994309146) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 972868789714862112) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 11544002660) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940559313576148996) (lf 1008922877649223764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 134703462613062) (lf 15503777959) (lf 15503777959)) (node (lf 3490145) (lf 101166881570864) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 100064618266664) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 11543314472) (lf 56628540137507) (lf 56628540137507)) (node (lf 5704933443) (lf 1080980466318475348) (lf 5704933443) (lf 5704933443)) (node (lf 1666396739890462770) (lf 972886380290555912) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385055) (lf 128655746490474) (lf 385055) (lf 385055)) (node (lf 11216124826914795094032) (lf 12886310984) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272279) (lf 1103475376321282056) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 972885281584218132) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 1035951068926492768) (lf 1237015) (lf 1237015)) (node (lf 1432213954964602910) (lf 981890284097585206) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 9371950412022486253726) (lf 1103512761327796256) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3506485) (lf 999917875270238240) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 1116992773615976502) (lf 4228112407) (lf 4228112407)) (node (lf 963883583311200390) (lf 1144034165005467738) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545428901930) (lf 5903624711100845686792) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3162479) (lf 1071964475802632260) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221568645) (lf 12886311047) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 117660629778472) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 1008923970986836054) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 7305631306099873546252) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 126450682888203) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 139649520484424) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066955) (lf 1103473177566429196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 8191102048734865047574) (lf 3293449) (lf 3293449))) (node (node (lf 14563942551) (lf 1053968763756265483) (lf 14563942551) (lf 14563942551)) (node (lf 9371810785588483047582) (lf 8486466144289054965814) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 8191237164420267802660) (lf 3342663) (lf 3342663))) (node (node (lf 1297089471455674384) (lf 10469802056) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15772278987) (lf 1144050657679884408) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 8191029983444245594120) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 891817185193279550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 136350985674872) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 1053959967663112232) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834291348) (lf 9150593986731289870426) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 118756651696140) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456909) (lf 1035944469373550603) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1117010366875762774) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 1103490770289606676) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 118757322784790) (lf 3162391) (lf 3162391))) (node (node (lf 972878684649324680) (lf 10469572648) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13624713411) (lf 8855473083357955145782) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 134703329247300) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 1071957877524906022) (lf 3490133) (lf 3490133))) (node (node (lf 123708011454609) (lf 117658213974102) (lf 123708011454609) (lf 123708011454609)) (node (lf 129755929673868) (lf 1117012562409111624) (lf 129755929673868) (lf 129755929673868)) (node (lf 140203907735783) (lf 828753600028393480) (lf 140203907735783) (lf 140203907735783)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 117658213859339) (lf 1204357) (lf 1204357)) (node (lf 6778331173) (lf 139648446742628) (lf 6778331173) (lf 6778331173)) (node (lf 16040845519) (lf 981901273710936148) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713616) (lf 999900281473581064) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 95118293082253) (lf 12886040648) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 105565331488822) (lf 12819243183) (lf 12819243183)) (node (lf 135804653068487) (lf 9372026976508780085344) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563640382) (lf 8191102047635353419796) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 1008926169741606923) (lf 1220629) (lf 1220629)) (node (lf 12819259547) (lf 1080990365949755494) (lf 12819259547) (lf 12819259547)) (node (lf 122610245099727) (lf 1103486372645683226) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162411) (lf 972874287273082912) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084564) (lf 136350985846904) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 1117009268706312276) (lf 1630279) (lf 1630279)) (node (lf 16644964582) (lf 134703731048522) (lf 16644964582) (lf 16644964582)) (node (lf 3424613) (lf 882802289357127728) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409359877) (lf 116557292929064) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 123156845821992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839151123) (lf 8855491114249139077204) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 972888579313844232) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 139650862735486) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 123158188621920) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 1103489669972656136) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 8191246162823429537812) (lf 3285391) (lf 3285391))) (node (node (lf 10256777044239291965446) (lf 1117015861950873696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114341567) (lf 1144019870683217974) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818464) (lf 134702523777060) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277119) (lf 828759099465662500) (lf 3277119) (lf 3277119))) (node (node (lf 10805829783) (lf 117660630351958) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489704943750) (lf 1117015865776078944) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 7010429355525432049672) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342703) (lf 999907981276201030) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074183301) (lf 116559776374868) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 117653516124200) (lf 11611234467) (lf 11611234467)) (node (lf 1531270608053633044) (lf 1035945568885309526) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800663) (lf 828753600296828940) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 136348770959432) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 116559776088148) (lf 1466531) (lf 1466531)) (node (lf 999920078253867210) (lf 1103490769752735756) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 972874286601994262) (lf 3244301) (lf 3244301))) (node (node (lf 12416458901) (lf 1080992562489983082) (lf 12416458901) (lf 12416458901)) (node (lf 106115288670369) (lf 9371909859828724056118) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459491) (lf 1103503965637296166) (lf 7181459491) (lf 7181459491)) (node (lf 3195211) (lf 999917875538673700) (lf 3195211) (lf 3195211))) (node (node (lf 123705863954589) (lf 136349911810120) (lf 123705863954589) (lf 123705863954589)) (node (lf 129207314800843) (lf 1144030862041055304) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574823) (lf 693629114774667272) (lf 69826572574823) (lf 69826572574823)) (node (lf 3449251) (lf 972886384317087812) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605864921497911300) (lf 105565331185718) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907596) (lf 1053962166686400552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 47834326425623) (lf 1117012562409193562) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 7305586274501646270484) (lf 2039929) (lf 2039929))) (node (node (lf 792721505079361672) (lf 1117009263874179083) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015642841239) (lf 1035947772606201946) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 1103512760522489876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 891813891624452122) (lf 3293463) (lf 3293463))) (node (node (lf 1270031589404983306) (lf 123155772080168) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14161600707) (lf 9371999931821271629878) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 16443441336) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490135) (lf 972886382303821862) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 1117010365802020950) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 1144037459110920264) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 972868788104249352) (lf 140203907735727) (lf 140203907735727)) (lf 12886007819))))) (node (node (node (node (node (lf 286725) (lf 136348502523915) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 1053962170041974874) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 1080990361923141704) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485231) (lf 828759097586614280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 352267) (lf 981884783385329718) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1144037459110920232) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 9371999951612480929882) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130777) (lf 720657309608706068) (lf 16712130777) (lf 16712130777))) (node (node (lf 5570207763) (lf 1008923970718318603) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 123156845854816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701855) (lf 134702523662358) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 999917874867585050) (lf 3178785) (lf 3178785))) (node (node (lf 14698127515) (lf 139648446742568) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 123158187999304) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 134704671473726) (lf 15504007367) (lf 15504007367)) (node (lf 3490139) (lf 999917875672891430) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 126454307283046) (lf 1335431) (lf 1335431)) (node (lf 11074289796) (lf 1117021360918298730) (lf 11074289796) (lf 11074289796)) (node (lf 12396644407632502259728) (lf 9371927890719907987540) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175177905) (lf 7305793433487435923464) (lf 16175177905) (lf 16175177905))) (node (node (lf 11610988677) (lf 119859653468250) (lf 11610988677) (lf 11610988677)) (node (lf 12819226791) (lf 1008906383632629814) (lf 12819226791) (lf 12819226791)) (node (lf 9076770979996205891734) (lf 1103458883646619656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203773386943) (lf 882806691967041556) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14295408787) (lf 1053962166686400523) (lf 14295408787) (lf 14295408787)) (node (lf 12752076954) (lf 1144042959756312682) (lf 12752076954) (lf 12752076954)) (node (lf 140202699579599) (lf 1103473178908606496) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211569) (lf 882793493264105504) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 963870386285101110) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 1053959973434638422) (lf 56630687883331) (lf 56630687883331)) (node (lf 2031856) (lf 5903588682303826657288) (lf 2031856) (lf 2031856)) (node (lf 3408231) (lf 999917876343980080) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630618117) (lf 9328951336) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 139649520484392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916739) (lf 9372062998708729348180) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1071975467697684488) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 117657073008712) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880044) (lf 136352328155256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232909840411) (lf 1103503963624030216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 720658409120333846) (lf 3514795) (lf 3514795))) (node (node (lf 14429708439) (lf 126450683117579) (lf 14429708439) (lf 14429708439)) (node (lf 12819292335) (lf 1144014369366540342) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961569) (lf 134701180911652) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195205) (lf 891813892295540772) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 128655746629738) (lf 14966579355) (lf 14966579355)) (node (lf 1477220814650114056) (lf 139650862661732) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1071985919098699946) (lf 8191020976244990836744) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3482023) (lf 122058139484240) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 123156845821959) (lf 188423) (lf 188423)) (node (lf 8633859947400709554314) (lf 981901273039798312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237829) (lf 9371981935014948159574) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114800375) (lf 101164465651724) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473609) (lf 1008922871206674439) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 1144030865128407124) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1103469879568367636) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 8191210135125922136086) (lf 3211535) (lf 3211535))) (node (node (lf 12416458889) (lf 1117024658043895920) (lf 12416458889) (lf 12416458889)) (node (lf 106115221553312) (lf 8855446061760190873654) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772442787) (lf 134704671309866) (lf 15772442787) (lf 15772442787)) (node (lf 3244369) (lf 855785095410728998) (lf 3244369) (lf 3244369))) (node (node (lf 15100813469) (lf 1035944472997576788) (lf 15100813469) (lf 15100813469)) (node (lf 13624713357) (lf 1053959967663112264) (lf 13624713357) (lf 13624713357)) (node (lf 110621361578709332567638062) (lf 7231844327605877866504) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3219847) (lf 1071975471724216388) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 12886179975) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 1035951070067343456) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 1144042956669141064) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017710) (lf 8781442887394336833544) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1400971) (lf 1035927978913873974) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 136347495727144) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 1035951066443448416) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007277) (lf 828752501322055700) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 1053959969609433174) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1117015864433901664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195735) (lf 134700241387542) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 828753601639006240) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397525) (lf 117659288174678) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 136352327729224) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 134704671522884) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 118758664962090) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 136349911810059) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1144050655263965304) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 8781532959386884407304) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 12886040676) (lf 253969) (lf 253969)) (node (lf 62125695688745) (lf 1080963977670688822) (lf 62125695688745) (lf 62125695688745)) (node (lf 136903762043093) (lf 1103469878763061256) (lf 136903762043093) (lf 136903762043093)) (node (lf 140203706269886) (lf 7305766418486741418004) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14295408773) (lf 123152013983755) (lf 14295408773) (lf 14295408773)) (node (lf 69823216672815) (lf 105565330669622) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371954918371161194654) (lf 1103490771094913056) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3391797) (lf 8191246169420499304480) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 1035927980323160118) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1053962172457893978) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 630578719991365640) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441003) (lf 891820490707484740) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1144014369366392872) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569923) (lf 8855419057754612645974) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 675616915288408076) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 123151745351691) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 11543543880) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 1103466580496564236) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529))) (node (node (lf 12416376981) (lf 136347495727115) (lf 12416376981) (lf 12416376981)) (node (lf 17114325151) (lf 8043744286519220420662) (lf 17114325151) (lf 17114325151)) (node (lf 123709823844512) (lf 1103475378334548006) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227975) (lf 1071957877390688292) (lf 3227975) (lf 3227975))) (node (node (lf 8191210140627843104918) (lf 117658213859400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12175328519692063694858) (lf 1117021363334217834) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1974509) (lf 7305586267904576503816) (lf 1974509) (lf 1974509)) (node (lf 3424627) (lf 1071978769453793374) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 128654404280426) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1008923970718318632) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 9372062999808240975958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 972885281047347212) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 116557293060180) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 1035945573582946390) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843421) (lf 134702523645972) (lf 1843421) (lf 1843421)) (node (lf 3326223) (lf 891795194960723990) (lf 3326223) (lf 3326223))) (node (node (lf 828750302433935496) (lf 11544002600) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033746499) (lf 1080963973644058678) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 134704671359024) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 101166210482214) (lf 3391829) (lf 3391829))) (node (node (lf 12953329809) (lf 1144030864054665300) (lf 12953329809) (lf 12953329809)) (node (lf 15906414733) (lf 1008926169741606984) (lf 15906414733) (lf 15906414733)) (node (lf 140203907735787) (lf 8191075019440519381000) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408255) (lf 999917878088810570) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 128653330301028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 8855401042256591503444) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 909828288926007304) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1206973497100812292) (lf 1144014369970962486) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449600047) (lf 1117021358502264872) (lf 7449600047) (lf 7449600047)) (node (lf 119311441649815) (lf 8855473106447699329120) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 828753600833699860) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 1117010364392734806) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 136350985551972) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 1103473178505953306) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260711) (lf 8191102054232423186464) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230805) (lf 126455381196902) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295802051) (lf 116561118265428) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 134704671539270) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 118759605272624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 12886007848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 116559775957032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5704933395) (lf 1144030862041186388) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 8191246156226359771144) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 131954281152523) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 116561118855252) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885015) (lf 1103478674856214536) (lf 16711885015) (lf 16711885015)) (node (lf 3195139) (lf 7453376399873705295892) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 1053965467167572064) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575607) (lf 105565330898998) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1103473179177041956) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 828753601907441700) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 1144014371380248630) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 123158188032096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630361895557480490) (lf 6051198663690790535176) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3244399) (lf 909835988728627270) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000375941) (lf 12886310923) (lf 10000375941) (lf 10000375941)) (node (lf 1342097980609806346) (lf 119859653066792) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 186922681647172) (lf 8486511197877514797142) (lf 186922681647172) (lf 186922681647172)) (node (lf 8121147479) (lf 720652911562194956) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 128651921014856) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 963886880033259604) (lf 1499315) (lf 1499315)) (node (lf 122610245066907) (lf 1103475376589717516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 828759098526138390) (lf 3326217) (lf 3326217))) (node (node (lf 12416376969) (lf 1117019159478976523) (lf 12416376969) (lf 12416376969)) (node (lf 106115691389105) (lf 8634040096878999814198) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806339) (lf 1103490771497566246) (lf 6778806339) (lf 6778806339)) (node (lf 3457353) (lf 891802891542118436) (lf 3457353) (lf 3457353))) (node (node (lf 1297089471455674384) (lf 126454307012680) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14698504387) (lf 116554944118856) (lf 14698504387) (lf 14698504387)) (node (lf 62129856929895) (lf 828747002958528520) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375481) (lf 972886383914434622) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134925950981) (lf 136350985551883) (lf 40134925950981) (lf 40134925950981)) (node (lf 130303739076749) (lf 1117010363385823272) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 1035947767908565082) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 999876089399083020) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 1053958868151468043) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 1144031964640034902) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810589) (lf 1103492969312894996) (lf 1810589) (lf 1810589)) (node (lf 3211543) (lf 999917874599149590) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320429704) (lf 116558702215208) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14161584323) (lf 9371981917422762115126) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 134703463465030) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359063) (lf 7305793449980110340134) (lf 3359063) (lf 3359063))) (node (node (lf 8265006124671624773776) (lf 1035945572509204566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129757137682572) (lf 1144034160575987784) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507192058063) (lf 7231871349203642138632) (lf 132507192058063) (lf 132507192058063)) (lf 10470088715)))) (node (node (node (node (lf 1335429) (lf 119857237147659) (lf 1335429) (lf 1335429)) (node (lf 6778298373) (lf 1053968767111741542) (lf 6778298373) (lf 6778298373)) (node (lf 1071978770998051014) (lf 8486484175180238897236) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 202317723713584) (lf 1071957875511640072) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10537279629) (lf 116561118134283) (lf 10537279629) (lf 10537279629)) (node (lf 16040468655) (lf 100067101442102) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 9372063005305799114848) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563509310) (lf 828759098391920660) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5704425491) (lf 119853479051275) (lf 5704425491) (lf 5704425491)) (node (lf 12819194011) (lf 1117019162968784998) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612375) (lf 1103490770692259866) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195179) (lf 891813892027105312) (lf 3195179) (lf 3195179))) (node (node (lf 990879889489084556) (lf 139649520730238) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47833655337027) (lf 1144030866470584404) (lf 47833655337027) (lf 47833655337027)) (node (lf 16644964582) (lf 16443441232) (lf 16644964582) (lf 16644964582)) (node (lf 3457381) (lf 972885283463266352) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483101701) (lf 117656804573224) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 126455380754472) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107586627) (lf 9150639019429028773972) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 118756383260680) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 139650862661643) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 12886311012) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 1103490769484300296) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 8781541973183208931348) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 1117015860944044043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 963870381587365942) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556703776) (lf 1103486373316771876) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309887) (lf 792723699739787300) (lf 3309887) (lf 3309887))) (node (node (lf 12819112095) (lf 119859653607514) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 126456722931812) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690250) (lf 7231790284410349322248) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3375473) (lf 1071965575314260038) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 116559775957003) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 128649974579240) (lf 15772000427) (lf 15772000427)) (node (lf 186922681532436) (lf 1117010363385938006) (lf 186922681532436) (lf 186922681532436)) (node (lf 8523800631) (lf 7453232280287582666764) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 139647037456456) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 1035944474071318612) (lf 1466515) (lf 1466515)) (node (lf 999920078253867162) (lf 134699570298892) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 891813891356016662) (lf 3260685) (lf 3260685))) (node (node (lf 14563942549) (lf 1080992560946429963) (lf 14563942549) (lf 14563942549)) (node (lf 869299194036617376) (lf 8634058111277509328950) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772475619) (lf 1103512761730449446) (lf 15772475619) (lf 15772475619)) (node (lf 3244363) (lf 828755801064947750) (lf 3244363) (lf 3244363))) (node (node (lf 12953329823) (lf 139648446742600) (lf 12953329823) (lf 12953329823)) (node (lf 129207314768067) (lf 981902372551442504) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897071) (lf 972862191034384392) (lf 62129856897071) (lf 62129856897071)) (node (lf 3473785) (lf 8191246189211708604484) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79174032212100) (lf 105565330522123) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 1144034160575987752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 1144034160576069722) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924214) (lf 675621313334919188) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 1144030862645379156) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1053962171115716698) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001999) (lf 1103469879702585366) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162395) (lf 101165405175834) (lf 3162395) (lf 3162395))) (node (node (lf 10404368998033136959498) (lf 10469802024) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 9372026953419035902006) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 134705074077790) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 8191246172719034187814) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 1144031963566293078) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 131948912345160) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485287) (lf 8191102041038283653128) (lf 140203773485287) (lf 140203773485287)) (lf 9060286475))))))
set_option maxRecDepth 524288 in
private def p31294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b6327846c88e7193c239468d8c9a1a3208cc08d02310636046818c877301cc1dc43bb80e60eea1dac073076940b61bd902ca28b014c80a5143a1f201e28a0c085020605f2868c565006d1c9e07390d08e3f1c9c38f513f8ba60fc287ac1b100d20bac87a43bd80e60ef289ec1c10a6944ee29885332273112c27151378b9a09f289ac5ef0d5d1cfe3c5873ea267140457447618e821d8237fc7e50dfd08ae115823ca263040409c512f8c4a0b22896c21d200944ae1029121855201c48905129840a089a893c2a50c2d1bae20c859881771bac05d5125896a153a03fc027003e01fa891c61b085144862c78242a23f036407a80fb034544763a586cc8d87019404486c322191e9e3e687a6a2371d343aec7e70eb94466047829901b1445e16080d8a22b019488a50b9817642e409d511580f600241d443e181220f82889c07105360362888c3c5084d1c661758718a21f031416540978076025a886c3ff00ca0dbc1e183aa8dd31ba405d510b8ec610a2374c6e90da201f2377c6ef01754426032813aa1fb14e487e51078da21d9a372c6e501751fa611582388f9b1fa43e68634a20b0194126803f00f11ca63688728a187039412782870e31429e29c842c8e330194861878b0e3208dc0088007214d430e03286d50dfa430a39ec7b90e7942ae05d90ab03ad1c0e37c8702a163005c05d90b10d6d1c8e3c587228e931f543a45103840e09f2880c62520211d563a08754a16f42dc05d50ff84de081c11046e78dce02ea806c0bb201a109a87ec0bb085a403680686e4a1f703d416250f9a1a6074a86cc05d21b1024e03280dd012601ec87bc6d10db943d60848138a1e710e427d84caa1e313ec64950ef8866115a12bc08704ad43b603280e50352074c09c86f90e1543ae3b587410dc51b86391878b0dc143a607a82710589439e32984fd0e7543960f2819c8d7f1afc3b550e38536090238dc7c70e3540f605d903d00f505360a7814d06c51b1e3638774a1c31fbc3c0c7e90f01412629e90490d051f6e3ee87da8ddb1bb405d50df8efa1e5c3fa476f8fd21dba86ec1ed06c9436e32e85010d3d1fae3f687eb21111d4e0788752a1b3081411050d7817642c438f471d8fca1c7286ac1ff0af608f238ac7d50e29434e38586d18faa1b42868c069049e434209fc067017642e409f50d1807a01e236dc7e70db5426684c82b2a19f3fec3cc50a18c6a42843cc50cd8fce1c7a862c0692189432e0d390c98176025485bc6e50fca1b6258ec0e105651d4e045804f01551c462ec8b1c8d871d5435fc0bb0d861bba35ac7110e321ad435f86cd0ea642da863c6e9017542de85b807c8e9f1f543a750c583fe08e2861c079000a04e2860c053202542fe04982b1217b1b6c393c7e70e4d42ee85c80ba8d7b1af405d46f98faa1be285cc6f90faa1ba235ec6bd0dd51cae35f872aa16f00241d546f58fca1bd284bc079017640f684b86cc8e0b1ee438246fba07a0ac235ec6bd0df604e2851d0a30e2142d60d78138a1671f9438847018fce1c023a5c7e50e9542c63f386e6a15f1c1c0ea50ad83a602ec855d0970e0d42a606082c48e2f1bec3dc8716a14f04e403c90a58dea428e3f286cc8de31f9c37850a18fda1f2a815c0912055427e35f8718a13b1fbc3d6c7e90f5908ae38c80bb0d7e1bb2111c223003e08aa84dc2b1213302ec39290978fca1b9284ac071054e081412047c580e20a9c10282428d8b1b143e25093804200d41105091883214d27fec6531ff9423e2fa86aa8e77108c82646c98d921cea108c64f095e1a32107c20f0422192a82bc4f720ad423622c87750d061b1e36387e08d971b2c3f5508b813e0fea844c6530d3d1cbe3f4872e8d971b2c3eb8682a10f19841d28484a10b035c29950838cda1934189868ca103194c341507fa05e00da83ec77108b141ee32f869e8e731fb439c50798c9e110c25884f5025a11ba83bc43308b141d627486948f9f1f3c31a47718fba1dc2839c6670d5541c628c905ea0df1db43bfc7ed0efd41b607d82c4a0d707b42a75069899618d43c187dd0f9d419e24290658eda1dde3f68776a0c70c9419382dd04cd1cc63ee8730a0c30d9482fc2c30576036282ec031006615a282dc4f7013e07ac0cf5059842a0a94133505783d2027c0cf50558c72401a3a2c2a104cd110621984410726005c3a287e50d65414e2e584e907b60fc2828c69b0c3a413e3f587ed0f7d413633f904b8a7641263ed87dd0f21411e2188456a08b08241038328a0870c94194808f040e0a8c1335041867a0c9281fc09108260dec1f0503d8e221f94392503b8832072c24f852ca063408c81884a6a0731d4481bc7b90df540d61db90338b0e164432550318382408c3388530a05f0824105864aa05b01cc20983b4a05710541f050298cce19ac2955027883a0362812c4ef07ed408e0e0852ca0430ffc21547898fca1e2280fc4ef07f540762e98694a0371934333868ca0330b2c80bc0d303ed405603680f900fd404e036807ea02303ec1ae82caa01f1d2c806c7e50ec512a614f8614894712a432084a28a5f01cc1b983b68a5714bc06a852aa017174c804c63b200f13dc34a50058d0215b4801c7d90f371fa43cd50018ba63ffe27786949ffb1a0434e87d71ff71fb43f54119823206327fcc6590d053fde2238449006d3fd627d84390991) (ReplayFast.packedGroup 6 0xc9490cc63d0d29485e0f68362a42b13a41ed84dca42716e4840895aa4231dbc280920f8f1e14ea906c925241713f426652098fc21a0a83ec43320fa1e0a903c7d90d05481627591f5830e137a8f5c13108e5479e22b838707f5475e22284dc8b7316e43c287b123ae479c8fa91eb12a9479e2dc87850f62479c4a351d7a3ae24cc2788828a3ff022404385b4a22f0ae488b48f58c6e1a522dcc8290b72475c49988f523fa200c04092030d5218dc8ff52038bfa17ec0f5854aa40317f406c41eb83d6077406c51ff8b72475c49991fd0d2a174443551e38fb63fe2486c12d08dd23d6042808909f2144c28b8925121a10e426845b9a3ae24cc8fe91ff124a475c49985130b72137447a92010d5123d68eb89330a2616e426e83db07a6184415592010d5916e68eb89330a26190435686a9055616e41ed83d30c2116e68eb89330a26190435485d5085e16e447a8089010e480c4aa85b50f5e1dc422b838723c60fc2901c63b226116e68eb89330a26111426e85b924031944333895707b625548ef91ea8b73475c4998513088a137432786ad0d520aac20b86110b721a528ffd1d7126647f404280892396133426788f509f210e448684ad0a9147f6042808909ca13b48fdc925239623d28fcc2bf06c947c612f85c0a3af478c042808923e225548eb86950c9e18f447a894723ca20a445887b320821e1c0c391cb1249475e042808923ae1ecc3c384e9124a472c8f4c8f509ea20a28ebd1f112aa475c04480870b6a17548f486aaa3ef05940ce51f1a3e2478c8fad1e90d2a18f443591f384be0c8a8f8c4f7105147be15f8628a3db081c13351eba3ca251a8f4c33d1161479e8f289550b9a21aa8f2c089010e47328f1c5d310d547862db91df8cfe1f6c3d751dd83a20d928edc6a50649475e4588671121a199c4ab86510c8602148eb892523b343cc8e9d1d30f05475e8208187105147560e88362a3a71f6c34151d1867a1aaa8e7c089010e17244a38955239b15542db51cb8866133a8e4d0c7001a08e28e3c08b01e603628e2c01d0441470e27484e2a3830dcc1da47a78f4e15fa8b3d16703a546fe1f08375203d3b9e02e8226836706bc0d981b11dcd44761d5911d00f946f6021806701be02543dd91bb8dea1b6239fc55f0b7d0cce376873f066546e627881a2a36f01041e083ab236b447403d51b3811a146428980d9004a06328d8c51d089613728d7c5d307f146b626b8118a35719c435551a9853a45f416451a781f2469602a9012a28706ac8a151a3836a0bac09c51a181c6011c04a50d18ace43428cfc4f3233b193c34a519b8116068287ac4f50d290df61bf837d0c951c5e17590f50e2e08da8ccc5fb0d51465e14e80fb06b60b128cac061208a089a8c9c4fb03a94646380817c9f8707ec88290a3046d3ede20284011f863edc2c683b6a31f100c372518d8ce2145c356518b80760f148c4c07b230f43dc04a51858b961712857c6f5215d460e2e491818bde170a897c29f225d45fe14890c6a2fb173c34a517b86aa0b5c19451798ba209fa8bbc33b01b145d616491738b9e401a813c1cd204d45c62af85c4a2df0dac1d4516d8be203628b5c10b029545a60ea9167812a1b6c3845165a17e0e6a8adc41d22b5409e1559026a2c71bcc36e51618b9217128afd107084d457620c83b4a2b71a9c8a651598c3216828abc4f308dd455609d91538e2e08f28a8c64d0d29453e02780f12025442e372910aa29b0aac30a470382761c0c0bf427784ee1a528a5c6d100f9452633886a8a28f1d8c21351318b961a52888c6a705560d52884c77d0c69435608481a721971b6437f817c8fdb02543f686dca1930dcc1cd50c389de07da85fc37906ee192a853d0a5216940d62028428a03319c428b86a88fdb1b4403c47e98f2a14ea3f3c0e1008a1f9a182c3050c860c323f3c083217d1f9604190c88fbb01a43f4444181be432a21fc43f08811f5603990348d87101c36146b580d61ad23e9c0e922211f4620190a68f9f0a2415a47c780d64352049c08301251ef607d90188f7706a489847b9835244223dac1a92185025e041809680fb019403e407980ca01e203dc06500f505f6042817c846f01a411b4259810e09620bfc08502fd0eae03583aa879b02241e643a980d60ea21d7c06b075d0eb603583ac847701a411d423d80d208f211cc069047104ee033813a827b019c09e413980ce04e21e5c08907950f3e04483ce812b020c04a4099810602623cec7dd0f9d1dee3ee877a8f2f1f743ce46b98faa1ae2379c7d50de51b963f286e48d671f94359475b8fca1ed23a1c7e50eb51cde3a187368f2b1e5c3ca47878f2e1e1a3bec7970ef91dd63cb87748eb31e5c3ac47b18f8e1ec23d4c7c70f511d5e3e387568f3f1f1c3cf46c18fda1b023d5c7ed0f551e963f687a48e831d043de476b8e821daa3c5c78b0f751c363dc870c8d6f1f9c35b47478fce1d1a31ac7d30c691f2e3e886348d831f2c31a40178d82005a35dc6bb002d1ae635c80168d6f1adc00b46b38d66005a8a1c0e500ca450a85ac10900ce42d28a0c1a72281438e03890e2842319ac1085059811e41623a2c08f0e8909060388240849301c4124424580e20912121c0710485091e038824684cf023c133446f8c9e11ba1dbc073076d052e037814a8157022c05544758c9e11d2238c64f08e1)) (q (ReplayFast.packedGroup 6 0x1b470c80cf017e093c1268f951e920b241399074861b4ca4333859b108a4c9c0148019073601b47da830d11a623cc4a2838f1c2609347a2430d805200641cd8231061a483a7dac07300da38541268f46861b15ec039807100de01b47da83a50d4e0c344424845805200641cd8073107e20ec41e8849108a0e941c78faea65701cc0368e15049e3e4a907c07100de231446088cd11a6234433084310462154c440830b059e1f34907532980e23dba993c019264b009c1135323a5d2483a990c6612212421a98fc07100de0d04182531d8ba641d288ac6d30ea20f0c88a47dd850e1f7235ac6b504714c6e16b8324a63307ec14a8238a297109c8a58766a62f106c1db5315818a030c3538616a62703ec1ad81f70a8a05d2988c6730d554c3e80380aa8dc30a14370530d80ce06dc376530b81e6064405551b18706192a59dc4e907a646c2381c1af02121c0a48ac9150cb2463419e834b16754c260fa854a922b195c32c865116b22454627851306961ab248ac6570cb22d641a58914a60b07ac97949158cae194432c865518ca2d6435686ab0a36146430585ff05ae130c48a891306464c1419253078f621e12982c0d9260e099c05085d326094c1e06c8031047e0634187830703d6027c0a791b8a60b46fc812530386220d8a980c06f00da07cc0b852ff80e2090c01680d8a5fb1f643cd856aa5f717d497cc66f0d5118c631882e4a5ef0e3c97ac5550ad54bce278854aa5e319cc1a086aca5df06fc93152ed89fa4bb4317862d0b62427434d52ed89fa492497252eb843a0b9439987350f3e1dd42b6862f08b14ba61c7922a88ab18bc22a8570a5cf1f04310495b8bb215544ad85b0a5cb13f426452e38aaa1e643d585b0a5c3174c054827ca5bf12ec41451718122023c8b84fbf855a187a7dacfb51c3e0f047df52dd9ebe3db42d68f74a5b708642b652d98f2e1f0a96bc4bd0d194b563bb84868b8f032c0648091011e18fc33486670b8d423e337908ea57713bc95d52d383e605ca968cffb0d394b16048808b005e006c2e592c4a30317248c052cf8c6a4b363ba8456a5971dd431a52c989ee0fda2e3c5c50b8e172430a52c78baa1a7295bc4e5256d4aee2e792baa58b0e6c1fc52c38116006c047802d255d4ab6045808f057e4ab2960c08b011a13d409681a0a56b022c04692b4a57f13b42568d1ca57b17a43c586eca577024404583f6a57315542b652b78122023428984e0a56b13c40f6819ea567006c0168220a56313e426545858b0a192a957c22704fd4ab62e8827ca55709fc954c01b005a089a8c0c091011e46023f1c65905e21b2634186c90fc54a9e27e84caa27302440469138a54b00ec8c452a383ca0d8a950c1e7033d4a7e3638458a53b19ac346529b8f3a1fc294cc5ef0c514a5e33584b70d194a56150820d04854a2614d9288a52718ac3178484a523084c10a864aa51f192c10a8328a51b3fd427d87810f1e14f2945c087050a1bb2944c20504854a1e2a28532a50b01a40fd86b2a45b03ec1ae82c49fdf0f84274922c8813022420486e49e633fbc29c8f30a507196c34e528181f649fe0df80d8a4fb03ec93dc1c101b149e620d83ba8fd71fac3eb52778aaa401224ec43309951136801868086ff113424e837f0c9549be037926ea3eb112c8fa52758aaa15c2939d26301b2023419452718c3e1b143ef51b5a36a0ea2870d0e1099549be03984a283ff07fc370c0950dc2095a936c7050dbe0252935c1af021205f2934d1070851499e07483ff217149961f78694a4c7023c15180d8a4c3172c2e0525f854e090292ec6b70d9d42e603390b8a4b70184113525980c200da92bc5610cee192a92ac2bd0ba61c7e050827c85630a14158871f04ad01fe06b80c500fe090a929c1c30222052a928c48f249f10641dd486b882621aa85dc1a9217604f2926c5b324970cb412a8322a4931e1c3fa87850f6217642d892478c561a6a166c31d22f50b1e16680c3058d491619b85e385ae0c8a285c50b0bc61a6a921c4f70152068a8eac32d23a94906918850124760cb43b783630f1e48fe0e8853ca47b154c2b6523b8862116291cc7a50f3148c62189230a46f140486d92358a7a48ce3ca87f4a463436c22c87710fe148be2768694a45b112c26f52138bb21a72906c32d21b547f62789150a3f70a8c1aa51e9888a11b24abc5c90d29249620e861491ab0c5c346486b86f60eda2dcc8d50b7224948f445b98b72255c326886b0d2a473e2e885a09a33193480e495b8ad625563cb87ae928f173434a4925810a02244a391cb1249251e4a3892589d224924a3c7830ee210cc22b838f128d24ce27e853c9053139c222846e90071f6484045b98b721f6490945b9928e1eb42dc91e512a916e63d6922d239e1e0404280890b7224cc8fe86950c76193c40191fa8b731eb491691cf241a1e042dc895b010a0224905892510d61a5404280871052097c0c38d18a41b1e042dc895b010a0224274920ca45b19f42ce522b8ede1e6c2b5862f08ad134628484d0a45310c43b78456a44f1114239522581520fea911c4e90152061c0d05221829219e4255521f8cf20c2290dc7b10b6d3476221846e916319e40a48308900713944018081010a020c458882910d6486c0c38d1d09be333c19d83390a22027406c521d84be0ca22dac5d90b69486e19684e5030e) (ReplayFast.packedGroup 6 0x108603680731c2a00f404a422580da01cc70a80711ed644149938f4680ef1a1c039806f00ee252c77940778bce1094343823512ce38b40b5842101a203340398e311d7a14b42618077002600140848e8109b23adc1e5875f0ec21b443718e6d012a392a03bc0731d0a06a40388e9900c60064013822f1c963f7c8828e6d1d2201dc112924310113f7e0d490f89ea31c340e94e6d80e201cc74c8019004e01e4882824f1d223a8471cc271044908be041803b012a1b7436c86d10df21b9403c822f027138c62f38273084a1a1c11a89671c5a1304229816b00e604044a58f2f035200f409186f30e16074a4a5c2350bce09cc211868712ce38b4260864f078a0344066852d09ce252a716c3c501a2033403988371fba388e29688291099376e34286c7208d259e2f380d1019a08d40b288370a5a108c3438073078a13a46cb827312971a5422fc5cf08be259c4a5855525fa1a122f3c477046a0f14343842500e601c403780290032009c2f38e0307363f744418ee91eee05ac0808f250f721bdc81b86db0da644143938f511f36376c1124e0381a201cc037806d0962110c41b8171105240c26edc271012e39b26dfc3ed0d2936b63fc86e4928b194c34d48d987b616fa2f3c235078a1a1c13985e6900b0bac14990ba8bcf01cc014801902ca3f741cd933f0cea168a11ac4230d0e01b40398e37100a01c46fc806f1b9e1084212827301a203340318e3502ca05ac6e08de9020206a446c8477098214b429984c3088a139c34b8473128a1af486386e70dde0ba4175875d0e82388c3538e390bce17a42ad8235264210ec35c83cb008638c41f38dac928b01c4039806d1bf20a541498e390d4e388a46cc06d00e601bc6e781a9020201c46fc80d1019a42e414a828d052638e47018e230d4e14c4261831f0e06376a402c06d00e632fc0448085100a38c46ed85cf09b22362484c5d324491a1e34382730b4d1a1e1df83c3084a09cc06880cd00da1a1c7158e131c5a24244a284b10a59251622284e702ca11ca484c06d077e01bc1e18dcd1c5613040b5816508ee379c44181a9020204ec37c870b1211242e1b783ca921301b40378dcd0352074a343c02900321a1c1cd48d9819a0094439d00703191a1e2e780d1019a193c343883711b223bc439852c91f301c40368dfd00c6391c9a28295257923be338933e91b3193c06880cd0a6221ce27386948d0f173c233919c88b702548b18122861b01b404180891b560f9c70b427384e60c34345845b097a01cc036802900321a1c70a839b265d1a1e036802900320f0c1df933c802b4cbc70a4007802a001c88e445f8b9e172c4ae445b91320c5c18684bd04e60c3422d802900320e6c32680d1019a01cc03684b708be166c46c88f912960e3c43985d30d2a13a42968e2d07863f7a22fc30d096e36fc08e845f11a22514484906511dd117e6df830d02be116c22f88d9106a216222fcdbf061a057c25b811d08b600a400c839b08be23e441a885c88bf0e3c22f87730eda1e7c3bb868711af154c2b546878d0e242a41ac2bf06cd1a1e2189087071e09cc06880cd00da15ac97b929312a60f0c829852d1c59116e014801904e60c346df839b023a01b434388cd11d224b425b838f120a10c422d87730eda1e7c3bb856b25260f0c7094687823a1a1c03980710846230446884b7118a48ec3b9879f22b220d410e856d0aa215542cc88d7248217fc46f50658862421c832923a9b7f36fc036806f02de07941398073005200641cd932f10254d0e4408231107536fe037806d1b7e05bc9a0c1e5102536fe0368029003236fc99ec39b1c2536fe139807300da0efc70a488380e6220c1e183c51d61220e039806d1b820efc6df48358b3620d241ec88310794cbe1e183c51f5d21360148019073520de039806d1c8a0f0c7f5430d84e64cf49978317062a0c3441b48359076108c426430d80e601c400c8027061a20d41e18f7d049a089c7ac4835819e02fc038806d0032009c6fe82271be6092c70682cb0b3620d2186c0cf017e01c40368019004e089c1868dfd1be6092c70682cb0b3618949a288d2861b01c400c8027044e0c3479d821d11a10c3606780bf049a093c7a0830d05954cf6139807300e201b400c80271c8a3e1c7f583c3107609341138f5ca6770c5434653358c4e1a528dbc2d126813d8e1b591b69e7319ac99f488b80e201b46fd8f3904a23d8a41ac21d111608c44a24273a66a0c5499e8273267620d2424c24b049a383241ac0711f0600640139343044e166c03688351eb6093471f4835906a3fcc424534580e601b4723857b1c693fce066807300de3bd47f482eb0af63f648888ff2a687033c05f807100da0b2c71f8f831f4a093c41b533181a20334039806f0a664cc429853418aa648f433190a0a67f01cc0378443094d220e479823111054cf61398ff0861b22042cd830ca6770c5c99a533989e644c299bc06d1c894cd6139932f1f954cce4858885046220fa998c44b094d4cbe06880cd0d1a4a74333853284e71a2c13980d1019a12dc2998fc68fd31a7c3f487f4a65b13ac0c3819ca6531dbc22f520f867a0d927dac4eb0d293cf6038806f06960b5c1874845849e093479e430d8462234a139c4bd096e1a2c7e380d1019a14b4326802900324ca41868273073601b470c80731f723ec41e0883a84e7))) (q (q (ReplayFast.packedGroup 6 0x373c0d480170a6e04040388df900c6075438586f30df2048c3dd843107120ba417684850ef21df43e687e104061a1440386b8890313bc8be445b80860e2e06f845a802f01b40398e151c6a1a2c03680731c66089470a806f1b9e38d40b58de91b8214e4201847b090203b408080711bf224f43ac804b0cfe1f5c10085a71002018c30c892d071610ac3b580169b8301cc0368e3508ee089408e80d1019a38dc13980770a5a130449e844509ce195c23983870eb319fc3ac83c6910701cc0368de71bd60efc6f4422f9c120efc705422b8c4e4042112c22f044a01cc036822b22c63852115c22b044a08bc0b28882927701bc0368dcd077e3742441c06d1106370a3dacdf7077e37ea22fc2eb0f6908be22f83c5045e24ec9a880731d7124ee22f83c5044a01cc3b0445f845e089411580731f5e0594758440d8fbe1a12117c3c3044a01cc3b0822b044a0f041e181651d6508969a7822b02ca117c1128dc1081a4d3c88e822b00de24ec73f81b7045e39344a5c3ed24c908be88e868b1c963a8c4a5869500e23a6c0378e7f019a018c01284f709d205ac0c68e87045e3a0a725c0dd007601c474d8db380c60a1c3f2493b80da370a35fc6bf0855117e6e083c3269e01b4115868b044a01bc6d9847f005200641cd845f1d5e119c88e917d127612b4489445f845600a400c839b08ce4d3c34583870846117c8ce4dc1a69e08ac112807326a63ae46e0853902d63a126e0c07300da3704750868b00de39f40db840301d2018c72586ef0ed610ac757c6190b4d3a8603880731d320a1c14982951d423abc75f83571b8f18946e34e4b80e6020c0448e4b07ce3ada9a9d34f26a30594115422f81ca08ba9a7c22b00e601b442684691b763aa41e18eaaa65319246e2c643095536e632b8682907f1b1c22b422f821208ba115c22509f201cc01393131b8a4d3c0ae883f045610ec7f48f2d0a7236e241fc4f9269e057427c926f00e201bc013932907863e0c77a8ee708fe3d6c126883ea69f05742a6534d81ce093c14386e521721b340028078a69701b466286949b8b01cc6e28ebb07863b026e2c06d1b894c4e03993131f760f0c7e253499b2a4cfe1e28d8aa67b189c6e3532989f249bc037806d1bda38fc6e9853908fe2412115c07300da38d2112c22509de08aa49bd17d202108ae99f933d0456089449b9328a68f44746c7532987864ca47e2533d8456089449b8073267a3eea862c28d21894d161268fc2a67f24dc112822b267a4c4a3f5c7eb21014cf6277932982ba153a989c06d1c354a4e2e886948fbb092c3ee52258bfe1aaa88ec02900323a06327839a9b8f033c05f82ca926f08ac11289371b8e01b474083bf02ca12ec4268e129d0324dc0368e81045541960c3931a9b8f24dc832822a926f08ac6e383c5070e24da6e3c225045601cc014801902ca12ec1cd932f1f61109679283c31e4d0896212822b00520064210822b044a10946e3806d223a458e70983bf1c31447611581650849371e01480190842371a718c24d1e91371e1e1893780e605943b044259c621092474c64f00e601c43ec879b1dfa166432585ff059e24dc3e6855512591096212806d11d244746e38e2b071e24b26e3c42504e624f447483871b8e1a1288ec225109a0f04818c3c31fc10896115807300da40c411290f99c6a42ee7ee83c51fd10896039806d02ca38549978224a0cb01cc03681651c2940c64268e31884a08ac09688209c070bac7ea4db99dce40c47ac443b80e601c47be422b884a08ac039806d1b823ae47548ebb0d1638c449e8801078a03a40388e9900c636e47018905087624b2718c22b00e63ae475d8db51105371e99487d88877195c33f87d90fae1e6c3bb9293090a15bc21d843d007e07ec92e9104845708ac2128dc71c61412e12788429c630f0c71880711d3640c612688429b8f08ac1e083c31d663b046dac4bb109908ae0368dc7045636d401480191b86220c701839a9b6b01bc0368db5096a05c2100c20304021b026dec67f0d821f5a6dac5451b8908ae0368dbb045636d40b58dc4845701b403781d102e208ac25d8dc31b732134441422b80de01b46d981a900e236e46e38ca9084a0344066807300c609cc40089050a6614b449e84c1074a11f424183a3088a139c49884730cde370c076867f0fb21e6c77e864b0b320b3c35387cd1b7a080c14982eb04553bf61c385510ad624b2212c06d0a6e01dc2128efd1b853f7e3a8874f206e431c005813a9dfb14dc2128efc8eb31d643f04efd80ee01b471f806d00ee3a060b28e189c5b1a544a5c6270b4d10962128e2d02ca252a220c0850881252e03b894b1d011c6614987189d0338b403b827300e2009c773884f1eb609347c14e6d89e63472716c0771c5a38c69938e929c5b01c474d824d04e6259e427894ba0961a12212c0771d5610940af80771f891096037806d02ee109413984c108d201cc03b87619f72179e1e08fb0884b01dc0148019096208941e0839b1f6108960398fb880ef01cc036802900321a1c03b8e15265e3eec1128ea9084311a41cd422580ee01cc343806d1c2a3eec7de806f1dbe01c47b58425084609cc066811d007a040411286cd0d9e1b5437a86db0de21cac8d18fa9084239942f3816f2626064477e8123035e114c09d84770981179e03980711ed63e4c99582870565) (ReplayFast.packedGroup 6 0x23e211bc1e7026f012400b830d044a04040368e3f080207fc1df8e2b01a2033405f806303ee0bb411b8137017642e4382847708fe4cdc9359023030e377a09bc0cd00da08940248101002e38fc20083bf1c5607fc1ac80bf03ee06dc09b8235120a41e442643598092005c0368e3f077e38ac1128101080207fc11b80cd017e07dc176830d00c61af40db823511510c36038806d1bfa033c14382951c1a4404723423780da33140718db1046e4992176c083010a36c40c88dde83ff01c40368dfd00c60d741ac8e0d1c4a0a1c07782eb036a1af418887fa8093005c112806f00da006401381ff1b96040470c83bf0802384c17681b708fe0c347038687008601246d58e391be11a1e03681ff044a386400b83bf1c261d8437b86f1109a01b40378dc31b950c36036806f1b9601c46fa828701de0c3485c42ed9bce07fc03680171c320efc709931300e237d4039806f1c3a15143438273127a0bb44448305065a1fac4a086a70d4a387c185857b0c8e166449842ed84e624f40368e1d00de372c0388df500e60bac1768e110fd619fc4a087d90d4e1a943cd8e1f0af624c477e85988ec3379c0ff806d002e38641df8e13262608940378dcb020201c46fa80732346384421d8e1d0a8a1a1c139893d0fd6250435386a51c3e15ec49885990c8e3bf4185879f11121f7c176867e8467010c04181010352201c06f86dd0db21be435c86e5046604e20ffc1ff01ce005c1e18f9503fe037400b83c300e61d846bd8e6707da4cd4039801707861d840ff80dd1cce35ec06780bf059209d46df41ff802e0f0c03881ff1ede44149938f4883ff07fc1128017078601bc77081010d9e1bc401e8dc6887706dc23f813a83ff005c1e185e6802f01cc00b843b03fe4cbc7dc41ff80e610ec00b80711ed600640138fb901d207fc3669105044e3d1a0ffc43b002e089403780731dbe04040ff87f91f7203a43fb85451f7a06dc2018df70a8e35dc6d68f9306b64cf434a4dad80e601c47b58063049e0a1c6d647f7802e10ec039822500de3b7c7dc80e900e23dac0318ddb1f7a06dc2018e031f261fdc14387271b5a1b32701c43b002e089403780731dbe04040ff87f91f7203a46ed8fbd036e100c6fb8d7706b64cf442684670d2937de03780731dbe01c47b58063060a3ea414982eb0ff61af26edc43b00e607fc0378edf1f7201c47b584f900ee376c6fb832d05d60c144444df780e63e4c7d4835b1151376e00b807308763ee427c807700e2412c7b547f9844a01bc21d806d023a05d221dc1ff002e01cc3fc8df71f4637dc6ed911d044a005c4a580e7007a01cc21d87270d9e1b6c04a8e729bef05ac0ff4ddb83fe005c039816b21751fe60398ddb0ff244749a44ddb819e08aa3fcc35d046e1a5238cc1b50e3108de06680bf09ee430a0ffc017044a01cc0ff87f91e3608dc6fb827500e634bc34a83ed1bb537de0398d2f019e02fc00c9175015508de039803d1caa037411b86dd012908de039806f1d8a040401e86f3046d376e79283c51e551fe611281ff002e01cc0378ec5020201c478887270d9e1bc401e82378246114c7958073005200641e2839b084907fe1128017007a01cc038806f03fe1fe405a81a903563b7c7678eef1db20f146e08727049e3ba477886cd0d9e1a2c85986f1109a114c0918011020a08dc3f184bb12791fe600b822500e601c40378ddb1ef63bbc7d08727049e0a1c7f487f91c4d376e00b822501ca00f4039807100de0f146e081d50e161b443798df70e4e3b3c6ed8f769bef01cc0378f9b1db2376e4268dc38202114c09147f780e601c49958f6a83ff379c0ff8225023a033c05f8dc306ae1fda6e0c5371b81370e11280171b860f140ff8df71c0604046ed4df780e601c421d8d571bed380e039806f1a1a3bc46fbc68b09ee38b26edc0e5007a01cc0d490ed03a60bac3858fd10de6371e09184531099370e0ff8017044a01cc038806f1f723dec77781011b860d5c70190ec9b87047406780bf0fef490c16241ff802e089408e807300de01b40b7817103fe1fdc7778f0324d606a407286ff0e0e074a3fbc017078a37a425d84b5097e206440d8ddb105907fe3fb8017044a03940668063004a06340ff8dc71b8637a429b8df7035a100c8554dc780e601c46ab8e349b870334012818d00e60a4c725831f06ae371c6e14e4b80e6360c71ac4e91c671a2c71641ff8fee01cc0388f7b03fe0a4c1468fd5063e3e2a0ffc06f00e63bbc0388f7b01ca00f400c80271c4e44147ab822104e209a473881ff1f15389e0d4810101ca00f403186cd0d9e1b4c37a86e50de21c343dc812303aa11dc229853709fe09cc2604e0989d20fda6fbc4bb096a12fc40c881b105a10c432b84850efa48226f4cdc11041379e112811d1b9f01bc036816e845b1be408087bb045a1ae26e6d0f70e4d370e14a828d1f190ba60398019004e089c6a1401780e601b41128e15002e0ba46f48dc31c6614dc036807300de373c0d4810102761be438580ed03a9370e036807300de373c1128e15002e0ba46f481a9020204ec37c870b1c6603b40ea8dc18a7201da496c043100f037c04a47798d2e0d52174c07300da05ac71a42038cf20c3a00bc06d00e638d40368073002e385425d84bf02d613bc0368073002e37a42a584f9109a389c112804b00da01cc71980ed00de)) (q (ReplayFast.packedGroup 6 0x5c4a582f8871701bc88e8d0a861b005c03b8db505f301bc49d83c107863baa11ac4f308e508ce31d8637095508b6365869a8457010c8b4413783f61f7203bc137045a0be41128017026e01240b5822b045a08cc03b80e30106100488e806d1c6621341868de3046a06dc3434235844a005c0248137045608b411984bb096208d41d74077845608b4038806d00ee36a41f6911d24c901de11681371b6a04dc11680770962213203bc017044a012409b822b045a08cc88e816b00da0e2c6d383ed075e01dc211847f22fa244a1d7c137045a01240b5822b002e1a2c260846100da03440668905127a0e9423f848308fa19fc4988def0a6619bc474438b844a005c0248137045608b41198dc1120a0e9423f848308fa09cc2608017044a012409b822b045a08cc6e08461126220040808063075e0e2c139893d0cfe01b41498287052a1fac70789410b1623a21d7c225002e012409b822b045a08cc6e080ed035210040b5811d1bd20754921870f05da1dac30c842a871703b40d483af03ad08ce88e816b00da00a400c839b08ce08cc9328dae84670064014839b08a60404038806d008608cc1c58de0846701b40318deb0086020c08081a901be08cc4034359898614b2119c6dd0db61be41ac813b01720e7c1194687808601b40388db31bc1150626c818c861b06a411582250202005c038806d00c6010c06f892d22d21b6c6e083591bf60a1c705422f80e601bc31d864f0c6e12ac260422d802e08ac186806d045a08bc1438137009205ac44180eb0352089408080630a821a1c1d781d28d0f01b404380850ffa38146ee831f06c90d6637b83590dcd150600b822b061a01b4116822f026e01240b58883044a04041df8dc1050e03ac0d4806d00c6075c38583af0df2021c04291a31c02376418f8e20884b095c391928a875f1c2c38386f90dca0d661d1813a845b04dc024868b045a169a129c04301be459a116c01700da08ac1128049026e1894129840f061a15ec30c868b02d6220c0d48101045a38a465e80ed1b8238b41ac84ef10010d6614a80cf019a01b403186bd0dde0b9c17587411c4217a41ab8778845b005c036822b044a012409b862504a6103c186857b0c321a2c0b58883055a04041df836b198638b41ac822d08fe10ec81c83ae845b005c1df822b026e01b47208541045a259c421435980da020c0448daf07d238ea116c225002e08ac031822d09ee20b2129ce43077e38ba116c2950af6103c080836b009608b43db85e921021f7c38d825303f61aec81b843b23461faa186c07100da1ed2176c0cf017e0b2211bc0830112397a115c01707860f04112803d026e01240b5823704560bb41ac80e5061a1094345868700f238b4993888a8d0f0f0c1e080711ef2040406880cd0d9a1bd43a1843b0f723e1423b839f07460f9c2968f8109860f2a212c3c1078608dc03184250d161a1c7168f9c8d0f0f041e1823724c910960d480e502021c9c12782870d9a1b4437a90b30f720e941d191c8861b4c9c080830d01ca0f0c06880cd00e2398472d824d220a1b3437a90b308761ee48d18e7708ee0e94735853326321a9c73c430d8d1603941e083c3046e00f4080830d084a01e436686cf0dea1bc43dc812308ee114c26044259c5a222a186c68b01ca0f041e18237007a0404031830d084a1c9c7168f3e884b039401e918687431b6c04a430d81060c321acc3c1078608dc01e810100e601c403184251e26499472b808301ba4c9c786830d83f60c34882839f24b90c360fd824d0106037488286cd0dea42cc942813b074202d411c42ed844a005c0248137045604dc17682f988ce2132176c01707860f0409b8049019a009434584f709d213cc0c684c11e0211dc381882d10321a14219883e845713bc25f84bb07820f0c11b822b1c5a00a400c839b1f3908de88e8d8c845712ec1e183c1045601c4127884d1ef108ae25d816b264e039c01e80790d9a42cc37a810100e221341e183c11ef23c9c7a982870f7207ec1d2823883ff11443254137844a04040248017023a01c4037806d026e0f041e1934703fe3e0c2778171260208ac7d280e70e4e093c14386cd0dea42cc9938f5b1f8607ec173823908763fcc7f8422b819e24da0ffc017009207fc11584f908fe49bc48b8317114108ae00b81ff026e08941e18049023a01bc036827302e222e40388f8306ba3e94127884e83ff089409b801707860f0408e8fe10456213403780730946034406681fe8457005c09b83c307823f84112811d01a20334115847f1c463fc2115c225026e005c1e1811d00de01b4482868502e21f840e887950a7d07fe41488ef0a6104de112811d00de01b40b88049002e08940368e3f077e1004715830d026e13bc11b822b05da06d40ff8e2485db040403680630d7a020c0448db107ce38f2115c06d198a033c07789371c1907fe02481ff05f23cf403680171c7e0efc715813709de089408e80d1019a06dc41b884d1052347429a41ff846e01b400b8e3f026e13bc0248225020210040ff80cf019a02fc3fd835503ce08ac34b8549236638348888ddf035e0bb211bc06d002e38fc09b84ef00920894080840103fe01c46fe80cf019a02fc17382eb1c4a0d5434b8549222208dc8d98ddf010a08ac0d782ed1c1908ae09b84ef0092033c115934a85db01b472380ef0c36) (q (ReplayFast.packedGroup 6 0xd241844c078bb2178460349d3941a388c4e94de19b6227aa64bc5d90bc2325a251c64d0cce1aa420b83e107020e0c71741cf845e09541e48e2d039e378427784a31c76271c4e689c30aaa16dc3d78df7139539363c38e4788664b92344c4330d124b9271dc255233219c471d44a381aa096c81f82550792391c2518e3b9c76271a725c457090a0efc29d44a3896e19ac34684a30942192408c832505ee0d52723c6672331378620b8e2d04aa0f248a8862904d60fec1c38e41138e26ec4e589cd0ca63782711c5551c464bda721c433239641bc22b4e4191ea466262bc50918ad38f619687ea9c6717841164dc5a4561f62344c65323a5073e1178e2d0d12073c13591bf04d20b041f08375070200a481f89c71376095404883c91c66371471dc9c1138615542db87b3137e26f43c38ff49c6727044e1897313720e3c10e8f551e1614e47a94e2f8cce37720e7c25d045e0f840108227039d3776325831b0d59371612d80d925de06f46e2832492cb0d3c6f441cf879208bc81f8e2d07c200a41c080210d1209744b2828107d2024412d80a101b2073c2a5869525de38ba0e7c2810142073c0e892ef037a0c9432184ab138226fc94689bc839f095471981cf0692377271cc4fd0fd538ce12a81c9263637764e389c30aaa16dc3d789cb23c626824b2d15107d23772344c22f07c200cc1ba8383070238b4190818d0182070c0dd8e3304d61a241fd86910c96271c32889cb138625cc2aa912c8d130f84019802102660e0c1c0864d0c961a244b24e33845e097471982811c6a0f823c6c77f0f1938d601082269c6708bc1f08033031a06ec18f817b1c5a09541e483e91bd2152c4e389c1137e27344e1920b0aaa486c3c24e2d84b60afc71083e1005200cc0108e2d1c660a0412e82269c670afc710809101420fa406c8695067638be31e83249c5b0c7c0c681bb06c9388620b8628845f38841174e2985464c123f6c7ed02ed389e15e82809c4b07949214e2392aa16da710c4e9030e402c26f457d874a15f2708c5d90459383e1c79046845f08bc7074c0b876a16623b0c7611815383e2748e0d89be382e31d86949c0b17647fe4e0380c20fea365c6cb21b538062da85d9121f1ec43f9869c845f243c1174df78fb64202487c3d307ae02446fb880f04ba062c274890e9bef13a46fb4dfb8f3a1eba6fbc1f30a9537be2ee92829bd706ec06c490f921e00dc050854b07f603ec03082809bd323d43564de786220c1241bc5550b6e20dc3d74de38ca640126f0d2070ede1eb422b8ddf8c5e16da6eec2270501369600b88c092cb404c0b746b58d5e1ab433786b492bb199c3564953821a04ca410c1bb03ed08be11784e907a60f5c048818b04ba1a54410890f006e19341fd806105020b042d34821a23a0fea117c4e907a60f5c04880a7014208bc410890f84b6062406c422f84d6062c18f80910d2a193431b86390d5a08bc6d28dd90c7218dc32684db04aa02441e4825b03120364037807100e612ac2cc890f12a61a143ec87ad0b6e15544e149538c9a20b2487c95312ba259448789610bba376e280822c9bb30a943094da5863e1ab41b2836103760c4412d825d0482184c06c80730b32167a117c31f0c520a946ec864d04ba062401b81f7045e36946cf4dd986ca06ec06c8dd3802e204a6d2cd330a7236926e8c4c11b9b0c646be4dc981d2452a6e3c0df22d1370e07580948457037c1154dc18d1e4aba6dac0e922291b8607086e08e2f0a4c38b46c381d21b0a3fdc0fb0ff508962e682249b67011404a4db18bb24bb26d7c29d250136b60e0928689a310e42684da981c6462a6d3c28f04ad1f4607687d08f9f03ac3e747c785221f1a604c03b012523e627588f88e47139c39146ef87fe1bba2a0c1c70a81301627b890892cf13bc962493d862e4b5a49dc1cd222124de27591f48f77019c3dd493181ba025a489c4af1e71244618b9296920b071c8d645bb8b76416247cc18709c123be0c388e989be192419448b9883a0a9406c48a98832123c8e0488b811224447fa89269113190c1914883855a0d92427c8690b9a2522426c1ed25e51c8e0c38722906720cc2e988689067174c2e5887123ca15543d78797107e20ca421c2d7060d20fe10e856c906f1e5c2b648298cde474240cc5d5100f0d0498848018536091a3fec031003a089a3fdc35d03ed09161028244800f039c00347f98c920c2a3fbd0a500f51fb68b581788d6b105c15285bd0c21001e00386b48fbb10740e686a70a611ede02e81328f6b03ec2a647798ec230242eb8c0e8ec317742ec8c048e8b03e4165460d807618323a0c49921211c8e22284de8e37038c20287e48e07192c85f86f18ac600da116c65304591bbe1b683ca8d0f163498b460f841a1d12306c0dd0fd90ebe2e5856507b216fa1c5c96f043a2652186c4f125250be630680d70c1d089612f827a80ef016c05540498caa154c97e8680802f01bc00b8077009208941e18ef4844b01bc0368dd2809301bc03680770092005c11282f902d6372217cc3c300de05ac763422580de01dc0248017044a01c4186803d07820f0c1c583af05f23b44727868b1c5a201c6e68eda85f313cc42682f8875f0ebc1f682f8875f0f041c5926505f10c36112807700de01b41d781d1061a04742338de91ba1119e27b81a2875f01b403b806f1956) (ReplayFast.packedGroup 6 0x1dd432e84310a02392a785c2d70cee0c2a407cf0b101e13a45ee84e922a2267278dc5550b3615b450787990f563ae2785c80f1e1613a45ee89989e1713a44078bdd09d23c2c5ee89949e17155434287d90f360e2c2b64f01a4e63ace04f8eb29dfb183c4214eeba4961a72774c6670d513b663cf92f491df13ac4774ec5870246c273fc0d7018a39fa75cc55b0bc216c2751c42f08b139fe1628e209cb7190c8204e57869619cc3564e438c920c92706c4eb17bb061c706480f89d2073c477871f839e203c13b8c9b0122390c1f4827d04fe0ae43fe871f17ba395c06a81c507c2411471a4e57831a45ea5eec323064e0b745ee82268e3f22241a7871f031a46643218328911322243564e43839e203c13b83c90d2a18f4194817b1376270c4df89b9071e390a6f4d219065109de15f827b04fa38841f4827707c218f401983291bbf0c8c0e2818c91d305ac185471fa22e395c38f480f8122073c1eb83d309d223a46ef81890316203c88b871f1bd209ec10483231caf0aac3144de9a22e00dc6f0c0a704f9377e27483d301221a5415f92550c7618f413d827d09be0c8c053818906724c9406c471fa22e1c7c06c4c41818231026d8c6690b31312e33a8598988b0b443f14c4381aa0d52620c18d018a00cc1f04c3f8a02312a5eec01d0042063406a83e097b313cc1cc91ea9663108c29f4a7d802e237a44cc01711b51ac600b8898894710cc77e445d97a23a1c5dd422f83ca0d920e7c1cf045e09541e48de914fa128c5ec845d0d622e6c72f8b9e8d6311745ec84a314fa09541e48e570d622e5c7628b3088bb2f642518a7d015213dc12a83c917ba11742db862b1d612f7672d91cd17552f662518a7d015209541e486a3109a2f6461f8c411cbe30c472d84f70b6e18ac317868117ba1f643f084230f021e5429f8f25099d310661f84f7188a30b427e8f270d0930fe6118e5f184d2f6605483c91bbe1a12251ca7d09ee128c5ec915117392f6627b83c90d4645444268c47188630946d88c2e89472f6453e82550792128c61f845d1e0216d48e68bc2987f2ec45d58bb50aaa16d43d78797107e295a251c2550792128c5d9845d0b6e15545e24bd994fa13dc12a83c90d4645444268bd90792079421980a909ee490c0cf811d02f6116483791ca97b332246468c750b6a17643d687c11bc22fd2172c2d105c929f661f8a7d17b22e6261ec1e725e52f665ec84331dfa30fa5eccc3f175e29f6351884d14fa30f46108c411856194c27e873b17b129f60548c8514f9326e0148ea2990b10cc7774a7d815231e464386530cfe1f6474d879b0c5e20fc53e4c3f89ee39fc6428c9b22a230fa64dc4f7193645445e74c9b886613dc1e49151194a21347748c9a990b13dc8a88c849cff128c3518bce9bd308bc0e780a909ee09541e48de91db23c0c7758e7f1e163c6c75c8b969e4f1f643f087810f2a482c29e8f2582f607440cf4eb984aa3ae278dc65301520f24786c4f71d6310cc7584f0b973e0f2422e8f018b6e15545e34e7f9e0613dc8a88bd5173a0f2422e91cd09ee45441e48f011cfe3242780c4331dd13bae7818e571dd63c04329825507922eac2aa91e09e07395c8f74f01a3de2ed2775c4f722a247bc5d94ed9845e073c72b84f7015237a476c8eeb23de2e62775c0a909ee0f242198eeb237e0f44602838708ae0e6c3b6805f0efe06840bd91ca9dd710cc7758efd81523bbe74d86849dd710cc27b91510792326c6528ee989fa4b943c187810ee21e3c29e845903a23b6e08e92429db3395c8f78bae9bbf1f6474d87ad1bbd3b4627b915088bb10cc05484f707921ebc3d987710f0e472c0bd81a1023a1174763c38718093b162aa865923c13afe0ec80d89d7315542db87af0f2e301475bc38725e9395e20b83e106ea30126f4cde91c82259418f8e571d67078c0cf4eb18d061f643b7878108b2472c08e817b03413a8e06883e09d430e0c1f046b186961ac274dc4f70fb21dbc8f34e87886613dc72387830ee2479a742ce4709fa3a0e3c387f50d3539fe0f3854a9cfb445c3144e7789de4542358c6730d6139563ba87a09bef19bc2cc49d19bee1fc241bc3090387070c088818c8d6b3fd4837923a8d470cf435a41cf93a2073c11783c90d46095473b8e7d106e27b472f89ee906f20dc72f8e54906f282c50d8a2f086616d43d7877108b20b8c41b4e7d945627ac12a8a2d1392286450486530aaa10cc2db87af0f661e743c382d1239626cc0bd8e79866e4c6a73bc9e9144e28a450b90810fb239c6915838f13b139ae3448a269cc341f47234e5f8b6a194c8ef46a38d4613bc34a86b50c6e0d3c354841707c2395c1ba80a1203d396e3d78ddd8fb61a12351c6b5067a26ec72d86b506960cf41e486a30d52194433889a1137a26fc4e182d10862155431a87871fea2702351c6b5069e105c35183e11cae0e041c183750142377434883fa9cb71ad419e89c69caf0f8401492629c9b0cb40bd832493a308bc0e789d09c771f0430e4e238d1637926f0c4230c39274e32d85dd0d352746326869509de128c12a83c91c76395c6f089d31c9a36c44e88e23140539367268a189caf27bc72aca1d1c46277a6f0c9e51bc2278a727c555107d39362aa85b70f6639345044e3b8946193434a84ef07c6284451489e9144a281c50b89d909fa108c1c78fe29c5f))))) (q (q (q (ReplayFast.packedGroup 6 0x44461928327011e422a880c4f91cb543b6046808f064d430e84580372177061472650a5818a14b277ec34b0ce63fc419181531df9424658190f315e9422e16e82df006d41f6046919aa0df022493350598d062cce32c8657166540261938325011e190c804504b81ae03141644e5b9cb63f0a80fc33d06c5404614c8266a017071c6525009867a418c1938ff3854a1aaa5a8c6570cb22d427f8c2d7069619cc735830e9fc714b47eac41d0d553f4619185bb0c953f0e19e86ac9db313d476c4f778ab6178492692828c5b18b419685b3099609547bb4faf83d20d927d4d2450cee183c7d04fa38a022e827d0c3370622210a7ced27121013e6e22184af08d93e2e20d83b4994b034c0e6906298cb0954652450b990a436c7c58c64884b176432f90811ffa1f643ef87d7065e0cc43d686c51ff616d42d8861f0c3a142c2ae80ef08493e360bd84ce9d0f19b416b83230c1e3a1a76cc4bd1db13e2e2ec85b10c561a727abc21d148123be7168f5711dd3e1675980d89ef707440ce4eb185ae0d2c1924b2385ae0d2c19148ef96462c2c57084f7158621bc758818711de0f4c26f90570c920c9419d92629d632b0c27b83c91d622c948a88f7b07d604740f284669f0319a427b8187126e23bc1eb83d309be183c6ec864518153ac65708aff0d122c9a591ceb116451c0e01b82dd0e053de692283371df92c8e7bc83e509e62c8c8a88b249ef313cc5918f7908da12f45924f798c822b0c49e8b249eaf1a8c5614f3f8ef61e0a591ce2d16162b0c3518b2315fd1a8e3518f3e9eab194c32c8b7c96472c8c59390e715a13c6e13392449e07015c0554ed9825a11d275cc5cf22a13ac63918998987f13f461f4e87862a210a51ec21d147939fe33b85630c9539de10e8a4498b3142427e8c589cd7183c1914e4d86520c9415182669c83087451f4e2d839e38a62e7919e994b0cb41934c558a1231525d9c6470645203e8968a308e3f19dc38142779c9a42220e7c1cf0e3e2b840e7871f101e09dc5cc471f9c521c7c0e78e2d1766166c6524e2d8b9e1c7c3269007039e26ea714c5cf1c521c7a652c3c915ce2b7c75c87af0f2e3292642c5e11d72427494148738c9a0b5c336864a8e3f1c7c0e7880f04ee2b9440785cf04ee073c642841707c200d40198e2d01a60ce41528323064e18f44394e2d84ce49147164c85901e173c13b8bb3039e18a415d8c851c5b2a8432c86810fb21e6c652cadd1c9e28da642d03f0792491473c82670c1e00c401a821507c203540c690070c6e166464242778b9e32947168276994b173c7814c9b88722b5a642cae7190a2b7a5e8c5d123dd1c7e5e881cf0e3e2ada5e8c1cf17a22e7c5ce86530aaa44b45294c858ca6477c75c4c41889a4bd25e8c1cf172d2f3e27889c69767203c38f8bce92cb0e3c97b92cd0f411dfe10e8a32839f203c0e7871f179e1dfc5e78c9b07c200d41ba8bb30bfa099c4c485cf200e13dc444863d12ca2ef49394bb387c200d45d94bcf867a1abc44484170bfa3de41f04bbd89ee422a5d9c5cf1936024435786a9069a0d3c321863701b2099c8038c4106511dfe2e78e7e8e3f173c4078c9b01222ecc5de89651c82445a0e7c5cf039d11761208598839f073c22e864d0e3e401c4cc471f9c5211760e7845d101e1c7c3bf884d13311dfe277854b1cfe321238fc80f039e11743bf8bd10e3e289c4268bce8e3f0f2432984ef0e3e02a47584bd1940e21345d7477f945221345e8445d839e203c22e83c9164e2bfc58586891649117640781cf177a1c7c15f845d190e128c652445d901e0f240e7877f015211745d7477f942239ac5034457871e115a0e7c1cf101e3a1c73b864d200e0f244ca899f0aaa0e2c78d856d0f321dfc4c84e87839e38a63268695176713dc38f41cf901e2ecc0e784ef0a96321406b80c51c4238a47aa89889c5307b41624c85993602441f091bf004203cc987930b015618f41948e290649073e0e7871f180a02a41ba827f188b01841cd4bc58bc2196c34d4bb3901e0f245d98bc5188a321458b8b0308663d5c2aa87850f0e1ec48e68255248a2ac4168865f0c6932161e486531d0e3b646428f809f070b446de4f818aaa3c368968a3c9db3194c566c6830fb21e6c97b8acc9d0f2bec3448b06990b10cc2aa86531c8e13f43c187850f0e1e743d887f5059e47349259088988b2c14596903f07922c64588899f201213dc34a863d0c6e31143c1879725ee2b52622d1cb1fea05ec57b8e79064a12ac559832d026a31125eaced90ee6115a5e2cbb3101e0f245648abb157a1a245634bb397660afc5dec71f039e4b825d9cbd5190a2ef440783c90e3e073c054827f04322f145d98e470f061e5c93a838f171d32166428653101e0f2438f81cf015209fc10c92770ca63c346384c858ca6203c1e4871f039e02a413f8e87043249dc5d54bd597aa203c38f80a9190a2ed27bdc3c915fe2c2c35a891115e13de601a82668eff1dfc7234f7782f60c9a7aac09109de3d5434a854b01ae0354710863d06b6418c191818d0062099a7abcb031c8e2c3a7aac3e1004213bc8df930901553d4e2778548901f173c4074f3f867a222279ec25524893ce616b9245066e19b4189860f060d291e10e8a469e57007c8714f278a021a6a792c5530caa4012725c2d10cc61b022bec55b0bc215f23bec7950efa) (ReplayFast.packedGroup 6 0x2b0c32b8f3f05c649da923cab7246a061c7588ab915862a7432b84310aaa3e0a91ac1cf158d402e2fd852c8547061c1515003a0064ae279fc6830fb21dbc91d845908662e82735c5fd20be32767d780d8963710e479f84ca839f073c58d8b068f7f4b443df4b1b839e2c2c58d891119392da616b8e6b10852c6e5b48c9d20163ce40e784f71d722c442aa8af915d62a9c58d8b0ca353197421c850921c21a7a85dc03121752c6e32e84390a122c6a8cdc6c10f324ae26fdc95d1f0a14b264bc0a508cd316e20c8ee896d32da449b84f904e6061c28e91e109d6148489d864d0896061c335850b09d644e4477c4eb030e0f5c4774b69830e15540e78c9d1e72402461b92fd085e1914324905722ce0c941948e4d065a0cec19c82550c1e009c06c83d311f213e420e84191b62325c6fd8ca516d2316c61a87ae993b073c55e4c97992e499464e4eb7843a28ea61ac2d10cca1e72388c17b0339073e0e789110e212c6e16893128e23073c79c8eb70e222c649478b1b187e2bec18b81e506ce0d8c14e832d0d3e1fbc3c08aed21e605ec27b8eb920ae0b2258dc1cf1e724a3c75b864d030e13ac97e8695085e19242228325065a0c5c0f28367033e067431383eb023a23e427c869f0fde1fd43b7879508b214ec61a842317ad2bce91a869e8e232c6c75b81cf1e72193427b8711164e13f418b81e506c60d9c19692c50fde1e0457890f302f6415c8d4471189ee3ae458d81cf1e72155438884fd23360c5c0f28363065a13f42aa8f3926362bcc55792470cba10e4168929aa637176486786a0a33708741708a43147228c432e919aa6274a6c92e53098bb21a6c867d0cf25711c463888b1b1d6e14ac0e79309148e0c5c1118f4ca61313ec57b52c5a1b641ec5ab5247a1b641ec5ac4b1b9d6e1c440e78aff16362c0461bc4f71d712c6e58d832d16570c5c9514b1b960a176489986a10fe61b1418b81e51f7e0d9a388c1cf1d6e061c97e842f0c8a19248b38329064a3934013833b065a183c12a818709d63ce482b8eb924c60f4c47c84f9204e10646d88b2b0e222bc45568c371636197416887ef1d67154c3e647118e2237ee652909d0d412cae5958b270aaa2c8455986630bae0b446fd8ca49d07491c2d9462d89fa15542ec86a10c5a1a6a642c17b0995073e64281cf20f24c4a642cc8502f613dc75c81cf1d662b147c08ab915762b0c32e90f30bb23a0a642cc85157d4a3e32e865f16a5321675b81cf0a561934759928f05ae19b48219291097a3212947c1cf1d6613dc75c92c5065a0c941678f81153a2ae45628abb1586197c94752c5839e3acc27b8eb9258944ce27e9132a58b2b145618f810aaa176435087ef0fe21eb4652825506520b3c54e8ab91576197c21c879ca51f15548cdd25d08724a6a7d1c12d097a11ba7c0c4fd1f453ace75b8ac8921f243c652c5550b65321655c877f157614247ae47118bc21c4261bd0db15e637bc57741cf89d6061c32681cf0cd644e449b844b09f2470c13983d70a1623be652908a8a174a3c72641cf89d6061c75b92fd0c821924222844f1c9a0ca400f860f0736073c8d6853323f6466c18a92c5061605540a8819c839f061c75b92fd0c92393422284eb1d660c94196832904aa009c21784e10792073c7c083d325de067408e88ef0a1613ac0c384e1023a0f248e687af0ee2116455b450b986e11643b9876d0f623fec2858ac8986f30dc6428c32a58b1924320933b03b1329609580a503410766275818722ce47ec0ec8ca525894bf60c391c3240a0f4c8d68532a58b1384957c3eb033d3ade962864d200e173c56292fd157e2b0c55a931308464abc75b52fd8c9a401c27b818726120a8c32492fd23864814193809107d613e4292834d033e09cc0f180d8a6272b0c9898ab6a5b34b6431052af8f421e6c3ca87c1255d4c5e2119322a6272aec55a930b157d4c3e9748e3aa5fb0b7418d92fca6170e3c2198bd48aff08c42bf4f85a0e610744ae42a389ee4c248b38e4d06520c9401382a3069e3e12984c52307a6138279fcf3f090d4c1e20a852c9d8b105c76283e0a607472c98385b0a60300d42284eb79d6e3b62962d009030e4b12948ce4d065200c401a84512521395672a8572a5fb41cc1528266a55f1874957853aa5db031429952e5965a48c457a52cd8cae4762962c91120154abe2ea84f91dd14a9e06b82a5250d4a360c0928b883a14b2943d1ab0a5a1aba3e4c7c90a754a0633786aaa4eb17647ce5271870e0fc2908d211208d1f263ca87c8a4d7016c0d051fb865247ec19251f782d647da933c34b1d0d49962eb8c98a4bb176432f869aa0130cf4804524d86aa418a90dc5d50d51482e0a48ff0a41307f435c872104ad47d618888b0a3df0cdc981510189f21aee3388fc28993132488084ce82fb05f438286baa3d70c448f542038292080a8f5c3372545479e922860f0ce63e828f1c433254d478628f8936a3bf0b7419151c9864a0c9c01182dd229546ce8a7816ea363436c83d8b5aa35b031c652519b87a60fc28c5c4150a65461e2958fca804702340119110a2eb422c1915169804e085c13080d8a297452c8615167811a00b4726500b8cce0cf47e19073083a14b4063900aa2c7105420b8ee8a20305ec880478d8ab6175c2d944cd8a761e34266514b819e099a88ec32306ca445614c80f50591)) (q (ReplayFast.packedGroup 6 0x2bdc7148aae95ef3e0c21c8a3890eb2bdc21c88749b7b38cc5824b2d8e46190c558864910ca2d443ce855505ae21e4329912d146228e45968a3690f321e45734aeb886636f2558cab10f3a155439182d721362aea558c72320d211ce324818709d6138c09684728f3b1e7483c87848f3b1e1427a85550e460b5c1678649039e48d44328ab115ea2c0c33284390f3a1e0c575909096a30cf48048fc3251a1aaa575c17b025a4392432c18720124bf2239c4f508e60f9c0d047238e462c2c89985552202193c780872310ca110c84e8a3d1bc62c42432d1330aaa1c8c8808f011f522d4492291e704aa183c7d086510cee2bac57c8b11161214242f088650d352d462aa8b511e1944ce391931a8de319d432585618ac21bc2880c723161615543c287232202194c7865101887e1c8c5884fa9a0863ea286fc18706493dee28482769e031c8c55e4b1f872e11ca578d0df090d1c8e3918b1f1e022bc427e86530d0609dc317912d14812bc67808723163e3dec3278af108862b0c84e8b2695e32b0c59389d115e13c063918b1f0aaa3c04329912d2266440483c8a3708663e0c51883370cf24a3a899c5550ca644b488081e5147210e47c191ef1461447613b8682a2031554329912d14653c067bd90791ef613d43278723163e04b488081e5033a068c0bd8f01259a2bda780c1e522e63c02880c55521362b24758817b259a2ae284dcab908723e0c54e5057886609de3ec87d70f023fec13b84ca93a3195c4e84f01867a4472285c46f031e142a4e8c9d120812bf612a87ad194927460bd91d890bb1fac196832502f62172391c9d120f21c8a206c40d0ad91c8e39189d120862bfc58f872313a23dec329904315f92d3e077909a93a32c7c4e88fa9169e38ce57f865315f92d3e58f89d11f522d3c6438c530aaa195c8968a7e969f2c7c39189d11f52479c5a78aff15fb15548968a3a93a31c8c58f8f7b13a23c04922860f1f4219dc57f91331c662bf2780caff0aaa2b645528ae9165b10c47c149d1963e3dec0c38325087e4bf4196842f165a2bc44e890da965b061c73c86530aaa3e0c4074723965a1c8c55d8187126e13ac1928e4d0a4214741a380271e012cb65968abb163e061c192832d0ca61b2c55c4e7fa4ae39fc8615003a5aa1f5a391c7230d2e415c8018abaa0af1c8c34b90571575400e0c39003126d415e0c384eb25fa0c948fd863b235a06fc270819f07d61a52391cf7b165a1c8c55d4b2d9ef63ea455d47238e46061c8f09002963f1e1483c90570986073c91a910123ce491473c860f02f63e8433b8b2d09fa2c7c3c39090963f1fd45928bc5163d440682b81cf2202482c27e8325065a46c43f88b2515622bd42aa843923a5440691a9057039e4404905c17b15ea130c21c9264a20341045965057839e48d482b90431605427619e86711fa246aa821d167030e410c72683290c1e427282bc785039e2c0c7d4c1871f51400e29091fa9f530c9432784450e464bf4352850a969f195c32c8b4e9ef71e1421f8b27148e400a43ccb05086621d67c18ab28f0b20fc0e78b0f039e491c21f9235165a2c942aa87850c9218f416b8ab110ea2c0c21991d30f061ebc3f8862d10f121d60e78b250aaa2cb40c392fd240a13e48d6851d10ea0c9c12a8a4510f345cc594487590f221d419c905701b11e160e78b25165a3dec581843309fa44040bd91e30f061e143c387b10fea3ddc58f91d31f522ac28e9c2d10cbe1e72880ce79064a2ac419682d10cbe4a6c83d4f7b839e21e40c384eb064a0ca48218e4d065a183c7bd909d830e0ca410a8325067624dc28e905722d13dee59692e515ea04747bd9236a0d313ac0c3843f0c920b5c97e920509c644e42908f3fa49a39ae06788ee9bbb173c1fd4a458bb24974432d09d0b6510fe21f8b0710ca10fc522900902f6061c6ee8f3f15f62aa432c91d91cd644045764f3fa3ce2912735c85d15f5377621f8adc948b10fc55f4865887e20fe0e78b16887f3cfc33891e1087e20fc4328a4520123f0c0bd84f924162c2c57c8aa70aaa10cc32c82d120d1291621f8abc90cb10fc56d483fa63610fe79f91e10ce210fc41f8a4523a640247e1920b235602340bd818109f2149c432849d893a37743c148658baa2bfc4328aa50aaa39ac32c8b01225a1a0c3ec87df24ee1eb4362821b194a187430f92c581de0ac28e9d20b10bd291619e834b10bf2b0c55d8a9d0aaa10cc7c1483f9e7e10fc0e78ac7164a15548f08b030ce240247e1817b09f212743c18797107e2912206c79f081921768e9849c887f3cfc8f08671248e2adc804833d1f8602340bd81810d5613e4293920b15422b8442f885d10b62b6432c85551cd62b8c39d8681188240143ec804d043610fc9895003a0061a12879c0ef0c360a2c84c4f3fa1e62bac79f91e721e64b1498d8431154e3e0c2aa8b0aa637073c58752c595b643ce79f91e72012061c87992c526362bc42aa8ae908662a8c7c1c6591f054c6e804818702f6195c8ec8aff0862195c2aa8f8315494c4e3c087ad0f9a132c16784f906461abc968c2550baa16ca962d0f31e7e479c804818702f6073c57a843124cb49942aa8b24a4cb42449328ab0a1e73cfc8f39009030e05ec879528f86222da2879cad715c2155456c8aa1087243cc932cc350f05491e0e78ae49e7f491c55b92351572) (ReplayFast.packedGroup 6 0x1412151c029030e0a8c192832d158a2b0c7028ac883b32ed45d78bb10bb23ff4840832d0fb22bf41914029805218f48b9802910da0b5c0ec8ac715ca2c9408f850f10ca219c42e41d985ae190c31e82cf0c92047c2788ac703da1a5457281d910f62c9408f81ed09e215543e187a7160610fc36086350eda1e1c22c811d033a05ec958884c90f7061c95784e283b3047c95a81ed09e221bc804833d1f86146c28c83650d560d8c27c85d5053e07644b080d910eb153c04f8165237107660bd8555160610fc98184cb07921e0c3b881d921dd145616b8649023e13c40c3920509c614540488f3e90db047c32185bb1586047c32185bb023e2adc436885490df144c902486d89e24544324818709c60fac9504865867a4632287c50f126d20fe875842a805300a441f8865158d219e219896515a5219608f81ed09e2449242ecc8d191221745b048638f3638ea42ec84d09f249745fa87ef0f364bda42acabb26162ad241fc11f09661b2e27881e70a9d07661c3838f11b605f2014c029023e13c40ec8ac703da16ac36585cf0a9620fc29a80d7082a107420c83f107ee173c8b9863720aa02941cd85a3006a3c6c22e483f830246b2365cb25158e1f0c41f8af50cba1b2c2ec8b28907f16ac58148038cba2bc434d47c398de311c218896518291e762e7811f030e1e740138e4c8f4f197432f8b5a8f3b13c40c38bdd064a0ca482d85110a2a498a0ecc1d9023e1e160f6872389e21a2625f854e83b32b0c08f84f11d720764562868908662594391865115aa17643658aca8e471a24219896509861934948817b0e4617642d78b828e4710cc4b28ad48d13047c2788eb917361a243288ae70bb22b5c365c5090b5e1a6c0bd87ef15fa0ca2344c4c30c9a4a440bd8b9f0bb22b5c2d7c65d0a1210e4870869a83b3047c2788eb903b216ac79c85af15fd18b606285348b7712fc46a45af8aaa2a9456c8b0515d22c0432f85d9086230d43d787f11dd632922d5c187064a0ce419d856283b3076474383470692158c55d41d9823e13c48a881d91575158e8b3811f030e393482d802701b20f4c28888f88ab30d3c0c083248aaf0d342fe86aa8a0b047c2788ff106963bf45b4815b0a9d0e4628c86ae870713c490186a88053047c8b384f100520e0c0f69009067a0d8c1b2818106460a641338027109a153c28c80d9013e059423343838cce2b1a014c2a3023e42ec8b385570ab22b1c42a811f09e23ae4326926722ce42ec15192910052192c2a8818107220d342d58ac5070614142b48ac303f2158a2d5c4331935158e54e8ac115720b443328c350bae1e9c3d787c30c3a329430f8231258915661518aba8aaf07b4804833d1f860d940c083230d56146430782990b76099c01a820722d211441f0809f07221a3c8124505823e06042b190c3014a141428c81eb1d42119c02f817c8a0b1aa4979860903d510fe219843918310e0e85f838302f90e467e886aa805306043208451005242fc1c0817d039f0d347f9832282fb13c41f98191013e4bcc28c80d8823f047c583811f1626073c83c8391059e05f408f843f1632141457d8add09fa10cc2ab4505823e05f421f83911632073c49b84f909d644e432986830c9213ac0c384e30fae3fec34f832d1cd6418a0e7c1cf0722190c167864902fa047c4328b5115f62c645768653187e1a0c21c87d90fae1e043d687cd1ff614147fa45578ca61a0c34487d90fae1eb43e68ffb0a0b16bc2d58e8288e7477429e4391872241e41c881cf1f5205f408f8afb15da195c4e884fb0872447458c4391839e0e44821843f02fa047c58c8afb09fa194c42e8adc8723047c1c8817d087e2c6461f8afb0ca61a0c56e8aed086209da1c8c11f02fa10fc0c38325065a2c6432986cb15d9073e08f8abe82fb20fc08fc11f16160e440e78473023e1c8c16b817d10ce2a9c57c8b11084a38a458644258aaa3e0c70884c5084905f61c8817d039d0e4628284730e46190c1c8811f1579141608f818720122af20e7c1cf023e2c3a239c785087e047c39182d7059e11cc2aa8adb154e2be45888659100511ce27587230c92061c27183c9087e481427c8785023e2c4457b908082fb047c39182d70c92061c275920509c613e41e48aa7165a2c4208fc7230a0a047c0be847305ae155c7aa8aff164e21c44368aad09fa1a0c3eb87e11ff61e544a290890a7a14ec197833101da101485645578e46141408f84730c862b0c1c8d07916a105f628281cf1649047e39182d70f0a141421f8f550c5a2bfc593887110da2b84556843309fa3e0c34185570ab21f643eb876f0f023fec877845923c642241c8811f02f918b63918505087e192427592fd227219240c384eb09c621bc477417d836205f2282c87520f21412283d12d146d141621f887b0f3a155439182d70c7a21e463285550ca644b47c18505146e10cc8b98b008a0b194c34187d90f5a47943eb8ffb0fbe1b143c085d91c2218b47028f9d0c3a14142838863065e2d3a401c4330f9a200a43dc4eb0e4621d449b84f92272478443d879c9b7b417c1b3487b85ae21ec632c5551566194c407487b830e13ac32484e3079219643418af710f623ba596cff915ef1f643eb87ad1ff6473463290889563101414880ba90eb1e7439182d70c861924558886516a22cb46de855510ea194c27e8e11225a))) (q (q (ReplayFast.packedGroup 6 0x190c466806f00da009400c8e33000a256482487eb03a20cb40b890df0265001600b8e3b0cf211dc9a180049c7749bc0e884f90ca24122719c66b11310016038806f00da3b4c6fe8f1501ca06a40e9870b0da21be403d80050275230633588c11131389e27e9056918319e400b88810ca21a0c3ec80170cea0b447138dd31c6638ec46084331d66234271dc017119138ce24889369c4f005c4694e118ce201cc037844b0a3e12aa702c07300e23dac23f8f729bab10c48464dc385ae47ca6dacca5043236ce12a827a99370ab41b04c8998ea097c5d94c758b9a47c2466c01711993196368807a98b3173c8df4c518b2e21b2623c0431b8530d62008db495c71724571474181521d020c7c4eb031d306627a8fa2982f03846d94bdd89ce47a25ecc66d062a2d42402c06910091af603386bc979f0ffc7db43f580ce3f7a1f9c3f50d260fca5cfc1a912292e6e1e2804100f52dee6da83c3206e1ee4009800523692da6029907e96c3141408f4b5f857a0adc06c4b0389ca2c0a5adc33d06ca0af48044b2d8cce1aa4155895c964f19bc30586aa96272c4c593901916ae2d6c2a784bb097e2d245bd8b430cae2cb25adc4f113612d4625f868c964f2c4c5938b7b0cce16ec25f8bcf0a9d2c9e5898b27169f13bc2a74b27964e46345ab865709762d245a18b2da40e2c4c3b784ef0a96144c5af90ef071e2db2594c51b0a952c9e58986a7164b13bc2a54b1383e62ce2588c6ab054a073c193811703192c3e2fd9200961b0d84585c29f24f92c161a2834301b107d60fa83649607144c2a54afd89fa41ea57bc09d1c4d2bd606180c50c252bc606980d50c250fe6045809107f12bae046809109c5236e46d84a495d3050c1854023811a023c06380c922f6008a380c7010d9d217e62c885f18e92b9e01b8185222109de27e827695cb06fc8fd42998be60a643144ae38bda1702570c6991e852b5e046808f06512506048894095ab07341924acd817a03241624aa5a276138251bc0d7146d0a6614c829f0b812a8606990a8946f031416249d1806247124b0c24f1f4d25061ba803692570a5c34c853d0a7606ac07681d30e161c1c38686f91256019c09d800b0dc924ae7798db51ba92456080813a92270afc14048f99c420f82167c6490c8e0b3a316c0c10c5923be153824291b710641db4883861e0c6242dc0f510b521ee7d68fcb0d323f320c1c18309bd21162bd8f628f4f1e9c6f888451e6d216e42d862890bb21747e348758916124481742d985b221d243cc1cb02ed216e06180c50c2d1e9e42d87a690eb0b6c01b486f802e20ea436c2a90485219e034934c90bf1404628485d9f921a647d5485b84a2092c6fa4855928224ac27d891a825313d47fb8037025211ba407c0a925911f0e91084c08f4f3d844228e068f3b17348a841e383c63afa3a0c4f7235d18d604e819e8b63027413e45ab867245da287c181064d142e2e6850589e21a521e8c09d057a09f210ac5d920a105f681291bf07a240aa014c17d0052085408f838589e241aa0bec17d00520e1408f84f10a0a11d41c386850fb21e6c97a8f570ae514160968028870b00a410ac4bb023d077612a850e831f061c271417d8052193c8b98ac70052047c278817d0c923e8a0bec11f09e205f41c28029031e153c08f84f103ba3a1c1a383490ac619b434682f50c9e085429a841d0a1619142d087411b61085624e811e83bb047c32792bf0886244c09885050b41063e08f84f102fa0e1401481dd042a063c95f4215823e05f41c281dd093a061c0c0853501ae107420c83550646183c13382151b621682287c3c90b6d141e06180c106a914168b38e7e83bb047c8fd91ad03ba4bca21fc64f22e50e160be811f09e200a421f83850c9211bc2368bd9072e47240c7c18f0a9d0e1608f84f122ce0c8c1c28261054a1aac320846d17b20e5c8a543858f3a0e1224ec4f10a9110fe08f84f1005205f421f8649121910fe1a6811f22ce0e14212c01710b10e1627885490a9e14640f542cf870a422a151c373077107662aa85b082fb047c01484b9158d00a60ec8635054600a40be8ae11eaa19fc3ec922b071e2b420bec02905462b840ec900902f6061c0be86431f8613e424e8afe82fb047c0f6833d06ca40240c3818106460a64133801f004e00d495a884d20560e6c0be42a3854618f48b9811f09e20764151863d0d2a0b5c32182cf0c9215540f6802910f614142128879087e194c57545058aaa219419e83650d560ab42ea86850fb21f7c362861f122a1f342828c230872305a282c4330862313a151c55503b200a42d5850f0a0a18d443c86530a0e2b34407811f09e20a8c7fc45078ca61554283479d804e099a287c1d90b56155408f81ed0052143c31a8425087e10cc7c18965153d10962aa8ad915c6216c550842510f118d608f851583da47ba287c11f03b24ad40f6802909e2156419e832306ca0d8c12a860f0532099c3428215040e1f643d68ca50baa1abc28c887522d1141608f92b503da156419e832306ca0aec133884d004e41c221fcb01160a381493a832d1105076655b81d905ae1924014811f10be21bc28a41d983b22b0a151c5cf08661f6413b876f09f243bc716927083b3076455b879d10a90766151843f0052076455b843315862b24329908124ee0b8c94f443f80520a8c55b885f0ce6) (ReplayFast.packedGroup 6 0x1446288854890630ab4310482d89f614f2413c3ff085108a6030822890374a6c34f481389d64542406c5cb22a11fde2ec886325711f8e1968c9a8f6338842f885be8e7b1ea43f9472d8aaa1e7c3d88db50ad91c060308940800f0a1c00346e984c6096c08f46c98b9e174c16346a581de448a33dc0650dd119e607782b308521dac3964579807a040c072817f0e0201ea244c0f70a9d121e203836f075111e62de8dd888e70c4498f445f8bde17021b8c423261d0cd625e901a819f3dc41758fac809311cc00280cf09fe0dc4466804908f2005c280822d0baa117a024c473000a012406784ff06e203440668533119a05940b584870a0239fc19a448786e211e644b831111790cd600b807100de01b4280822d066a3b5478b8dff08f23a7219ac07300de15ec19a8f2f1de63af423cc0e50f7600f43fb4473800a033c27f88cd1b721f5c7fd80170cae0344066853300e601bc1688a7d0a02436c11685d508be11cc175857b1de511ce039807100de3dfc76a857708fa1b0222fc65700e601c441d88d30b32154489688d086e323346dc87d71ff6005c06880cd0a660dc422f88de86e30dc4466807108e63e8444b44739b721f5c7fd801700e201bc86d832d060a22021b8c0d1019a14cc1b8887d119a36e43eb8ffb117a117e03885010912436a1b8c07100de0482100c55f18e9033e067889882430b5c18540cf919a23041394049809203440668533119a01cc038806f14fa033c32990810fae3fec090850121b63fac7c38ef71d8611cc149847d1cd604040da81390402454a090c04900de01b40b888a103ca206a067c8cd14fa033c28082731131033e002867b122d012602485790092246c08e8005119a01bc0368025003223fc099923b0eea1dbc3f0878f019e05dc0e881210a79033e48d80d1019a14cc0678db912d609cc46a831510aa0d549028221830e390a024c11d01a2033429988cd00e201bc00c802706e20124280933704e63e1c77b8fcb02ba005c79a80e508f211cc149845f268a3e9c7ae822104e2302473d44798a021fac91888fa8093009400c83710266233408e80d1019a14cc00288e1090e19e423c80490cf7235445044798ca61a0c3ec84790ede3a8a33cc0d1019a14cc037806d04e6245c450867b03ca22141888176890f233406880cd0a6601cc037806d10aa240c1398433122e3fac22c86531cc21db43b784071ff61e3c34f892b12890dc62438370891337e47b94487890e215406880cd0a6612241398678891319740388f8700de3bdc0398feb08fa38ec0668025025a063478381af021242d48c886f6890f03440668533090e12241398445000a1a942c1882c8d4b1974039807100de3fac7c38ef708fa38ec038844500de160c40682d71c7a0c3a244c44508f1121e22280d1019a14cc466850108f110f63218641030e476c90241b389d6061c8fb412180e601bc7dd847f1dc502fe080843d090d00163588489000a02fc09081b312b119ee0368e4500e23e1c2398fcb0fd63f6c1ab896110a506ce27f80d1019a14cc466867d0ca201c4037806d14fa005c341822d0fd623243ec87d70fc20a5c1968439259a1e043bb879505da06cc7fa8487090a14ec33d88810aea0bac3618dfe8b0713d44864579825a20c2244c0d1000a033405f8533002e1904902881288e701c40378f8705d63bda176c07100de379a05fc0050c6e190c06880cd017e14b4176904109a61a52176c0bf0d4a233432889590d061f843ca81210a7a07441b284730b9a17241764473919a190c06780270646099c1368472866b01cc0368e370af6392205fc66f0242256432888cd067a2224357833d01a2033c05f86830fc21e5429e81d106ca44bc312825f0c2104864668959000a0cd424484ff0cde13ec27c8121124619bc3209205104d048632886730d061f7c3d487d908fe13ec0db84f90242005c464833d0d5e1754339866f0ca215e4273883d0b0515e631b86411d0d04863b7923b0242190475088868243005c320807300e215e4364823102423df2364c809240a21022bcc11d00de01b4702816f0462079440444ff802e2312244c00509122334002850110aa13e43208578866b13e446680050c820cd442a84ff0a0215e6902883089ff001419a848990aa13e43208479a40a206a1b8c12d10350cd64ac80050ca219bc3398335110a0b4499986c905e50cd6339866f0d2e13e446689590ca2140c27d84ff08f2223c49182d11b721f8c3eb873905e60cd42188e9911e50cd61498777002e1224360837107561d4439e833488f3233427d895909f2194423c86830fae1ce43bb84891d660b4417985791f053ace33988870ce61904750d205101911e646684fb0ce619bc27c807300e201bc21884791d9e3a8474c883c9d4301cc03780711d9e19cc443823110813a6631b864109ce3a1e26e86950d47173c3514e838862121273fc5d5045939ae2bd822c9c771fac17590031b7137e603782eb1dc90486039806d00e237e40b2816b1d323c440908e3381ca074c869807a90ab233442a850109fa240a460c0171181256600288cd002e226413986671183231428088de8cf304b4416404992d6140448b40059c6619d400b88d3000a19040248679096211b233cc01709ea204a024c387002e0124468400581a219c406688c124de14c427c86750ca2)) (q (ReplayFast.packedGroup 6 0x5060208d251a6243a41e28cd1028246820e2c2c10ba2445c88c808b2555050663286dc816b1ff405a814102ca352437e8141016a05740e280e901ca34c20e2c2bf0c9a050418c82e7016a0594086810b0dfa348c6e68d11214e23420a0c6fd028203a46bd4141816a042c68386fd028200940159117038a34ac1fe807501fe00cc00e864d0c9e18640bb8d7b073635d422e83c50d9a1b5c37a876b0f7210b423b8537098107160af8d7c8283035405a810b021a346c3fe8d3d0dfa00c415c8141039a35fc2f481c51ae917a6019801d1d01071637e802500560ae401880b502161ff469e810d1a3605046d78d2b01ca341c07f845d038a1b4a22ecb9b1af507160d790370e0a1c3409d919302fd050668386370c7a0c246b982411aa609340fd8716816b0ae401880b50c7a18ec0a0811b038a18dc15f864d0dfa01d40dd816f06320c3c12181c71fe21a44327854b0b2a1f0a05acff10ffa02d40ad8d3d05c633ba05ac7fd0dfa3fc4012802b222e4054019801d0c3202d46a383fd0c9e0e6c6a083c524d22e6a05ac63d0c76046c07f86fd1fe20ae4012802b222e4054019801d0062193c2e8905107360ff432686250b463bdc05a86cd11a244145cd83c31aaa16546c540b58c9a168c2ba83fd0d221bd43ad8d891b2202d420983f0816b15d431c86370c3211741738139016a06dc0da85e90fd6418c1e1933ea0c71934600821d14c136462ba8d911abe3d8c2ca8d9a9b1342cc37a824d23464c648628d89063e35a277bc5751a26342c77b8b9b0b2a1b3468190b3049a4c62828c6fd1fe200940159117202a00cc00e8d0f20a21b341fe80650c9a193c1cd8d8d0c4a168c6d185751ec6365420984190b2a36746d08d59036e0a5420450518dfa00cc00e864d0c9e23448828d590736168c2ca8d8d20870f046ca501581d20394698816b1af53fc637e80750ffa03fc15f8d49007e2084173814302ea34444748139206e1b4c6e6807b01d2367a6e6c6fd00660074327839b1b1e0f146cf48e985ce02d405781b5268a361c17a8d5a904319346e646fd803a0b048098cc3003a00cc327839b1fe21bf415f82c1197a189466484052006050c65582e701fe19342d1857511d232fc1b583ab0e9a1d4436d9037234242d421d8ca7195a331c0c888210a8a3312474c1430c6e18f44744ff382d633127f8c6fd057e00748018143006618dc31e864d0c9e0e6c2d18cbd077e32fc474ccc50b2a23a237ec2bf003a400c0a18cab05ce1ff465880ff006619343278caf1fe20e6c2d18625035204e465e857519921bf41df909f197e1654659829503f608f27f8cff31fe1400e326831919713fce662816519713fc665780ed0ffa32c415f82c10572174430c8ff10c4a33242028ff30eca10a27f9ccc9195200cc012802b0c7218f431d90cd0db624b4653826b0b8232d414881fd04b216b466084152056036426c814102353fc66548caf198e1f443b386f9003a3fc48098cb89fe3193418c82e702861eec655816d1a213fae87584289fbf4a54944827e9b8300d40108dc09fb746ec09e4e6180b639827e4c6910c9e01841fb837507353ede85c83f500260ea27d4c329038a0c8a552c531154a03627d3c31506093e8e08490ca9f0f12fc25b852a84530e6c01a82289d67007c7594f858ba24b0a7c1c091011e45827bfc08b011e45e27abc0ef05612a9606580c7012202345524f55851e1af27a1c5cd22e13cfe2e891509e73174c803495b87f60fdc1c383c912b53cd60f2812d24853cbe01b818b22213c6e34891249e2f43dc4984f118786350a786c3d50b7d3c1e08081b702753c060aa83089dfb0f0c6cb4ef79a1e343468580e91ec53bce94a83229dd703a40738d6c8e4f039c1278727050e1ca415a48838c6e18f43268daf06ba444c441423b83f6093411d4ee58c9a169a76aca1d043a261a583d14f202601541fd4a3d947a2c1a769c22300a6089c1038ecf8d1e40548a7827c94d3193c614821d14d13b0e0c38e789d7f2f4408f4ebd80c2089c759c035073532765af8c9c9d470b8c7924ea184be49122b5d0a10ad53a760fd8239850e08e274cc1ad04553a1e05082809cff06d448a4e7b81d22e6a735c5272331398632790c89ca318f456b4e498c6e18ec0378073094d3916348911e9c8719dc1874e3ba19e484a71bc5cd1bff157c2e0457f8cc615fa6fcc1c10376396a586c33d1f0a25748398b0d203d379e2ff85c09bb302741404db58c9e43d268ec48f20590e061c084d507c1326e12e8328961710745854ae3a5b215ca56ac6710a521ab2554c41d082a1cfa53ec1c715a91c7e16c871e8fcf0a243f3496b8cae13ec8264961897611d24acc4e509e206324a2c14f1a3924ae3298c40889b113497b4923a08e10c4833491b8bb216ca48bc5cd04be0c9c1918647022e15042e24613883a184a486c55f15c5043e086810f09bd240e2f6873e91ff037403e48fb85f2184420e86ac91e72c1435648e189e611d246ac21d1551223e01f888e91a300fc03d46138556184a460c109027522f6276919c9143130c0c648978cfa169a447c25100f1221e1b784070755221601d807a822b04540a5487d810e021472842b183fa0ac242ac40521e50a8610682a10481214e07c829b059517ae20885ea9083019c03482f2907b174413d483b87b6470a154c2a9048d) (q (ReplayFast.packedGroup 6 0xafc185804fa29e400a01cc03904d618940cd8027009e054c0aec1651989013e0278ece82a732ac65a8cc3195206a404380ed080a02de08086bc80731894013914f1991009e05a864d057e009c01c826b016e0c64173815d05ea0bdc0a980e50c4a06449a2819b851a0a546b4419181ca01946a78d03032235646af8087035240dc55841918c9e340c3dd90b519d6345c0ca841e82a702dc15f864d0632057417a815305ce00e413580271a52349c146934501d234c20aec153016e193415f815d02b6066c67f816519ce040469681b503220c6417386251a62405469a84050419066e0c88087016e05740ad8039004e00fc03280e5033634240d5828f0c4a343c6898405218e1b4403d8b9b0786342c7308d0c83370394013819103fa02dc0ae8165007206a40cd8cf1051e021c032862519f233f420286e7218e43343688259173616b467983e719ed066e0d480e5004e06440fe80870c7a18dc15f864d016e0c640ae815b061e01c41738039011600fc03280b502021eec37b90370d6e1b4c1b4807b0b46189411f8595006e016c0cd8d851b463654207820c83372e6c1e18d8a832318f431b82bf0c9a02dc18c815d02b60c3c0b2815305ce00e41358027007e34146768d290f76039481b86d300f6168c2ca8d650786358a0aec03904d6359c01c864d057e02dc0a9802704d60c640ae81911b0e009c0fe803900ea193415f80b702a605c432780b5083e065418c82e71a22348c0cd90b483230b9c0a782fb19ce33b46788ceb01ca0a3c9a2415d82a60afc32680b706320b9c01c826b004e01d408e817105f634cc6b38d5b01ca0a349a24153857e193405b8319007209ac0458027016a18f4160816b02a605740f081e703220ca2106c0871ea9071628c919883231a4431e818d0646144417a8883101209346ad415d816e05ac0ae819119f5066e37b90cd1b4d064605b864d057e054c0b5831905ce00e413580271ace34440fe810111d204e437b90cd03221fec0df8da71b0d0646135863d0321050677e8d9e816f00e405b826b0c7a05040c8c1910651050605b814102aa35f20a0c64f016a00e405b814104d63584045802705820afc30c8cef1a0e01d40ba81fd010e01946bd9015033607dc0d281c1037e35fc6b98403051e435c6d3419b80ca14dc2a28d7f0806066c3b1842a833735fc0db8101010e1bd4372891508760a3c14682911c0a35dc6b98d81083636ba0a0c19b083d02de69580e5004e00e41358d6103fa019405b824d1aa618940388d7b1b0210140e286cd11a22e6c1e181411ae9071614880870e3a1b9412c81a5035a16b40e28d7f082a35e205bcd2b01ca009c01c803f00f21b5c3b58619016e35d41f38d791af60ffc21483c3028339846bb40b78c3218946bd8d81078a40d201cc027007e0afc01c80b701d201ec36686f5028233643268319041a0b9c6658ce102d6056c66887bb199908360b28ce0828302dc0748039254904f60d4813c816f050401cc5d1004e086413f80b50d22193431285a30aea02dc66f8da3007235640388595041a0a846ca82e7078236346cf83f71282017c67c8d7b05f605ac68791bd1a6100e606e8038816f19342d186250ba2009c10c827f057e03a41e180b71e2e19342d1910504d216541508d971aee0b9c17d816502d6343467a91bd1a5d09a63268d531ab60c640b2815b02d60b9c6758d03237a349a05bc57519ca33742ca8cd50073093488290a32631009e01c80270ba202da0a0cc0919bd00e60138cd31812009c66980dd0106174413f80650d22193416085a30c4a351c6a683c3080a350c174859507ee34dc4988413052a1b6488c81a50dc9009e138814104d2009c1e28e611a81009e053826900e6050401c827104d634e4043802700ca1a4432782b90ba2186431290c91a9a0fc420282910826442c0d291c684d31894134441f80ae04ca134c14104e2350c1e18401007209ac69c86191a9a09a41f38d450b5a0dbc20f842884d309c41358d391a9a0a442e886390b8205046a183c3080200e4043808b004e0ae430c8d4100820dac22e8d4504d201c44228d3684d309a420a927c88bb209c2d6841f8eca1d741e642699a9609a469f8daf1c5a107a134c065037240f20a0c2711a8d00e613880e91a8d009e15c82bf004e039406e8d2521d23342013c64d0ba2050401386250b4600e41388d411a8e3984788403980ca1a4432780b71a82351c6a683c307ee35246a18d1d0b2a43246a58d37052a334c01c871b035a349205bc6911f920fea013c2b9057e009c6a390e9254a337a013c14108ba17a40138c0919b5009e34885d107ee009c9528cd0804f0184113820503f2009c32782691b8202d430c87050f6e4a9466b8cd519960a3401e807b0d9a1b5c38e876b04b21f4421486fd0b52338c05b8ccf2056130c2bc47058c9e1a4432682bf033e302466b8cd50dfa1d9c38a8cd90c4a432418c8ce519ba0b9c3e346fd8c321f442148ce307fa071c0e245e99812334a2a0c05f026511760a082711a820f9c0a082711a82016c05a864f0c32351422e807b007a33a4054813288bb0ffc934414185720afc30c83870082050422e82711a8e0f1403d86d10dae1d9c2a088271a891506138807b0d9a1bfc6a380b50c9e18643b587d11a96301405381330a8233a48a08d1488bb0e1c34885d107f5) (ReplayFast.packedGroup 6 0x17fc39f4e2f9e963e5c1258f709c5700cc01081329c0b1ee415387f89bc301848644dd58b0e14ba6e8c2cb04f137367fd92828703191c1c04dc789f21faa6e2c10108b534563358d150421370600293309b5f044c00840cb85ba032a6d3c4390a121212065c4b1076a01cc0658d910196192411a908a9b47217c6464d91824e04bc01b471f82861c7a6a2ccf31a89362632e8f268d4b101435247b18b921ec2460c0d31181242e203890a960f13bc58341c9880207226c3c26b2229066e07c819a963f13cc58f46138d4e184a442c0dd110920f615f883c91ff00ec47f4479882e11e222fc5c908bd008e0178022922717444894d7989ce475a605c6711cd5240e2e4890290fb020c43e4b11869a2c425b4c06d16d12fbe3348c0a979f0ff45e748c186864a9a011c01b00450a662e482988f872f7c5fb850117dd1bb681683f688bb13643e141af835e23020cbc067036a1bb2086c1c7021a065c22e4d6989b240aa6b3c2a50b7a47b23fcc6410ff1358e0dc86992579042608490f8802b00547dc44b989da12e42a44d61854e091a6afcdc50d0935562188e9a8fd314043f44d4f8ba236d26a2cf39023d135e32486411f86135c82043218ba60c846f0908a9a83174415f8ce5122534e608e92229a6b13a48a84d2d85ae0c8c94a82029a5719f42d1472383ce1c8a08ac11522d611ba694c4bb0b05349e0e183248e2310cc83b84cb023a1c42691c5dd1ff920c641883669a370cdc1b14d179c16137268ac945094d344e050817c9a230e6c02d90248df7092c07086fa9a1319d42534d07835a06ac3f545218a4200e2431c5d910c64bd22e2c5c50b7e0a9430a47bf8f7e1872682c4f308d9108602f84209a070a841238cff854e0c8a67ec265042d0e06184830b054e0e0267dd1d50a7933de333893c99eb08647924cf38b96401a458c311066e22c2585cb0b1f8533c628f8fc299df0e74253462b8aa218ac96385c099db1adc322883a99d70c5494b4ce789ea068a672c223044e17448814ce3a1a24582350c6a1209e3efa66cc6a719b207340cf8187083a14d489287dc99b7017c1cd4b7b88022dea0eac1a903a9336627584f10fb9188e311869499af2c1456a8b0e8553163c1544cd58cde146430486a896170d8c1b08b0b0d5522c616b88b099a30df41da4ccf80b64592666c3fb09d20f841f94ccb8bb2329265dc311254532b633786ac993f09448a14c7380ca093c1439096818f02f406381f698cb04340c64c5186fa0ee2626c5ef23552e6e42f8c9e91b3172c46c4b078c6e4072558c3db230505fe2b386b681bf011c06f926d02fd250629581cd211d23a62e6825f04fd23464ac86948c631e6c39786310ad9223e2f786aa9107051416b8e2e908b17b410045f38be645b2410c6651ba908d61cc8234901f174c14048098c1e390a3fdc091082a49ea3e3cc4d0a0231ca3e1c1c7260d1ee6320864906111d6e15f83608e3b020c142909883fb01c40fe471788723dea38ad205031e29f48c54705839a14ca37ec5cd04be171235bc3db230917a62e585d3023d16b62e9880e860f191c31f83068b2f0aac93f42fb81d60bea2c5c0ed231d161602d89408af30be430a84170b89144618c868b02e107f610281fc8a1b14e4286407d80820f1403e445d89a60632204c28505650fd61e1807c877b15d42d04381841e090a17dc28b218d0bde1b9868685eb174c16442e9835a1022147c6a70c5909c60d68270851b101414b90c6847b0fd41d4400980f600241d541c9877e45ba09fc0e7111d00460e4814a801b0ffc1b683cc801706d403382eb0016431c09f8715002208f2005c00b001a4552138c40321f909a603680f901b109660d582890dc908fe043828f218d07f685f925880fb03a403e419b9e56404a0c8c4150701060e2c5858482a72c3c3144109821240c47154109877e0f0471f40b5892a1234325404f9ff22dc201cc4eb0305009e013803904b232bc7f9802704b232e201cc02705820afc01c82e72006054c15f864d00720b9c18c8cef009e33640139003016a341c0ac8820816b24b436e86f90086193432781a9173e371c23b85371ba1013e15f803905ce009c027403983a2009c15f803903fa09648018cab016a05bc65482f5237a1eec65d8ca70dee09ac13890cd196a064465840b5857e009c12c81fd1956330c801819b007201c405a86370c7a0b0415c85d102ca0c2411f85951fbe090c084803507fa0eda11fc6370c7a07f415f802704b2400c0cd8165061232ac661803900e202d416085d1197e10040848fdf047e3b9c01382590ba2329c66180ed03fa32ac658827f008a0c7c04a90d5195904260d480ed0c9e022c135841f032a32d46568087021242d435e86f905221c2c66481d5204e14e466342598d220b042e88b0683fb066c01381590419066e6be8027198a058467d81610c9a0afc01c831905ea0bec688819b1b0e1eec13582710dee359c6a490cd032307f46d3415d883631442cb8035077900e601380391966354c0b0815719d6340c8de914f19a900e6013803902ba0644106c15b197106460138cc482bb00e40ac81571af900e601c8027032208346558ca7237a0574654420d807206440b0816d0337338468891bd19f5064601386370c7a0b0415f830b2006336468391bd19de054e0289012807300e401386370c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e643d58ca48cab154c32a912d12e93afe72489d49cfb1a4c14042359c9226e208dc11b046a00da72dc0c3202d0bbe0c08b5e83b707a40ed9023000a0bba724c3831c8b13d43278f39101a2b3a708c6731f4937ae29380d89b973b5c76582511b952e0628d86ac960b13d40f384bb0a9d251691f924285b30b64185490581ea0b2a1c8c6450c9225120fac51b072207d4587489d867a24121c1c383067a2274482d0ed11730c5c586489d870622742d3439185860e4244ec33d211e168a42cc33d21da3ebc42c888198162c1242cc33d21da0d947d7885903b610f458786aa90b30cf487683651f5e076c5878859250e18fc3d88ebe87232324587839090b30cf47f18fc28fff24140c682df1fa101b6289806c87072e043ff838310de26e23ffc9b910b20e0c5c785cf1a8a227431e8b830ab210c44408ab50ffe4162002c0051171379e0028dea9b2300146c8471f800a1c7a586c00516192c2e0028b0a864300141904ce3800a338a3fdc0050ff5374e00293048ac300142b046f1800a1bc26e7c00520c117ce00285f2960b00145824585800a1612380c0050e01165e002859682a700140a94c9d800a32726e3c0051e5d2a960028aa49b83001472248f3800a23ca6dec00522e92d7e0028b5e961f00145874ae7800a2b9a0f1c00503c50b3e00282ce8b5700142d54129800a04a216cc00505b136e60028dbc9b4b00148454d13800a4442381c0050e0533ce00292ee977b001493e4bb3800a498a46fc00524e5234e002911691a300148e341eb800a07aa466c005204d2326002905e81b3001406c4037800a00da462c0051fed227600285cf0ce2155c6058d4523c213dc31e863915ae156406c809f177a0fdc1ba83e10736223c22f831f20a122662f78c7504be191c31f91830652117435448818ce60d2c72b906520161aaa1c1c859171226e444e83828ceb13c4186895700510e0e0028383090219d431e86370c7200a42ac8557038a223c22f80d9063e416a1c1c0050a2610f41c14859937221642d3886f8c9a351242ccb890b4e26e432684f1101912ce28b84b30a9120861398c74901b407467980288fff02a474d47f99f7e0d923d4c21d236d1c4600292bb0b9e146c88b86290bde344c58746b18b9e4a62351c5ef0b9e009c31441a181521d040d083c91f1919d62e78f39015216b40138e21253246fa319c4f7101917fe2e58de68af7174c054827e89ff00140e28e7c89570b1407a819e88e700c498044358cde4892212c0051076062c90a83db0b920c7c67185c3204e026c704433184be2ecc37e42218442063a197c32f063e20ea197c5cb07b61adc2e1855f22b50bb690a864505d90bbe0c3832685db13a41ed86b7063e138213bc4e50bde172447a807284e7001486840d18a261522066c5ff040101ce28986a880e311742df406f869a181c355406d9f8618dc3208e5b0316062427284dd0d462342031c5ff25f101261cb8d04800b1ac400283170d62001483f891104e613e4024833d12b900661b58392802f3eec7b8857b1f99001643788990d62001479a81f3002e12d4724801909e21a542e98424802f001479a86b103e6005c6d288c51b721f643b780631b9e047491d4063802e1ac40f983111102374c42c8edb1041001679a86b100de01b400284770982005c6dc8da50fb210c43b78459023a4d040b8400589fe3cd4358807300e201bc00b800511020c4417684730ff248841968dc711bd00164668da5002e1ac4039806f1ff2018c00280cd213612ac217844b11921aec13b88de819b1ac46e981e51ff21f643c0876f002e13e40668e11119213dc38840cd8d62079406880cd1b8214c40b2932c80c73fe43eb87390fbe1ea43ec876f0cb2369400b87ff00e601bc031909d20ee1164464842f0c5e18cc21b84351c22237c17784f9209a41243f5822d080a03b41978331051a42e43a783a91dbd0bbe32c801700e601c403784ab0cea234c118857f05de3dca84ec0170d6204749a08dce9e6b005c35888591e6a374a834c4f9243537961258cb2804b379470e85391c310066037806d004a0064834509b80e601bc994509192ae047a846c4fd0e210bbe34c82eea0ff12fc358806f00da07cc0bb507189ce489a835c0a9101d02be057807aa0d304cc0b840cf819e3b8a363c6c72475419e334868c9bfb09446fe463583d218d2831c2650651414602f926aa09f173490c921ca07b111408c4cd789ea11d2582ccd7160a46aa81ac34b111d40c63a984ef227d37ae0468deaa02b405473380ef1cc5405607080e31f293f7e7ef842aa007173c3144fb780a644a211ecfb7001e08f2174c53905d13fce37b874707293fc61ff84271fbf43ac04a4ef391de3bca3b9cfcd0c363e5a3abc6ab0a6915be02982268423166c10843c78aa61dcc3cf87570f5215bc1e3824d0b013f2618a866d25ad3e961a58b2325a21aaa7bdc6fd082e31d27aac059044d3cae0f880fc9e4f097c89b4861811609e443048b9811e22e2174c3ff01da0ba48a340078786001a649c553043a15ba62acc5519253c5e27e84fb17d93bf619e83229def0d944c44ee7a05a1662767c087050a431a740c90b2236121a68ac3f700ee0fc24a2ccd10b31236e21c84fb264108463358443095e3e6c68a8211128a0e5c46d4e6b82e2404c07c8fa4963b305c85e8b1c9c7f) (ReplayFast.packedGroup 6 0x21e43f6444f830e13ac22783df09c52e6e06b8c429667030c06286148f8f1f1c5994b3ba1e231fa59cc3d923091f1e3e38c8109f6319a599c7c71931217e42f8b9b1b4613ec6374b319dc23eac1758f6e801703b400540b58b0e02d256ac03307352b0e1c792108f8b2b0c6fa47618f8a3d52317c7610c5d2b0e7b583c31edd15e62bc85c0953b438c92f836490932a744248df3049e3d0254ecf651bfa3cea394cdf31eb60f0c7ac42b5850e0ad20a6c01102990ad6073824f056a1ca403c4a5386b631524b5cc5506c522d62c88cd0915f0ed408447c397c21f0c78b8bfc8f934b8c95c47618ef21d82397c0e503ad179e2ec87be802b005439785e71c311d866038c128e5f4cbc1df8e128d8f1f24310467f871e3954707437186e241a498b462f8ec2303a290ce231bd9128e1c1854a88b341ac9708c050b5a081c047806106ea2b9a0eec459167211640ee8b3713422a742518653166612d43978b3c83bb116434287d90f5a1e6c59b8ff70aaa4bd495c8387043207744d044598a42116456145218a4211644e3452188b2148483c8b990cb219fc3ec8bc11d8e48aa290c4590cb22e9c2908bbb03ce490c08e812d0d021b1c5cc452188b2196433f85d3015235545cc84590a422f3432c867f0fc21e540969243171a0744598452188b222bc83c8b990ba222d432c867f0fb21e6c0548e9b178218bc2198baf0a422cec46992db20d522be22c8ba70ba2116432c867f0152353c6aa8b98834310cc83b90ef023a0682397c4ef19ed155e2e78557011e022c13f45578b9e19c46058ad50aae234c74380d88d97453c6fa44a38d021b2c3ec445988b2225a24ec5551882416495c445988b2262422c849d0b6e3fda22cc4a3093a116432c89c3137611344dc44a3893a1164258844309e611b41c386591882270a22cc65920f211642e786810fb21b2c5d584a3172d1b2e3d6905a8b6f12d436544598a423e1459d88d320d6086432c86810fb21e6c397876f0f5a4ae45cb8d3908b115fe2ad85e10afd14767bf88d31bb2036222cc5d1115e0b9422c9077043210bc3178bab0a4224dc0c7851d0792234c6d985b683b347940ec91cd05224822484d14f234e0a0225dc12d09751276484849d14a6270a484c909093a26242e988bc9213127444b86590cfe1f644848ff709e6193c94949099386155416887cd137610c44de44cb86523ea463244bb83ce490a24ec6590d021f643c0879b1212079c24e84bb0996490c82644cb8cb21a043ec87ad0ede1e6c08e8c8b2476155497a92b920b22ae225dc9090cb21a043ec879b0f0212745298b96893b13c40f38d29025a12ec96f842f033a335c0bd838725ea2eac26584f9093925162aa92f525720e1c10c9050921319644848ff70cfe1f643d6905b0152174c5cb8ba308623bba484c94512122eda4a2c96b0cb219fc3f08795025a24245d1811f178e14044a2496b8cb219fc3f0879509ea04b411a89091746047c6a78bc308461cec29f896b09f207445d581a320e20f9c6bc49098cb213d462083871212413252ad02b1c59294e32c867f0fb21e6c95c876f043a0b8c529923b14a937ae2948deaa0b749dc2aa8c4120b308641c381dca0a307740144ff7823e26226d7c5cf1fed1c462e78710901b13dc40643838a260e0a430c08f10c1369e32e8da68a1b100c2864b7b81ca2dea601c23518050bf617e8dae963f111c58f46fb850e1bea38ec065212d0386070871c98e7039c6394fa383623e8a588c0d31621327e01f8c9e84b303ac12c458b835a162a286c1ad0a19002e149800a9b8f43b46e34dbda1da36f2826c029157d07762bd81dd0e8127e64f4923b13f10e46320839091bf0d3c1a688de995b0d3c53e8cac9db70cf476d41a1870e0682645cba324762e5a4afc95f23ca253262ac17718aa0042636cc6d0872322a813c33d1959408e0f9817898ab05e40858176987f30fc62a50178a524522805c189201613843248a7ca01706242714c579c5a138256ac34f15a907d635381f48f8f1f1c27e8c569ac710446b1405d80ba00da42cc2bf10b13fe62e9919e8fff071c3ff4ff789e60fda7f1c36106c6077c4644fd182be05941b14fbf80b201740d14faf83c6068a1a8c3510bfa4c427d2c11f132d3e3608f81f6867f0c4419f814506093d5694483609703031406a81f686a719cc1a98b8098e3097c9704c5598aa31c2290c44b0a413cd606080c50a613cbe06092ec90130b5c19b8e79248a070c4044d91855a3b9a462d2290fdd0d2626e86910c950d1e1a3834901b10e5e27988c508de11b41cb8d90918b13cc22388c51b220e6423a4ee784f63d5413e4ccf87e2333c1fb4aa1804e2a8276fc6930a9d3afe0aa854a9c93073406c4d27a5e21074403483785ae0cdc41b8e788b2f07c42cb4cf78a2e1522068c4e501a12ba6693830e85b70b6c5744773883a3272305c60b0c120362300c7731f89143e10086010c0616ac28780d8989b08d45c84be18f8613f42848be0961702a427b819e834313dc0d0488f8c02180c06c473f9dce1cfa1bec37d0fa9205e2f783831dd101c62f785c9189a223c89a86430c7e01c41924711858618a232acd4f0c9e13d484843838a321c4211ac383046a33dc75f82351c92277440b833d131619544eb866f019a2c2c4ec83110aaa25d44d1865922593b6e47d86aa8f57)) (q (ReplayFast.packedGroup 6 0x8141ec41c3838619dc41b47cd8bb2181a3e0ca790b6e2a623b9c21d0cfd1d7e05080fc8e431f04418853e878f0f1c707461f843a290a2e2ce8d1b6e3a4474980071d1514d62f08cf72496181a098c38f0a6904a633092f7247215f2024c04902520e6409884748b6f10c44b245b385ae0cdc7808d1a85c307941704559918a362229ac65b074a140449144ab8862140484340718ce601c222fc4230fed10de16b834b23e50fee90a88d90d6e20ec79781c7000905f62e5921507b610da04fc5cf013e05f21fcc25d23bd0f6643692890c51067631e8504824b006c1fc40718696210a037c1f503ba02e427b889700de02a47938027252501be44b81f503ba02e4092867d03ea02e40ee889700de008c2d1855f121a17b4481819d0dd20f540f1406f8b9613dc358917311ea01c431c919708be01bc18f84aa833b13dc0ce4125987a079c58292bb0b9613dc282812505c20f6431e863905da027c1fd452380aa0e6a264c39b19b6325a1fdca7d0be5029627b80a51c050f662e584f7204a0fec8dc83d919b510de2e285be8563172c27b8e0b0561067617082ed024b0614092819c881b18f41d7c33d0ab2073c7e187730d550e3607780e71c31086e291860925f107d605c81e5017207d410d889685df0bbc793421b815213dc0cf82bf23f20c7c97041f583ea02e408f821b112d0bb61d7926104ca00da170c12b192d0ac61ed818e843702e40f285cb20aa3e0c10d833b0562031404f82c301fa36e40b0846685630cec7c185cb0b5617cc786421b89ee255c31e822f064a0b0c0c085cb20aa3e0c2f98f0d1b9d07d644b80b9256a07b427b85cf164a0ac410d8b290a3207d464c42b1815247e466c8bd0843702e401481ed169e173c59292b509ee19f4898863d14fa16dc10d85351552168a10dc1b30435095e01a8e34843f0f442d541d983b22b9a10dc4e90b9e1a5431c863b05da485446c841d1fc502e605c81dd04362624066821f19ea271210fc5cb04be23a405380a10aca022c6d28dbd1f52237c30283d50b85086e05c81dd0436087c4e686590d021f7c36289891392097c2b282571ffa187c19682ad23e60c841934257931217542ee82011389087e05c89a0843702e40ee867d043621142d1421b817226220ecc2651b7902e60ec8ff90171076605c864f099216a4158899f20121ffc0ec86570cb22a8a0ecc4c901720ac44cf864f0b5240243ff85550d02310480287d9070e0b843e681d9131e10e44c841d9867a41c47e88bdc8173132405c8555134a1964896897681731554206865905a21a048028c410fb21f5c10f821b071a1eb43e6873923ca10cc21b88410d720764390875f079602e420582570b6510362aa840d043a25c2264c4c90ba6467c264898d05622194514891b142227a44d88a250cb21a143ec87df0fae1dbc36287f9143e154c7258ea3086627e45e08a068ff30cf4813866f09f21aac82485d503a21fe248dc2b114520cf484786850fb21dbc50f8f251d4608642ab89f890cb174c15884ef160e1a5448d863d0cb21a043ec8a290f023f0c0368865208213e450389f1190926364c682b1136e196434087d913de4ba44ef498d867a326a4b3c5d309de259c34a863d0c7234a2264c4c9163e2662264c2b1133e26642e5898d0d0a357c3ec83870ede1e048298991086641dc2648ea3079238fc4cb491b96262df2158d08112360ac43ef88970ba60afc39685d517a1246e44b8cfd21021f647148e7113d10ac664090810fbe1b143ec87ad0f3635542aa92b91336176493a891b0c3a03bc72782b09aab33f44cc4c819c52320269cc3db0dfa0cc432282ec99fb225c2e5919f19fa3202694c25f23e63dec92a85aa99fb34ac2f68bd099ef48f46e6879899e317541004ce38bde406227fc67306a617bc8c084fe8e7f172448682a10e7d335e6f586ba886b0cf421a4b398ace33f2251c4ef0945001e1278006963f193c99c45658aca2ce2024c447009113fe2e884fe83b710740ed411b963e046a212d07d1f5d0cbe14b8d6284e303b413842ed884a0cbc17640078802001a3f4c65d0fd10c86046832081bf069c06f4c819902265264dc25f122e222264cc8c90c512bde2e6822511d22bdc04580a305de16ac7bd864704e6061490e426d9b6a0cdc13692449917193c64542ef84be0cc41938c89082e0bba603c337180d322e2e6922e990342043ec898d25d2262a637d1d512650a9e12382a706c11ed6018818c89c3023404884e08c5b18b43da4c658f560012621c6732069304e0718ff0870319141c041c3a48a39e494a81c2980f0c443ad430786220c1a0e1c1c306092ff6299841d0c51169633785a497c3369464d4bc7867a01c23ffc33d0ce21aec8d5851f0ffd2f063388cf0837b038c7ef417982f205d40de814a97774a543d34b27a0220d5c19145ff8abe17fa064c4e922f9023e047808b017a03246e848af915e08d23d5c0c1214909b613690dc8e7f17bc337855f0e7d181e3d592b88c0b181c30280d88a3b174428e434386862c9a418c1d1106127c64f889e10872278a2adc5550ab62a224f8c433086227c2265c25f09951496292803887eb00fc1fa41ffa17e07fa1fcc02f07360fe2575caeb1f050f7e01b83df19c5171620e85c495d719145754ba79eae187a43cc3231f520d52124c0d704911fb620e853489c7) (ReplayFast.packedGroup 6 0x38423b84170b1600048168c131ed9105e05a8f6f01b6451a11bd02d1ed903867b981ad01063dbc20180b501b640340e880b51186232c24b854c816b3dc42e28f6f018a02d417b890d0b1a3da423b8497091e105c4358ecd1ee603e407880f71eda08dc0338f611cba3c3c2bf86d90e861e242c5800d0a1a0a142d48697224e3d7a05ac5c51ede036c0628d531eea178c7b985ff1ed214bc1b991c11baa15d405a859108ee125c2468ecd00ce06dc30180e11ec203ec78785390c123a5c02f85e48c1342bc5cf45e5817a3692070c0bd01c2397402d8da481c33dbc7ba861b05160ab47b981b700ce101406d80c51aa6020c986832f0f163d9c2f285a906363d7c96e80e11fde246c3d346039ede101406d80f901e203dc7b08e5d1e1e0a2c04190b70afd17fe2f18f731ede101406d83c51bea03e407880f71ec23974787861b0afe14e441f45e39ede10142e280db115234747b48f6d078a02246fa816901f203c40ac8f0f1ec23974766857f0516019c0d490b68b8b3dbc06d87c51ed603e407880f700d610041df8f611cba3c3c7b480830afe1b6c2238f75051616fa223c0f91ec201ac7b7840101ee3c3c0788e5d010615fc36c82591ece1b8c3b587430db6036c2238f730b8a3db41b7890b079a130c2d487dd0c2614dc30c90208b8b03e47b080f71e1e03c472e808304b23d9c06d8d5303223d7c14285bf8dce06a42d9c1591d99111e0788e5d1ede03dc787857f0dc61dac20080db0a7206b42158619088d06462de831b0322060c98a457f925a15960b18e96888f03c472e80f71e1e036c2b28f6d06ea111c2b6cf510dbd15967b7840100d60dbc0788e5d1ede020c07b8f0f01f23d8406d85651e6e305c36c86df0e86096438683cd1ece16a43098f730a72075a2b2c5a7097a3af2276c2f71ed513168a08efa8973123c48644a9863e3bea231c1511d9911264428df4888f10844968e96882f37d47b787c5078a14bc7b44009880203a421387670e9e1b4400443df8152256a1eec187209d0f56158811e86632ecc0028756814b1ff431180a510410c868f9825f19120cc448b85650c860c9c92a841711e612a419042158cbe13f410a4399a4261fcc362890f1c762e9c2f3433583160f7a0c9c11f23f2064c94943138dbe24b2183c08722fd098e466808b19b107a6261852a838739e49228263066a172418385bd038618a41618de723dd070e0f48307066e0f740e141e9a48a0c1c19a826305ae2b5c73c833703020f546e781e901b10c1e19b8cbb248a099416b833512063bcc19b8307248a0b5c19a85c904c62b5c73c83370b7e17c4189818911920d944688e08866b49141318ea106220cdc19a434d9cee2c5a19ac361059207bc8f74313866e070e18881c285db02e473b420b9a7632c469b87270b8907f670490251e69078e0f18897182107de28480c683e31a3433485a083c719345ff880d13b506ee33683130b66420a063cbe3018e08d45f68be50aa606ec5f38a5d043a15b43cc87a50afe2cfc16b853483772e0c0dd8be9118e2b2c0f0c5c904be0afc41e8ee704160b7469441bba2b2031e5f180c70c9a20344e740c78376031c5f441bb846a2fb45f181bb0baa17b45f3859b17d6194c4368ffd0d020cb43ec87ad194a09542f141bb8376080456541bb94ba2f9c0dd8be3046a155410e8bed1bc6166c5f541bb97d22f9c0dd8b3f05a22f8c11a8555043a393c5f687990f3e176432f89cf1ff61f2c34d87c9085e131427c920517bd06ee5c1880717da17645f1821d1e7a181a063cbeb0c32225a00dcfc9018e12f400d84470892110c22286490c8a07840f881f7107606ec0c681e301ae21e412e839683c7078c5f786e919fd07de0fb81f10036031c0f0844708861924322811f1702396c5f7860f10f107de0f8801b097a112432288e107320bb20f8c01b018e078425e859b088a1924320864f09e60e5c0f88ec515e22bd41fb85e903ed07c630188311e4e088c2c78b3883c312f42cd84470886111432486450c9e06fc19a8dfb02ce0d34421883103c218240f188af08c640744c441e1837e37ec6fb8ee9054242543d582790bfe3e32063c01b03c207c40638cd50c1603641a69280818f110c222801b09da258425c864103ce11245ec859b0c921914327913d0c5e21040fe82a104f2262200dc01b2582031a00dc59b160a006c0168227011e202a491c0f723490cae6d2832a9237192c81781170e011bee6568af0847307ec37d824b04711dfe3bf8abe90db07d40ee47f1843a28d23eace171c3a131c6eb465b90da30fc630449989321f5229ec33d05de326a242c63d06510e9e218865b0a0236242ac88030fde1fc43fa876f0ef61e5491d84850a7a012c3dd83a71fe524362c6927891bf0ffc3e948d981e20fca462c04100f639ec0728f1288e711cc817486d987e2cea0dfc1bf03822572432c0d301820b2a421c6690b1a316c668484181ae443a3e0ca910f8229b241dcae5064920de00e8ad4906303ec1654713853a41ca208c66d0d1908ee208840f1f79037611d80dd07421c4a3ffd24f24f21aa2375c3b91f7518be20e86ea8c2f16f430b42f98a560be431787c31f9d1fe6477886d20e51fde2748d188afb14042be473d8c9a3ce22bec65d178a1cf42be453b8a0214ec91989d285b3014c0ac82d887b3300c27e8bf0840b))) (q (q (ReplayFast.packedGroup 6 0x58c6fa80411cf61b3c3a3801907263dac1b6823681330f140b18df480bb37d40328f6101060bdc6f08f750f4e215201dc0e31fd60252001c1551d9900060008f7300763c3c0d68f6f0a72100c05a80db084e01743b44001800202d4001803b1e1e038404c8f69017a043e6fa80411c6502f604c8f690002000c01d8f0f01c23dbc06d80f11cba15b48d040998002000c01d8f0f01c202d47b780db017a37d407c80f11ec239740418f7111523dac0358401021e058c74b8043012a1b6404c86e51ece0a2c66c8f74821f00ec78780bd1bea03c472e8f7101f2000c00080b5021e0bf418e8ecd1df643542bf410f86be26e2070c1ab03523d9c17e8ecc817b00ec03a80bd02ee00ec78780bd1d9a06a403a806500023dbc06d88a91ed610040eb80f500b63d8407086d11d9e3d7c109810f011202147b68efb022e1612087c00100ea00ec78788a91ed6075c07a8f6100ca02f476681a91ede100406d805b01c21b447678f5f021e0c6c7b340e180ea00047b780e10412089a087c07500763c3c4548f6b03ae03d47b08f6f080202f476681a900ca000c05a82590e0e1cbc29b82351e5d02f600080030182044c16b814a8077030406180c511a2143472e40039ede11dc01d8f69000637d473d86cd0e96072405e4003800602f67b5848f1ee1000e01d8f6901e239740238f6f08ee07243a686db000500ee7b7803b080a10042768f74807711dc0008f6f00763dc424784931ed63b340878df5186a40dc05e410f9ed602d406d80f901ee3d8478781a9047a0a2c15740bd835e0c7477d403b88ee000432386430c9202d47b780c5018602f46a98f67023639740878f0f01ee2ef46fa8f61051200ec0d881b51df63b3424f8f6b110a1b343a584871eda246c114403b9bea00ec0418001016a036c33d87a70412496a087cf6708ee02d406d81ab021e37d407c8f6105123dc424784931ed608f4766410f821e3dba08dcf6f01e203cc6fa8f0f021f3dc406fc48f03223daa03ecd530d2900060008f70800703c40878e5c800300040018f6b00fa397411f811b1ed23dbc07b8f0f01f23d8405a80df1eea062c35240df80d63dbc20082711ece02d406d80df0fba0a3c29b8477084e403c0e4427181ee3c3c07c8f610106096436c857e81bf02d426180df1df613647b68e8108ee09c206fc0f71e1e037c0818564823708fc07c8f6100fa39747b780031ed602d408d8f37182e1b8c3b586a5055f111c7ba411b847e01f472e80031ed6000405a80c5018202f46a9811b04e308d407b8f0f1ede100405a80db1e5e14dc213818b8eca1b6c2bf411b80aa1244249848b10ea42fc5b4823522ca1084256811b031614c211fc07d03ad08a67b08f3701c243dc60b41d7882e3972087c0db012901f60018f6b000202d47b780db01e203d46fa807d1ed2016c08780e100f600f474b8469014208a2087cf6f00063dac20080b501b61b3436b876b021e10a20c8c47709262dec766410f8e96000400180f101e601f47b48f0f01ea3d846fa8f6f1ed6100403580b50c32186c7ba80991ece456c2ba910d07ce3db204cc32d04b20d7c44d407d81e63c3c07a8f6101e237d47b78f6b080201ac05a80db018a030c0208f6300f615d436686d70da21d0c3b5807d0c32186c7ba915b0c223d9c2d481ab047e00347af85bd1ed901f67b7874b039211dc0798f0f01ea3d84200806b016a036c6a98827085a3db429b845d1df602140d3825905f63b3c7b38f7503223d7a001c001018a354c24788b5249d00060628d5300023dc40018f6b00fa24341dd8391206501f624a848d06f9000e7b980c1018603147b785391e1e234472e80f71bea00ec03280fb1ec2100c05a80db12621b74371874f0da21dac47f84290c320abc3f28503077a0eb2000cf73000239747b784030b8a1d9436d80db013100060008f6b00d63dcc05a8f6f01ea03cc7b08f0f00063db4044807d1eea0a2c30d827080fb3db41b780f31e1e03d47b080f11bea01ac7b78f73016a1754087807d1ed1043e201804111be37243b3876505d209443a4875d050a0e54303800c80fb3db404480f31e1e06b407a8f6101e237d40358f6f016a01f47af82850d8609c42ba8619046a2cca03ec05b01e63c3c07a80f11ede01f487f80e19bea1e9c1fa8f3680fb06b406d86d300bb1c340eb400380061b5c3b5805c80073dbc20180b501b6000c213405d816a3dbc201858a800703cc78780f11bea3dbc05a80db000603d47b082851ebe0a2c7ba80f11bea01f47b740019ede3dcc201800101c23db402e8e5d01e203d46fa8f6105160a142e28f751ebe1d9c368807d81420f9c6b38f690f4e01f202ecf731ede100c02e86e30ed6171202ecf73000203847b6837b017a11246fa80f901ee3d84787828b050a3dd47af85bd207e305c49684e91e6e3a5c087820700b911267b78403016a036c8af80b5110903867b78403016a17143b387650da21d740708f6101ea03e42248e5c81c33dbc144828b050a3d9c7ba8f5f01c21bbc26384a880033dbc7b984030002397407880f30b8a37d47878f6f016a036c00145c5816a3dbc2c5c0db084d000e03287670ec61b442c5800300f500067b78f73080602d406d808300023b3403381b7201900060008f0f0a1b03dc20bcdf5007602d406d918881c30bdc7b4400181063dbc7b98403016a) (ReplayFast.packedGroup 6 0x3d9c0889253119a0c0c7ba90bf0aee00dc0fc86b3020a041c88480be8207022c02b8f6d080e0dbc3a583ab00d6022400086e50506036420e8f750bbe10a207fc11b0157015c7b680991ed6101c1b780971ed2040c05587650d9e03fc1d5806b03a202247b788c501da209c6fa85bf0c3215d414185df1eea107411a861482073da402b8f6d01323dac20385371ede03b402f84271bea1da4386815903aa3b3207fc09700ae3db404c8f6b06de101c3a6874f0ece02ac29b8f6f01da109a055c75d00ae3db405583ca81c71d7437780ab898608d4295409781323dac02b8f6d00123a5c23b8493090e025c766409983a2123c00080091152015c6a983f3001a0264274903b236502661f98419076a008489f8d450155015e02b8078812f40e45cf409389860f82001c0091d2e0404001407d82d23dc203cc0131cb9015e1f583e900f900ee0f885a6802701e46fa80570076002474b801302063bec0808ecd181201840468d530f8a03fc1b98de11ee20ee492984610e3d00ee03c80991bea002474b801302023b340818efb00ae00ec60487c501fe0dcc1dc83b524a619dc7d0884080f3046c02b40139ee2015c01d8f6f01c6002474b8043002637d404b80930dba1f1436886f30df20dcc454807902463dcc17b8453017a00346f083b509823cdc04c8ee9043a412c3fb865a8027015c1c38f6f00123a5c0b48f0f02b23b3409d8f6b0802062c7b68195002606420cac1a9045506460488f6f01c614dc29c8f73082a117477d806700123a5c0218001012a11047d182831c923d9a0c5c40100ce038c021808306de025422d86dd0db21be435c8743173e0b4c1e6847d09061574967413b80ae05a478781591d9a06a47b780091d2e22a47b985390455015e7b780091d2e00047b48da91bea43041718f3680773dc47b780e300123a5c0218057007611dc0b48f0f02b23b3409ccb9f07421bda01dc0570c323dbc07180091d2e010c01d8f6b205a3db41ff80950db21b8c3a1876b085604e40b488a91e1e14e47b941398a6e40b47b68f6f1ed21bbc26181391ee614e40b48f0e8273494420c89410a5900ee30c8f6f00123a5c021840102723da41df803a8273015c08dc0012349015e0048e97008637d40498f6f1bea36a47b4861901c6354c3e2805706e622a45e78f73012e1b7437186f90ed610ac29b80bd054616442c3859b01970dcc26084610196192a05ec0091d2e11dc24b8f071d9902666fa87a70c19004e23b80091d2e004c02b8d1d092e3dcc76681b7122a1bdc81b86db0da622146fa81690271004e7b78013017a37d2009c11b01323c3c23b8f6b0236038c0048e97008601ec36b876b08021b343a583a90026000c61a9037080202440048e9700022dec73f843b1e1e3d9c7b987fb119a0a747ba91231ec102f61f38e5d02363dac20084771ee2002474b816902b23c3c766892d035202f436c411b88ee002474b87c51ee20f9c0b48e5d1e1e05644968ecd0dba1be45cf4057823600047b9813b234a015a09dd02d08ee104c00083e71ede3974071840302763b348d280fe8277020c0048e97000204040db90b9122a0a0c37b8de70db604e64968f0e80af37d4816847700123a5c01e8efb07ce3dbc07f8e5d01c63b3402b8094823734747b84113973e40dc189410f81d6074a006c001001a46947b7800d06e60ed41fe8df500123a5c01e85371aa6044c0de810f1cb9044e0068f6f06e63e2c7ba83b501ae00046a986190c363d8408784ef05ea1bb2087c3ef1ffd003629b8f6f1ed23dc4087811b034a3da429b8f6f00123a5c8168f6d01120ffc0b48f0f02b203b41158ecd1cba019c81884f103aa42ac59487090e1e1d743b5800d085616a42ed861915e23dd2087cf711ed214dc7b7810f022605a46fa410f9ee23da429b8f6f1e1e043c08dcdf50227017c11b410fa05a16cc7b48f6f1eda0ffc04480ed0a6e002474b800100ce06a41158e5d0116075485587090e1e0a0c3ae876b01b20034215841b0bb63dd202fce7b220e237a004cf7100be3db40048019096a40b202fcf6f02c637d400483ff021e3da402f84692191002600c81631bea14dc7b58f6f0f8a1004074810f1ed2002421385750ece1b444428e5d07de13bc8a885a2821f006429b8e7b220e1f4a07fc7c5092e3dc206fc41d01b102f63a586f50752004c09d409981da4a9202bd1bb035d00667b8811b1ee2006408781511d9a06a406f84b70002058c6fa80bd1ed20104032811d1ede026473d80c70d9a1b3c37a87470226015c781841f12a603fc77d8139010a19940c58f6d07d234620c5c74306da0034377839507261acc2aa843320ee0b5496541139ed2044c7b7410f9ee2058c6fa80bd1ed23dbc08781139b523972087c099032a3bec0d38163021d037e7b880bd1ed20064260815f02c63c3c6fa80e50082169c30c811300f61b5c3b580df1edd044e7b880bd1ed202647b740df81be1f447b940bd9ee20064089815f1e1e054476681631bea039426080bd1ed63dbc3e2840116f611fc7b98cdb046a0ddc1bc83751f0e3db426191c307f6242c0e387430a661d8c20e84291eea36c43bc41139ee2058c6fa81131edd046e0af8f0e82273dc423b80bd1ed6044c7878b7b08c5044e0af8f70817b017c864801980323dc205ac3f3227e1d4a00ccf6f08d23da404c84530962)) (q (ReplayFast.packedGroup 6 0x322c4b3414d8c7e072a085c10b0299076e32b844c83af070c7bc41d58006205a0e7c1ed03b5072e31c83808393070c40441b994b2260c0dc8a9b0c9a3ce452141b9930607b454691ef03e9069e0ca864d12ea067e4068192832b29845288a35046a064c53181f50ca642043ec879b0f5a25d424e81c314bd064e56781931802067c4ea4193834e2e242e88c03210227546da8bd7032a18f40dc84f9032621345fc41b98fae3fec601908920ae0cb486f8bf083630afc489883d229e2eea0c9c1931805069e4ea88971802067e32681959e722b3a0c9c501018e13e449b83d8832308c40c5c75b1ac200020c4c76f0f0206820bfcc0b0bde405c46986b082eb3aac3458ec081a308c4039c00100db200415340638bba3e72001c51300e6018c03680031cae0772001c00302ea01b44e5400381a201cc33792b719aa000c99640d181a2057c581407380e62c0a0bac4e50a2604ee25f854880e704ec039817f02764adc2fd859680e709dc28984e502ea01ca0bfc13b04ee144c27286ad02eb190471684dc8277144c2728549097e1672091c01d14a9046e150909504f5044623f8608820f2fd40fb8c14820b0b5c57441038fda18a207fcae11e9903a67cc8f4f04a2387a065c5431ea5026e19d8364803b0074111800789d2173c065809b000e0f5c7168d691bd1038e46a8a3081c3291c58c4007803a173c065809b01c213a41fb8d1501e603d4003920f1311001e2e784e907ee0fc4065801d0136038468a80f50c52038c2c7857505ee1d4c34a838b1a8e32c469d8d43000e34da072c6950c7a0c8a04dc5cf09d20f6c5758ced02fe2ac48c285c3066a062432285f309ba026c0fe40e38b9e0fdc42d8d1481c3061c2428b608197032c1ed84e90b9e0384716801d0d2a18f47268a7d04c2158c07190091311038e71484e90b9e032c1ed801d01c21a5431e8e4d04c238b453e856307a63ae41eb863d14fa0c945d980e30e222622071c63d1c9a007c01881330c1e186431291270aea16341cd8ddd0ea6262473c820b05da2652070c4d91c59032e2e784e90d2a173c704863b031e470c00e831f09d2173c68a80f501e63bda00ec5cf09d2038400e900b0d2a009c065828104f602840028628819700742e784e90d2a0384065826f1c11032e013863d1f0a173c13e832301422334314401d81c2173c27484d907a6007434a863d004e29f4192832917660284065401d81c20f5c1e984d90122173c018801d05be371c53e83291766234c05087fd0501038627484e11a7238b427485cf1a2d032e2e7827d0502377412e8700817b17440c384eb25263ac431e80271c1a437c49d8628815f13dc2e983de815717641cc409984fa0c7c0cf4097911e080203ec4db023101ee12d8339064d01e62aa8e1080bf070c0fa405d8462000202bc62722a101464d985dd135d004694e9013003a01440088172802738a4622400d801a193456d8f3913c900366148c2f001a07d45ca400d972a30bc56d8ea115b630ac00683371cf227940c98a69185221642aa8de31861003661582e711ce23ac616800d1862420493a85d90fbe08b47fe86c503720a2430e840301de0cca006cadb11da201c1a08d270ce6279416b81cf1db61bec64e400989d60f72001c1eb0a2601cc15586ac800300247b9800300023da403e8df500f63dc405e90370da639ec7b74009800601f403d8009093e123c0ba40039ede015c7b680011ed201f46fa83c51cf6017c36686cf0a6e1d0c07182350dde3c5c7b940019ee201ec1b9800108ee0ed47c582a300263c3c0aa807b08323dcc03e8df51ede03a47ba83fd0aea002474b803d00ca015c7b680891d9a06dc00680031ec2186c145832f0e3a3d9c3d3831f232900360db807d1bea03a47ba806500ae3db40448f5f25ba0a4498686e70f161d742f58509079d000e7ba807b08323dcc76681b700fa37d4074857500123a5c01e806500263c3c02b8f6d0112000c7b38297065e18646c3871b1cb9000e06b835b10624bec7858b9a8003000c006807b05ee3dd47b8807d1bea3dbc07480571eda102c0048e9700ca01ec0098f0f0112000445484971ee63b3405e8101036e1be4837828d060e0a0c1458f671ebe3d841ad8cf3058a16b45c04003801a3dbc03d82f71eea0dcc03e8df500263c3c02b8f6d1aa60a8c1da85910b0e10647b98f710196000c2cd84bd2192055402d8ecd1cba06dc837805d052e21041ad8f66801b01ec006807900124afc03d805b219101ee0098f0f00f605547b8407b80f601f6009807d1e1d01ee7668f6b00ae3db40048e971bea00f403d87c5012e121a03dcdf51d9a3dac23b847f1ee63dc43e280131e1e15140e080091d2e00f402b8f6d1ed60dbc2038f6f01d201ec36686d70e961d0c3b5888712160f3421485d709864a2c7ba40978ea21d5481b86d7015e2452009c0131cba025c7b48d531295025e0098e5d012e3dbc29c80571eda017c36540979ee23dcc04c8097002602ac3e240bf8f9e096439240aba29e397204bc0091d2e3dcc07f8df5007a039403d86d70ed61b3437f80991ed63dbc0098e5d012e3b340d48103038e131204bcf730156004c72e805b01163dbc04b80c701323dac02b8f6d080e0dbc0048e9701fe37d401e80e500f61b343a583ab0cc21b5c3b5806b011200046a981cb0206069c07081ab1df6) (q (ReplayFast.packedGroup 6 0x419c80d929d21060044015819300e6046c065819100d9032e5488a7104922a02039c02b0d1a0a0c31f864320ce406c2e380cf132901b61118019210601b403980e280db00ac008801920ce406c94e908300e6064c5a98b7101fe2d8a015c68d0c82004414180190ca218fc321906720364a74841802b0b8e033c111806d0196087480d828d153e2a8c55980ff874a14047ac924f1eb9032e1468aa680db032c4be82d112f2069c036855301fe236c1fd8a3a80db154c53c8a8711b60fec53f402b8d1a1904009801900a2190c833901b253a420c015806d025234143e0412980da420c80d90670d1a190c028801900221904009802b0506194494e813114de2a140948d05001904c609880ff12f104c651c857d1481032e0f08a3080db420c80d90670d1a190c028801900221904009802b05064a74146806d16fa2d742db8d05169901b610980cb16ae04c403640cb8afa269a036caad1ff22d22015c1a700562d0c118818b15a100ae10e92b90f461cdc1728535168d004e00c906720364a748418013019609dc151819300220a0c01581790a8211ac79f822302fa189c2e4806d0e521e9c51e80e114e209262be8a8a82fb4a748418277005605e4141854108d6454208dcb5316e22d8c2be8b6c8197004c085908316de042c00c90672106015e06881b88027042c841805700262abc08580572106004c449901b16fe0064346863f0c86419c0dc821d019e14d45bc401380ae1a34328901b253a420c13b817d01961d6c15f85d1023607843d38257002507865248a4f01fe292a0bed083253a015c13b90670546088c0718729153d015e028838705a200642a9810b0d1a1944321864120364a742b588d70f321e8c7fd87390e6e0b9410c821d00ae0cb4178817d03c2291c76a84f71e7d07865168c6d070a1c520bec32d00321a34328863f0c86419c80d929d0d3a1a7c2f0847b02fa218451c80cf14e905f694e9083234e294a02bc10b03720d843ad805709ee25ba085d06722b102ae1dc83bb006a092200cc0190d1a1944833817d1506406c54a8a3f253a29cc07f81b90a02212c8418a4d0c7e190c0678a930ab602ac9258a4481ff140441a875b03a20cb4579401982fa1a34328863f0c86419c80d929d210600644488b5516ee2dac5b28aab0a0208740678b7325724c243cc8b751ff648343ad401982fa0144346863f0c86419c80d810b043a0b94399879f2572006449a8b09192a033e0f08f7b18ea45348f940198216087402882e50e661e7c95c87350eea18c43f780190d1a190c3209067203609c491d80cf1642328c61d8c1908e22f7426540cf8216087402886310fde0b9439a87750e661e7c95c8271247600640be90670d1a436c6c4832d051e088c56f80cf01fd0a3e10e92b90d1a419c1478ff918710a3e32191f284e305f4346864320ce406c94e8c6715de318c3ce827120f61f1c27589f684e30cb48f9410b803205f4028868d20ce406c94e8c8f18ba32842808fcb20522f749208c32819f2f748144019803205f48338fa50c66265a00cc17d20ce406c94e90830c9a01b413b8ff904e234643fb8f390ba60fb4085852b0f8e15040bb87fd050200641ad80cf149909c60be805120ce406c94e87f704e1006600c8f4d049a3872138c52b0f8e3ab2055ca9503722a4c0558a888197193494980cb106905f63469067070a2c1c4cb4011a1064a740f9817d09c61a2480d929d210600420bec1f30a990146028811d20ce09c40be8a0f03ef13bc0f9868882fb406c8338051023a09c45118537023a09c414880510d1a18fc320906720364a7428082a7051e10c451081f70bb2287c0be9186851f419c028828f023a09c44f342a78a02406c00e918684e330dc1384291a53a419c028828313ed09de8d3892306cd0146833908300da0a0c13b80510d1a047432080010462455c4bb427784ee014480d80730506261a039c23120ce420c039427784ee047480d929d210607cc8118689002313941b183670c5a004213bc27700a24a74148828313e90a46833929d21060a341418978851b08c410e8001048a3d2a141d29d21060a3213bc051086209dc0d387a9032509de0288431253a420c13b8283051b0794595896b06ce03e40084283941a1ea44be42778a021df425587f50ef6436c3c88cfa83ef14046c488030fea04d43ca923f02e5014694e908305060a341488277054e269c4d9805103ee26aa028c283051a420c13b82a7253a269c218906700a204740f992d3026a1a2427288030a1226a2153c277051e420c4d24277851a09da148c28d023a419c8418271135d0a3e3468641023a455a146c11d051a1a343209156851b420c1468c3713490a36346865120ce4a748418c3712e226bc4d389ad13460e941c783c68507406c8418283186e26da141d01b210626dc13bc11d04e34a748418b2b03ca31541b38173053a03e49298b0b059107de28089d30bba07dc3f7879b074e0b8c91e426f8ce63ac41a58b231cae071c63286aa84c33164812425b961e0364355829d0c5108fe128860c847b09447a34237853e1c4a114ce311c31084e43789aa805700c40158397106d084621192e925cd032e2a380ca8417095c1dc41fd89e608420fbc4230a7506e64c181b91a8a19345468a9b00de47ac52c41f1a4460f52087c1ab021d012627a80488397) (ReplayFast.packedGroup 6 0x4da12dc005100909260028866848b001435f4221800a1af210fc0052509086e00290b88427001435940bb800a02ea103c0052131078620e86a70e09075610e81a683a7146419840cb848a032a0e1cdff0b4506fe25e801082a7227455d8697019a17440e182bf255a400c2fd85fd037e074c0f78152837f06fc1a291f8839f067439e81cf03a6174433380c304b5074e46980d90ebe0284407805319c9073e46985d11cb623443588e290502095c6228ccc833b199c0e284a30706075404092bb037e2cb406c419984621a2c00040cd833206740e781d303c2033405241e18c9a20344df41d394ae299c066c0cd031e199c1b885bb15f1073e580819d833203340ce8c23176206e410e89110cfe313a0cec19d14ae0664533818f0cce03341b885bb14f506760668199014a087433f819d03871cf44df419d831e199c06683710b76244462441999ff2063c333893d1575033611a818e810f0cf404380cd0641063e5fb8a7f031e323434287d90f3631fc10e92b9190e017c5da418f831e12f461384b718a629fc3b98c7e831f00445da411d8b7a0fca088c1a90a720442072c17d0add02ce33385a481630d0c10d80d8814b307410e88e5014a30947928b9315b2307c4f181f5038619dc16b8c21075e15546f18c26814b193456c8f3913c502265158a270bb228ba043c33d0a7a097c4448c89013a0c9c0e38604810b097c28740818ba20284130400f89ee172c970857b004e0292002c0050d0a003c3ec87ad0102021c00e87d90f5a1e040028085011202c48f2805f124e472c71488f681630214044891f239638a44784087800a253402f895e81031f640078005016207d40598087023a213c0408949067a14f412f8c9b064e0664072411d8fb202cc043800503ea1f5c7fd8081111a25244a8865904be208c08e832d01520bba08ec69d1bde175471b85b8810f00140fa87ad0112021c2da878d23fe16e42ea882912a102ce00281f510d102c63ec87ad001e02c48f28781010a0224059811d03863b0c49391cb11ee09b483c888b1271047600787d901621eb48f281c3105502ce002805f10e102c63ec87ad0386252405891ff10322542007c00f10ad02c60028089010e397a007c0b3001e22dc0028089010e04743ec87d70f5a3fec0c788bf0b6a22cc6e1832d1ffa37bc058418f823a1f643d680b3086e22cc8f288ac823b1a1400240b390ae22b4002887f0cb20774042808901721a043ec8781001222948e584cf113e10e483c88a2801f0014456806f001e204427880810166172442b8947033a18e401387b11e4e47cc04e83468167003c45685371022001404280891166479442b87af0f66353c3ed8787113e42048e581e0801f02cc00788ac816702cc45988ad257225548f240b39156204400288ad00de215c16b8c43001247cc45f88a5065a38e2007c21d107100160078005102102c667885b881071a8c79c400f800a22ec041886e800b00140fb800e815b13bc68c4083906647f2007c82f000a020400788770106258c28586391ef602662e6825f043d020e43b800f065a001427881ed0112021c19e833712da225432f8e0112d2174415f8099013a4bcc1318628801f00140f68087001e25b443b91f912d221444a7821d00f61f344b1407b8a1618f48f9400f800a13c4040883310ee23d42068504800b02040428089000a01ec0418929031e23f48e587830ee2003c41781e5241e21dc71282bd056e047491d8cd71231003e0448085000a01ec0418929031e23f48e587870fea25b40e7800f123222c444a865f0d36175457e832d105e079443b8c8923f2258c9248968801f01ec0028083039e02240428929031e23f48e587810f1e1e0c3bd8771086602b400780b3016216bc32e86b5208e13344168da716360efc0e9870b0e9e1be41d587bb0aee474a0e7c00500f6020c49484f909f613f448c86bb12d9063e002807b010620cc6da882e810720cc041864d200e207a041c8331222193404190071039020e04083171222004425e8083161a1e043c78085031e240463791a8831f10e44888011097a020c3c187710c9a063c0cf8814831f115c6a288228107021404491cb1fea238a03dc005127e247404088b9128601ec488890680f70044042808909a21e0c3b884bd119e0034707892e800b00144198d34800b063c4b1882f09d600144b680850112047c0c38ec300f618d444a865f010625a49498c570c7a348453e84151549020e0c3896d010a022404180870c321764700832d0152088419384791ca5063e4178081089e061c43b825f15ee487443e80591b49001644e833d09ae2f044178187031e10f49028525064e1aac00281cf0b7a2d6a0f0c8a5117e000c45541c1887e169a0c8c65f0bcd062e33886bb067a147c294852721da2c445af8deb03de483a0bed103050105e64e581318172270a094cbe1006d046e56b80cf006d042e15f85a681ff187c58a40e387f2047a06fc1c101bd033e10482071bbe4112065c2a1100209ea039c25d0645004618b801080db0e6c02d880e80af112c08c4051a39e088a015c21d15d9006616886630e721e9472582f30b0210bc09a8cee80271a1c5e840118032419c841810b0022015c00981f3169d004e009810b210600445a5929d16b2406c5bf805124822d9a009c0130d1a190468240118032))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8168e6107e1001e00381490016001c04a807b0c6e18f418583571c85002e0038149000e02540058075062232e203ac6910c9a469c2d3914f1bb9002e31e8095000e02bc326807500160c440b78d3d02164362057c35d06b6487a005c07b0b2a08cc27c8007012a163c403863d0c9a042c1a680e11c7a47d2003cee5012a01ec2ba84770c72193401382bb0586088c72888810c4a02bc1ab835d1e3602e462583b301b2051c005834d03ea0384326834d044642043ec80070ede1e0405e400b9a4a351c6808d3f1a9a34dc202800a817b1a443278a3d15ba2bec846838a817302541ab863d05420c8a057c07b00b2189472886390c6e36046bd8d7d015e16646bb819b078632e2057c095004e088c69e82c31102038403d83b3091e35fc34c85ab1ae5025604a80af004e3b92057c64d0632088c3bf8d3c812b02545508864812b18f404a829d0536080a04ac2e708ee3b940138a3721f6088c83682c5159a09a406d8149015e329c6588caf195601140d48fdb012902be772802720da2b3451b8269029202bc87d82e70d2202e46998165084a262205cc22321f611dc05c8cd31a0204f46a486f702ca1b6c4968ce8817318ec02c8acd146e18dc327838b1b8204ac0b28d9f094e0f148648d8e815f0164111864f1af632e469e83c5078635d46bb838b06e6132204cc09900b1028e6bd8099878635da03dc64d0b45016602c807b03ee02e202cc05905ce02640658b86813302640828c4c8133037c02c80a301322e12051c05900f602bc0dd80a2815f041c03d40a3814602f40f180c7015e064a05ec0bd0b3601ea051c0bd00f6166c02c807b0146041e0dd89b8814713f406380bd19e202f47a1805903c6028c12f8dc3013a09f419686a0818f037c02c8193046a088c3f880c6820b026402c40df80b2026406f89b880b3028c03d8d3500f602f40828317032608d40d381bf043a2444334864d0f8614ac7a692a90ffa095c239845116d2089c70e8059181239a2082c9b9020a39140874105965e2e1c11a8b91017a064c55a82d10cbe04143988106820b04143c180df170a10cc72386c107921e640ea8571070e1d02083c65f156a04143cb91d303aa115417241058aa215545c6800904021bf45c285d507923a12057c0af171902f605e8b8b046a02f44eb807b122201ec61b80bd13ae01ec18b80a30c9a3ed431982f8819701ec0dd8b40817b069c08280b900f606ec4d180bd002215d405180cb033104160518ed100f5037e051881300f503462ba80d0818f01ec3368ceb062a2d4429587c31e9902f603d85750b4230dc4c540b980f619340cf89b8814701ec32685d3033e262a04cc1bb00f701ec04c80a30b92225a051c07b01be1a143eb8ffb0fb21e6c05e81050d2e031c04c802304be064c0518dc3013a0cb4474862b25b5028e05c807a813b02740518dc305ae0d1c90e8f7b030a09ca05ec07b013202f455a4105989a037e04c80bd00f5031e03d8099137202f602f8192813302f404c89d900f602f404c898b032621b44dc924504aa1a143ec87ad1996301c0f140bd80f6064c34287d90f3608d460780bd2571026603d81930d0a1f643d6879b128a01ec0c9886d0d0a2e3476182d717e61c5c45880c6801f097c007407b971e277406f81e300f608d40c98c1501323034057811e81332374569825f0b9a0f4404285a280f714545a2807b067a305432f832d01be078c46e8ad3034e064c10e8e3b0b46303404c855f1ef501ee11a9217034e14545a281ed09e2037c0f18c150cbe2b4c03d81930a9e303410e84b50366041c98440df81be2e3c19b8cbb13b9037e56985d101be2f6c6da89dc81bf08d460a80df17ea04145fd84fd15a62e3c15f8b4505a2197c0c984330b462114606855510360cb411789dc820b064c0d3821d168a0b4456985d1046a305432f80df17ea22f45ed84330b46211460685552335037e00e85a6817b08740ca40b980de064a03cc0810172037c34287d90f5a0a3c03c40b981020a3c33e80b902f101e64e38079138502e621b898881070b748314081912e020406f80830171020644b8c43112e04141478081017a0d2c137908f1a5904161478ff70103020444b40b980de0a3c55f4081810202e4082835106a607940e284f10a3a0c347c2802703d603647df809d19c902e633e80b901bd0416040828f18864132040c28f0102262205ccce30e7e168a040c0b9086e020405c800303ca0d2c58886ab11f6163c08240819f0a02e41a881e5038a13fc1a980030102036205cc0b9051e270a0f2c66f0cce168a06fc28f03b902ce80f80b1913a0cf46fc90ed03de02cc05885a281670cf487681ef03ca07cc6fc82a701be190c77e9041118206340188267052202ca06fc33d21da3f0c3558b1101bd0a9e21a889d0b450a967ea86ac85232c3c5e8406d988a01b2147cd2b112e0cf4847421b836e086a146c16d05b10a0e486862884ef0b047434271a29e244a136c2a51c42185a131cba504c607dc2d142638b4619346a289f6839f2e5c0648b9d0d0a1f643cd8ab7137602a40e783870ae64bd410c88e91731073e6028ab6821f03245ce806f172d032655b864d1e7226ea05fcc0b0c9a03240e740bb83560a24087870d0175001600280be816f001405b4197800a065a130c00518e50966002825884bb00148584137800a) (ReplayFast.packedGroup 6 0x25ec10e89a902a6063c32f8e3b140e173412f8dff0baa1a743df87ef08464ba458f81cb001901d64d4897b062e0342032c9bf0376282c026ca03137e0a3c02f818f140e194c2aa912d12f500e62b3803104ca0b7404186b71bbd002e1738130800f3b9400580070d1e18a2005c0390016001c326816d1ade168c8a78ed30aea163c6708d490472356a01cc6910d1e00e46bb82f70b1a21ac1f840399af6016401c83bf1ae900e600586910c9e1a3c02a839b06ea453c1fb400b8016331403a8cbf00b200e465e83bf198500e60058cc500720834655403980f6193c0058039009a3af40038ee500ee163c80140398aea193c0038cb700723b94347805b07ce18a4661839b198210742fc858f012a0ffc12b8cb3196204dc0d281a911a232ba026c64f00163af46538007196e3b9430c868f19620a0458e8287050a0a2c6598cb5199217b4307400b8072193c005841900ca01d46c78e6106e614bc6708c45009a183203ac0391dca001c347848f050501960058059078a00e477280070d1e18a425c8d9e801701640058065078a410a032c0af00b1002e0518d97000e35ac073864f0d1e1a4409280391dca19343148d9500ca130423b84931a1a002c1fb8d9300b60ffc1cd80352242355c12787190492360c0d488cd01e634ba005c64f1b2a3b94003868f0c5235ac02c803906ea0f9c04c8c4502d6002a032cee5000e1a3c3148d6b0c9e1a440928059007215140328d9306ea0f9c622800b81fa01d446682510015019601c85451a5e14dc6ca8ee5000e1a3c3148d6b01ce193c41b8691024a019430c83c907fe408468887670eca1d8c1b486f90eba09641e583cd1b06130c2d488cd0d4e0734081809f031a11dc2498d1f035e3432051c64f0d1e1a44092805900723b9400383c31b3e028c2a29003017234446ce803506d2101c12b8d471a62001c6b68eeb00ca00e4772861904a204fc00286cd0daa36143a1872b119a0aac1e684090ebe16a41338d64817334c40038d6d0072193c1ba83e7188a03f46a388cd193e3612051c64f00b20f0c6cf8039000e193426084931ada343c0518d9d06ea0f9c6228cdf047e351a051c0590786001c6b68ee50d1e18a423b840700f6163c0518d59034a0922051c039083a3b942fa801d0a6101362ca8076807302f40038ee50d1e18a401c80b9018e028c6cf849702b60132051c059000e3b943478629007202e406386370c760f1406582f70942056c05140cb9b1e125c05740c79a1e08cc02c82f7078a342a05ec0391956083466240b980723b94003868f0c521a44326864f121a02e46558cc51d7e130205cc0590d22193432781410982152c0aa8d0f07863432057cd8b1b1a0f0c65e4039826a3b94003868f0c52193401c82330b1a168a01ccee5000e1a3c31485d5015e086495482230ffa095c8958f8b017202f406380cb01be17bc01c40df8c9a27f201cc0070d1e18a42f885ed0c720a6431b863d0c9a18ec6e9885f00720d242f9826d0b61032e3268c5f000e1a4431e868f0c7631a43e48607079209542428fa909ba09f4054818c818f04d42ea80070c6e18f403c80c718c23ff44fa832d23e60c3c11781dc818f04d42ea864f00f2031c7fe8685183627fc003868f0c761f643ef876f0f021cb463592150342063a063c6370c7a0cb4187806e817b001c77286191b42331c6b88d991aba0a1c1e18401049e19e205cc0071dca1a3c31480af04ae3e2c89580b91b42331c0138d988173019c0db847f1dca18640038d951ad632fc6ab809508060a1c1278206815f3b94003868f0c52175432680af017201dc2c7929502ba09ec05e834d00f20384116847f1ad6094465f40bd9a9611fc6a140b9826a19342d180070d1e18a42ea864d0bda17d42fb85f90b1e016405c8847151e2a446ed8a811ba625fa05cc64d0c9e02e453585b7152d02e631b863d0c9e21b4187832d1ffa29b40ed8a98815f3b94003868f0c521934327807b0bda17d42c7805900ee29c453b8a6514ea29e41c7892a812b001c77580ef196d01de03b80951962093c69b409584a2379203bc007196e34ec1268d5080eb3c446a3404d81460162013c3c300b1002e0038d6b1b061f9c66e4007800e193431285a6800f19342d1800b00b2001c31c86370c9a169c013822300ee16641ce902d00ea33246618cb119663304205834d00d20a540fd807901c2331465c865302b605ac0b28759195632bc654836d009a040407681a904b901de32685a7004e18642ca80750446002c00386910c9a193c6648cc3196232fc207834d00d601e466280e1197213040ad816b0a6e32ac2a58caf09f203b40d480950fd5002e00380770d22193434785a7004e002c3764077800e193432780af1b2a365c2d384c10c32009c31285370446366c6a18077080a00fc0de40af80b2001c348864d0c9e1a3c1e183c11b3e36342d384c1004e14dc111800b00ee351c1fb834d06ea35ec03c8cdb02d6038467c8d311a0e08aa04ac297048901de02c80070d221a3c0058cdf07861bb466e400b8c9a169c31285a3000e1a4434780951af6002c07a80590c7218dc3278d950b320f0414d8d8d21f648b403b83571976132401a8a9c812b03d402c80070c7218dc326864f078602549a485991b2e01dc02d829b0982079c1cd90fb006a35dc1ab8cbb1539025600386910d1e)) (q (ReplayFast.packedGroup 6 0x1a00cc019003a262400e8095178e0cf480480b30162483c3128627009e1aac35784d30c86071c3da8b26803b00748c0809502fe226200ec01d0ce6199c0368178803b3e1405785d10142025400e8e2901b21aac354834f0136033c314806100fa0cf405f407d869e1ffc2969163014e0ca413583f3106e02e403e8102814f0c6c08c827f014e0b3a06ccf85015e1744050862500c2155c407827707da029c1f480d90ffe0b3a08cc3ed1d7a09fa08bcf1f0d163cb206cc0d914fa2c3a06cc6a90d5a0d3c58740cf831a046408b905d01310286847833d0142166c04d40a18b36056a04dc0bd013501867c2801d0ffa095c0678123006e029c03083f28137054c036c09b1c520afc03680211a820fb405740298ba200a4138409ba55a0afc2e8811d014218a42d185f90bee026c06c411d8ba2013c27482bf04fa244c12b862907e6047447c409b83be026a004c00902550226004808882bb00244ce415b80122b1a0a9c009139505260048984828f002450a4141801228aa09ec009145d04ee00489fc826f00244da40eb801227b2072c009144e032600480df025502ee7db828c811f1114007406581d602ea014d14f228a0392004c00900ca00a44ca40098052002403288970052301c4e1406f9c52169a014c02900de1a143ec8059011e225c60392e9039d023e7fc802880bf4aa40474029819200a406f89988053017c01440c980521a143ec879b051e4ae407080c9005207d434287d90f364ae43eb8ffb0f5a0b5c7bb80df03923902064c01d005207d4188802903ea19f42cf867703ad01e626e800e805326240148079131213c433e80c880f304dc03c8ac913122adc0378abd1fee1a1416b8e270562003a09bc9890cfa070209acf311fd9032606485a682630cf4193412b94362c5c03a812b192104b6996800e825714dc04240818102003a092c46519b5043e2c485930131000e25f80030022043a08dcc191311043e3918988821700444c4400382164aa400184bf0216095c0878ee90836153433385970d59043e28b915c800712fc0878109021601845a7810b0006089c10487fd04ae079c08d410982120162087c4bf2036059c5a7410b897e042c08780fb169d043e0858237000612fc008819d0595042e333810b04f239f4259810f0276000c28d81d2821f042c73e84bf09123cac085c4ef097e12cc00186670a92146c28c810b01860cc42bd80030cce152428d85191622042e468854e820f26f427b80d11571001e0038dbe820b001c24c4103800e07fa077c007199d03b60038c5081cf001c81940df800e2032068c007203903360038cd08197001c37840c9800e255a063c007030502f60038f388173001c8b240af800e4a4a056c0070e050296003820e8147001c1bf409d800e42fa04cc0070c9502160038d448103001c98e407d803e00842b4407789ee013e0038694809b13a4007400b80fa0ca2004c04d00122cdc005804f20f22e8a027c04d166e196402c804f176e1a0c3eb87770fb21e04005800903ba04b403b81f1001d01de27d84391fea421c39d83c9177e240c5e1404f809a2afc004804d166e12ec0054009809a19f403c81dd172e05e455f8009009e003c0c487d8809f4204027404d83ea01344ca8065800e45cc44b404d80b201d402681f5141a0a3c0fa8a1d21021f843ca87d71ff6174c4d68065001e24cc57e90e703a20cb48fc8a1880cb001c83a4063830e003a026c67d01520b846a085a68033001c8b9400f800e003c032804d00b200643918ba9084645cc5d8401980ca2eac03b8bb100b2019452b800f00c62cd404280c9071e020433584b70b362eb42a98231192600643cc408580c6019459a800f009a30642cd842f0f522eb2040c00700ca2e840078153031e01640268ac30cea2ea203bc065175602041c38076810301940078059009a3b64064838f00ef019452b800f02a6063c4318baf009a087457182ad18e22aea032c00f009a1e140324015802a0162032c0071a8a0132031c00f0376295c0318bad00b2003c5ec831517522eac94b8153043a2e840c7852b0a020e947de820b1e99018e5d5800f00c6166c5d84063801e018c5ec8ba880c7016430c800f02a6063c29b842300c62e847c0852b00ca032418a807680c7295c007804d00c641e4064406380b2003c0a9818f043a117c5d788a7009a08441568abb013a3c9a007c04d001e063c0408098801f0214051800f01321a143ec87ad0f36194c24e804c801f02142d38063009a229c0078bae8147018c5d540859576018e031809900be001c0428eaf0132018c34287d90f5a1e6c147818f0ca6013424e9173190502160038eaf0132018c026808509ee255c58040858d0a1f643cd8eb725722bfa031cafb01320a3c0c78653014a31ec34087d71ff6018c04c8653009a31e493a9213055a0cb422c406381320a3c0c78921009a173412f83d1010a31dc0518d9100c5029600391730099028e0038035003e0264147818f009a017c0ec8c77065a348c8b98c7a813f17540e14099800e01344068c7c812b001c240407b871e016203bc4bd1f9501d6003900080cb2b0c066404d937e01345058317132226fc032804d1416280c03a8a0512f6166c02c8a0900ee0cb41b082ad015a3fe45008211014901de4df804d141626440328a0300ea28142cd8a0900b2) (q (ReplayFast.packedGroup 6 0x1a3400440b3801a2f4a054c00d1795027e18a8008812f00344b94089801a041a043c175001101a625e800880a300340e7404b83b2038a020c00d23f500ae01580691f7100ae00680091f8a12dc8168051000200ac25e804b01ae03141fe841921823f1c70c8de11f62010404382611f2a43a41f940879f8a06dc0d6808680d30024015804b018a43047e284bd073a3af408e404b80120144000806900563f1425b84bd1d7a095c7d883b51f7200541b5815902c6453c0b480531dc23aac7338f21044e0404025892d03f205aa043cee102aa3c82028c00900563f1425e805100e73edc2ca8ebd0029014602882050b4100ce23f821a805700cc0158045801a28ca015c009001a3d2401980451c323f1425f8a3d096e08a4015825100023e5414d82c7058a0064797807301c101167e28163229e05a4233838a80673d247e280331f2a0114733823f1c3205640b181691dc23aac79081a904a501168a78e19027e1b3485980450b4215d4043807d0001021e2e98595000e0472022c0091c3204fc36a872b04a20e3430c859b08120acc7c48287252a0002019c00d008a399c8a780f5010e08a4000829b00660b2a043c00d0012453c7e284bf096e00cc482823700da0a7414f885d002500ce00480a91f8a12fc25b80190b363ae400e804d07d200540f483bb0772045406a8033114101160048f491f8a12dc02280870b360b0415c808902b2058c0b491a720263b847558f211f62007c0108101125a090c1dc86d900023ee41b5821e811300247e284b7097a386430682290002090c01a8eb30111021e0048fc5097a025c70c860d045200042d0859505360474043803f01a1025e0068fc502b2058c0b4874510a63b847558f21053a2cc48de408fa52e0022039c5011f8d00f625b8008805336940394013801a296a008c989001b002418b800901ca244400889790022023c072897700220394085802900261994008800d016603943b68777130e260428080dd1d0500a600480110219004e00880e501d625c2008c011001a03942d08013013e2652009c00d0b4202cc0728223024e025c0678a1c80230034072808f043a168400986190022088c3fe8ebd00520afc3db8ea71c261d847c8803d056a0002008c009043a004c006891100223d141518f471e92009c6f88169234e0d9a009c00900220e1c03d8013019205a40b1914f02b23c247478e591b8a3b2a064cdf102323d2204fc00d0361004e00685a10446095c01480130029003600480e50b36003404f81f71425027e08d800d81ca023c00680c90252027c4bb412980120034086c0e503ee25f2064c00d01ca25fa04bc16714190036006821d012e087400480e50191025e10c80b301ca040c04b87930d8a2654310861d1daa0ab42ec8225142d025e0048103037614fc0e8836706c60cec19680b301ca26544128ed5135a0af40c88097142d03260fb8a0c801b0024072808f02ce03240068911141a27cc03d8e55208d03260868009011e03940648127013e24444f04127801224444fa40c98206032208dc0090b36023c072812713d6046c2188a1900f6266c2ac8bd50baa0804512412781660394516411b801224444fd410d811e02cc0728a1d013e27ba085d04700f625fa075c1bb0011039600481f70109034e2cd8008819f20d43ad81d1065a48da064c5010fd21f8c0b8409f820601ec915878f0e4102766dd80271d51023e0df800881130ee400a40879d660902040c10b001101be09a8f5d098e3be2004c06f001101e6047807880db034c842400982ba0434093800900da1734064813d04be027c08d8089026e197c0a380eb0b46157c37e83c91d0a033a004c00905c6032408d815d024e079404391d1067a062c0408fc301ca175404e81c70262095409740098236057404480c9026e0b44075814925d60022093c07502b9043608d810d0192050208dc15b02a5021e2e692c3010d02761ac82a503d100fe2e98ceb0b360c545ec8ebd106e19b427b804d07c60fb473e89090376219442083590aea0b9c8e082d71106027445080d9022a1f5408780270002399401f8f468113022433b81bb0192020419b8e7905ae0c44441830902862282044c31103760cdc92280c91cf24a5419f830502862284040406d823601b405e813d011204a409388b1027504a605e814701ca02f409e8129026d04be30380088253040c10a8080824f046c73c817b0b5e020208dc0bd02a50436036815c80bf01bc2578e6d03fa110c25785a100be053c684405f895e004408d85a100be049c09784430cd60ec40bc84a5025204340568f9a825312bc008811b0b42017c1d88127025e04a20bcc4af029f053c94e411b895e0044221811a823b3ec470c811d1f710576064815c82e3040c363415b817a056a0b6c329064e07341664115822a3f0205ac0b502110416082816b84261b620b3c16703ee01d40ae4167812a1c8c2d341159f8e131c77f40a7822a05c203cc0a700f1059604780a708dd01661cf805882570e8c02c4125877e016208ec3c100b104661e28058820b0e2402c41038846016206ec3a500b103662618450801f137c00740cf87b6003a05fc4d5001d02c6275800e814f139c00740a38896003a050c0a30209021e00c808681370ddc092407d84963a72030c00310dd00fe01f80dc809f00645fe401d84ea) (ReplayFast.packedGroup 6 0x5a40b1814d05ae220c09b830b0612381403f929511de4bfc018803501b204b4291800b11b1007e16b80ec8037001408a800302aa0482007c09d005500160078005010900660b18169229e119a007c00300d2003a00bc0690005004e2a08014801f003c0478097020e04bc044843101d61ea40bc400f81a60014072802b0013040c09840058236000e04d800f008a04a4002802b001e002400180950025000e86092b3212627440298003006d004e00780cf02e204a47178185030e02ac00d400f825201d4002400982520022006c23d1f25001604d8147001a1864064811500263e5c007890d055200ac7dd8401001201ac0928fb3234a01544918003027e089c7918fad1c5e0012009c02b001203e48d390131f66008409286ea801f400c006c147001a3f2c797806d0032038c30080b3028e00347e58f2f00da038c00c8fcd0c0207a406a85e101ae056c072825f00c605b2006c00d04c6051c07a85010151003600b800d24f23eea006c017003e00040a380c9022a003c00982310019003e0648089022a190427c847f0a0214247719253001e02c4098401f82e20aa200bc01f002e032432181151a05007e27c8171028e02ac1dd817b02d6180443d81b900ba2dfa00dc0dd1f75006603689248013006400482a31f7500667d981191c3500260138e1a800700d406180c501b6006c02b80f901e2000c00c80d3076e01dc09f8247005205840ab801f0a4600ec053806f0011007e02b801f0006034c07c802902c2006403b813f006a03c400d80c1006200b40b28ce7114236bc2e7862904da0caa014c00301a6015c07c80c300ee091c00c80f10192190c31f802909e636bc2e7862904da085c05782228053006c01880c100ee04a40a5804702e5000e03b801b00523ccc00180570072011c01480870082010c00f80c1003601640fc80651fb239ac77a86e11f1e0c7c78290d5188d010602b802901e239d2014c0c100ae016402080038182006c0188035003e00b46d28003018a0edc1da86870142039c09d80a3027e00a404c40598062052c08681570191011e01880c10036015c01a801f005a3694001813300be04fc0254041808201e401880c10036015c01a801f005a369400180f101f2036c0fc807d007604fc02f8059024a3bc47398ebb00ce011c080892d020a116a02cceed1cde3f747cf80670352100475a81010086044409c8fe508ee01640f0825d05163f9a03ec057006a00e429140798072015c00d80351e5a04942918f28808300c400f832d0182006c01a802d1b4a000c02580290101000e001854f12b20102025c035005a007c025406f80de3bc403c8edc80df019c03e8f6500de3df203ec2eb00fa39cc8de8eba80fb0bac14981ab024a1004049819704b602dc75e909f01ba3a5403e8ea48013002478e8e891d923c542008289036a04041758220814f006c799805701e239d4032c087003e006c0538fe91cd604ac0358064814f044c77a40939fc23f747cf8f2900f301ac037c40100c900ee7eb8fd9024a3f4a01cc057007200ec0b2405f82c2051a01cc0c500ae006c279854f0182017c1ac80f100f200e42e983e50126455c0d1903d04460e2c03789928127015c01dc161007500e602b803902c2015c078801b19ce03e40be80108073031401a805709e603c41fb80930036029c6738038814f01e42328147003e00b401880c5006a015c27980f107ee024c13980c31b4a099405a80c70af101e602b84f308da11d432081610191015e03c85cb233e015a03cc05700be031401a801b018200c400f80ad014e00645a78655024614cc03c88a11a2502d6018802d003e09cc13285c080af031401a8057076e3acc08440ad814e006403b813e814f015c2d04099806a007c0168da50182030c018804102ce2284132811e80ef0454056405780ee050c053802d0062007c2b0810b003600d46d28d1301321a4c06280c11dbe03f42f483eb00ae0fbc1da80b4814f01dc2e980a701e604fa056c09f019101de03b80a7813e026e069803a80ef006c0568035018a026c1da849b02ee017c018801f030601dc099409b815a006c06081091d66026c02f84f3014d03ce00180850021032e0c48027001102b601a801f005a00c42b0810b1b4a026200dc0c5006a006c1db83b500be02b40798eb3005a00c400f83f30b96024c0518da5019502b6062803500360edc07980fb01ee16540be82231092011200dc0f702123acc00d8e290b41006e07b810901e600d4018802d003e042c75980ad0136006a08bc5cf0b4100360068b3c8013045c00441898a42002201fc03f001105b6006816c8007000c0044187801a2b020c2c00d1571060e006851080c30184004401b8012003400d417f801a2f0a0bdc00d108105e600689c282eb1fe40044171882200220b5c00d1735059e006887882bb00345c0415b801a2b120a9c00d0e89053e7d38008829300344294147a03600220a1c00d0d91008e00680228283003451b413f801a141a09ec00d157d04ee7748008826f21cc0044135801a2af2098c00d138104be00689ba82534a740044127a0e6002208ec00d0f79046e25f8008822b19b4004410d8cd60022085c6690011041e00689a081eb00345dc40eb801a2712072c00d1391038e00682ca81c300341aa40d7801a2f3206ac00d1791033e00682c68193)))) (q (q (ReplayFast.packedGroup 4 0x2fa000c00700060024034808501a600042ca800f1c56108400a400f8012001c06980010b2a05bc00c800e8003000c01e80690002093400f802b004e046401083b52382095c7a24021800601a400a8ebd1e8d007e000824f02f61e9c75e8f91023200aa00cc003000e01a40698595003205ec0158073001b009c0064019800e0014001800905fe16540a2803d0a66002e0018069000a0454005400980060064004800302b2001c002858f1e1500260018069001200bc04580910a460fca004c003000e00ac0ac80d3000a00840148009003d00a60a48153053a053a010c005022a000c12b80ba803f453c80a802b000605a40b18159003e00141738e9f1e32398c8de8ed6803f001c069914f000605a40b18159003e203c07f401f800a0b9c7478ecb1e9e3c2408081a9080a0a2c1104007800600f4003400b802a02e402d8024800f001408a801f004200140a2800b002a001c01481e9082a168408b804d009e0fdc00e81408053000c010815100560014005809d002a05540348115022e00941f383ed05ae03ba003c0050016000c00a8021028a14cc0a8802b013a055408b8007004b00ac0658029004e38740128e991b5500a67de8e650a723a62010c0050006002c034811505ae03b41858309002a3acc477400b800601a4002811502b2) (ReplayFast.packedGroup 3 0x5640a787b9014a05d2003c001024e00142c780708003000c08d8085012e001c0018009007a01a404280d3000205540af815d023a36b4015801b0b1e1654039809d01d2372c080823b001a381c70e8e15071a0a2c01940018002002c0038003001201a404280d30056003c2c68e1f00261e9c7038ebd0c36384c4f5807b02fd004e0028003000e00f4069811502f60b5c066400f800a0454000800b05b6001c0018009007a01a404280d3002600540b78dbb1d7a05143d3817b019e007429980248017001c0028003001200f40348085022a165403980151be220dc1c585410ba600fc0b78dbb05fe002c08780ef03d2)) (q (ReplayFast.packedGroup 2 0x408f802301060e5a000c001011a14dc034858300c2191404f811f0302000c02580488007038418f82ab24c100060018001000a005c759800700e2000400291210602049a003c003002e3acc0008005000e049c8908304800f00141a5800080070014000834b000600f40008005022a049c4868007002a) (q (ReplayFast.packedGroup 1 0xc3d0877500a20344877804c800f04f405e8178800b011405e809680033fe400040038022037c09e400180022c140084001826a004429b806900c2) (ReplayFast.packedGroup 0 0xa0004003805100f60004003821d0ae6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31294 : (runProg 6 (evenMask 217) (s31294,get4 s31294 0) p31294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h64 h76 h84 h90 h93 h100 h102 h104 h114 h116 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3947,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R Z5029 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1984 7),(R (R Z5696 u100 100) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,Z6821,Z2863,Z2863⟩⟩,⟨⟨Z194,(R Z4322 u100 100),Z194,Z194⟩,⟨(R Z1128 u94 94),(R (R Z5172 u84 84) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2208,Z5831,Z2208,Z2208⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7061,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4587,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5289 u22 22),Z1384,Z1384⟩,⟨Z2407,Z6178,Z2407,Z2407⟩,⟨Z3443,(R Z7372 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4916 u14 14) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1703 65),(R (R Z5588 u32 32) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),(R Z6566 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3735,(R Z7618 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4094 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5048 u14 14),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2035,Z5764,Z2035,Z2035⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6848,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4434 u32 32),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1167 71),(R Z5212 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2236,(R Z5856 u114 114),Z2236,Z2236⟩,⟨(R (R Z3235 u61 61) u64 64),Z7121,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4628 u114 114),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1490 93),(R Z5306 u22 22),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2440,Z6270,Z2440,Z2440⟩,⟨Z3521,(R (R Z7448 u28 28) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4953 u14 14) u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1768,(R Z5617 u32 32),Z1768,Z1768⟩,⟨(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R Z6678 u104 104),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116)⟩,⟨Z3782,(R Z7713 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4158 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R (R Z5069 u22 22) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2102 57),Z5785,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2956 121),(R Z6875 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4474 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,(R (R Z5242 u22 22) u32 32),Z1224,Z1224⟩,⟨(R Z2289 u100 100),Z6006,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3327,(R (R Z7163 u44 44) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z520 76),Z4670,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1586,(R Z5447 u100 100),Z1586,Z1586⟩,⟨Z2481,Z6370,Z2481,Z2481⟩,⟨Z3613,(R Z7518 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4984 u14 14) u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,(R (R Z5639 u32 32) u114 114),Z1822,Z1822⟩,⟨(R Z2767 u125 125),Z6741,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3827,(R (R Z7754 u28 28) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4220 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1060 93),(R (R Z5136 u84 84) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2164,(R Z5806 u114 114),Z2164,Z2164⟩,⟨(R u57 Z3032 57),(R Z6966 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4554,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5273 u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R Z2345 u125 125),(R Z6086 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,(R (R Z7252 u28 28) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z586 76),Z4714,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5486,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6454 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7578 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z791 76),(R Z5012 u14 14),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1923,(R Z5673 u100 100),Z1923,Z1923⟩,⟨Z2836,Z6780,Z2836,Z2836⟩,⟨Z3863,(R (R Z7808 u44 44) u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4050 u14 14) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5033 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),(R Z5701 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2868,Z6831,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4342,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5178 u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u44 44),Z5835,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u116 Z3106 116),(R Z7078 u44 44),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4598 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z5293 u22 22),Z1390,Z1390⟩,⟨Z2413,Z6198,Z2413,Z2413⟩,⟨Z3470,(R Z7401 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1714,(R (R (R Z5592 u32 32) u100 100) u114 114),Z1714,Z1714⟩,⟨(R u116 Z2643 116),Z6598,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3750,(R (R Z7647 u28 28) u104 104),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4103 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5053 u14 14),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z2053 u38 38),(R Z5768 u114 114),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6858 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4442 u32 32),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1174 71),(R (R Z5216 u22 22) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7130 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z473,Z4643,Z473,Z473⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5310 u22 22),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2446,Z6302,Z2446,Z2446⟩,⟨Z3547,(R Z7464 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R Z4958 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z5625 u32 32),Z1787,Z1787⟩,⟨Z2719,Z6718,Z2719,Z2719⟩,⟨Z3789,(R Z7734 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4170 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5093 u84 84),Z969,Z969⟩,⟨(R u121 Z2119 121),Z5789,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6882,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4482 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R (R Z5246 u22 22) u32 32),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6026,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3339,(R Z7198 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z529 76),(R Z4679 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1591 93),Z5469,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6386 u44 44),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3635,(R (R Z7526 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4988 u14 14) u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,(R Z5644 u32 32),Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z6749,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3831,(R (R Z7762 u28 28) u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4231 u22 22) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5150 u84 84),Z1103,Z1103⟩,⟨Z2177,Z5812,Z2177,Z2177⟩,⟨(R u121 Z3046 121),(R Z6998 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4562,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,(R Z5277 u22 22),Z1355,Z1355⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6114,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3385,Z7265,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z590 76),Z4723,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1659,Z5493,Z1659,Z1659⟩,⟨(R Z2556 u114 114),Z6490,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3692,(R Z7589 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z798,(R Z5017 u14 14),Z798,Z798⟩,⟨(R u102 Z1959 102),(R Z5677 u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2850,Z6786,Z2850,Z2850⟩,⟨Z3875,(R (R Z7823 u44 44) u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4071 u14 14) u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5038 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R Z5705 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,(R Z6839 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4352,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5182 u84 84) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2221,(R Z5841 u114 114),Z2221,Z2221⟩,⟨(R u126 Z3205 126),Z7088,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4607,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1426 76),(R Z5297 u22 22),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2429,(R Z6218 u44 44),Z2429,Z2429⟩,⟨Z3498,Z7416,Z3498,Z3498⟩⟩,⟨⟨Z680,(R (R Z4929 u14 14) u22 22),Z680,Z680⟩,⟨Z1732,(R (R Z5597 u32 32) u100 100),Z1732,Z1732⟩,⟨(R u116 Z2647 116),Z6626,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3760,(R Z7689 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4118 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z5058 u22 22) u84 84),Z926,Z926⟩,⟨(R u57 Z2086 57),Z5773,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z6863,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4451 u32 32),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5220 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u76 Z2272 76),Z5974,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3263 u125 125),Z7145,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z484,Z4654,Z484,Z484⟩,⟨Z1572,(R Z5433 u32 32),Z1572,Z1572⟩,⟨Z2451,(R Z6330 u104 104),Z2451,Z2451⟩,⟨Z3566,(R Z7475 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R Z4962 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,(R Z5629 u32 32),Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6727 u44 44),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3806,(R (R Z7743 u28 28) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4183 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R (R Z5115 u32 32) u84 84) u100 100),Z982,Z982⟩,⟨Z2131,Z5794,Z2131,Z2131⟩,⟨Z3018,Z6920,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4490 u100 100) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5254 u22 22) u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2321 u61 61),Z6042,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,(R Z7222 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z576 76),(R Z4691 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1597,Z5474,Z1597,Z1597⟩,⟨Z2507,Z6406,Z2507,Z2507⟩,⟨Z3647,Z7539,Z3647,Z3647⟩⟩,⟨⟨Z758,(R (R Z4994 u14 14) u100 100),Z758,Z758⟩,⟨(R u102 Z1898 102),(R Z5649 u32 32),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 Z2813 126),(R Z6759 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3839,Z7769,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4239 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z5159 u84 84) u114 114),Z1114,Z1114⟩,⟨Z2186,(R Z5817 u114 114),Z2186,Z2186⟩,⟨(R u121 Z3056 121),(R Z7017 u104 104),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4567 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R Z5281 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z6134,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,(R Z7274 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4906 u14 14) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1675 1),(R Z5498 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6522,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3710,(R (R Z7593 u28 28) u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z802 76),(R Z5021 u14 14),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5681 u100 100) u114 114),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2854,(R Z6796 u28 28),Z2854,Z2854⟩,⟨Z3883,(R (R Z7843 u44 44) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4082 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5044 u14 14) u114 114),Z864,Z864⟩,⟨(R u71 Z2021 71),Z5759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R (R Z6843 u28 28) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R (R Z4422 u32 32) u100 100),(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨(R u71 Z1158 71),(R Z5189 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,Z5846,Z2226,Z2226⟩,⟨Z3231,Z7100,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),Z4615,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5302 u22 22) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2435,Z6246,Z2435,Z2435⟩,⟨Z3505,(R Z7434 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z687,(R (R Z4933 u14 14) u22 22),Z687,Z687⟩,⟨(R u102 Z1756 102),(R Z5613 u32 32),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2665,Z6642,Z2665,Z2665⟩,⟨Z3775,(R Z7696 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4139 u32 32) u84 84),Z35,Z35⟩,⟨Z940,(R (R Z5064 u22 22) u84 84),Z940,Z940⟩,⟨(R u57 Z2095 57),Z5779,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z6868,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4462 u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,(R (R Z5238 u22 22) u32 32),Z1212,Z1212⟩,⟨Z2280,(R Z5990 u28 28),Z2280,Z2280⟩,⟨Z3321,(R Z7153 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z514 u12 12),Z4659,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1581 93),(R Z5439 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2463,Z6354,Z2463,Z2463⟩,⟨Z3572,(R Z7496 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4979 u14 14) u32 32) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1815 u100 100),(R Z5633 u32 32),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2748,Z6735,Z2748,Z2748⟩,⟨Z3823,(R (R Z7749 u28 28) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4206 u22 22) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u22 22),(R (R Z5124 u32 32) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5800,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R Z6949 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4502 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5269 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R Z6062 u28 28),Z2336,Z2336⟩,⟨Z3372,Z7241,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z581 76),Z4706,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1638,Z5478,Z1638,Z1638⟩,⟨(R u57 Z2516 57),(R Z6430 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3658,(R Z7548 u44 44),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4998 u14 14) u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1903 102),(R Z5668 u100 100),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2827,Z6771,Z2827,Z2827⟩,⟨Z3859,(R (R Z7787 u44 44) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4248 u22 22),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1123 u94 94),(R Z5164 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2200,(R Z5824 u114 114),Z2200,Z2200⟩,⟨(R u121 Z3060 121),(R Z7030 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4578,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1374,(R Z5285 u22 22),Z1374,Z1374⟩,⟨Z2401,(R Z6150 u104 104),Z2401,Z2401⟩,⟨Z3425,(R Z7316 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4912 u14 14) u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1695 65),Z5503,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R Z6546 u28 28),Z2629,Z2629⟩,⟨Z3718,(R Z7607 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z811,(R Z5025 u14 14),Z811,Z811⟩,⟨(R u102 Z1975 102),(R (R Z5687 u100 100) u114 114),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2858,Z6811,Z2858,Z2858⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3955,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R Z5030 u14 14) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1986 7),(R (R Z5697 u100 100) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,Z6822,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5173 u84 84),Z1129,Z1129⟩,⟨Z2209,Z5832,Z2209,Z2209⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7063 u104 104),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4590,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R Z5290 u22 22),Z1386,Z1386⟩,⟨Z2408,Z6182,Z2408,Z2408⟩,⟨Z3445,(R Z7378 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z629,(R (R Z4918 u14 14) u84 84),Z629,Z629⟩,⟨(R u65 Z1704 65),(R (R Z5589 u32 32) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2638 u52 52),Z6574,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3737,(R (R Z7623 u44 44) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4099 u14 14) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5050 u14 14),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2047,Z5765,Z2047,Z2047⟩,⟨Z2908,Z6849,Z2908,Z2908⟩⟩,⟨⟨Z290,(R Z4435 u32 32),Z290,Z290⟩,⟨(R u71 Z1169 71),(R Z5213 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2237,Z5865,Z2237,Z2237⟩,⟨Z3255,(R Z7123 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4630,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5307 u22 22),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2441,(R Z6278 u44 44),Z2441,Z2441⟩,⟨Z3524,(R (R Z7449 u28 28) u44 44),Z3524,Z3524⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4954 u14 14) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1770,(R (R Z5619 u32 32) u114 114),Z1770,Z1770⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R Z6686 u104 104),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116)⟩,⟨Z3783,(R Z7714 u44 44),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4162 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z5070 u22 22) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2112 121),Z5786,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),(R Z6877 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4477 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,(R (R Z5243 u22 22) u32 32),Z1228,Z1228⟩,⟨Z2295,(R Z6010 u104 104),Z2295,Z2295⟩,⟨Z3328,(R Z7167 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z522 76),Z4671,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1588,(R Z5450 u100 100),Z1588,Z1588⟩,⟨Z2484,Z6374,Z2484,Z2484⟩,⟨Z3620,(R Z7522 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4985 u14 14) u32 32) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R (R Z5640 u32 32) u114 114),Z1825,Z1825⟩,⟨(R Z2769 u125 125),(R Z6743 u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3828,(R Z7758 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z88,(R Z4221 u22 22),Z88,Z88⟩,⟨(R u93 Z1064 93),(R (R Z5137 u84 84) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2167,Z5807,Z2167,Z2167⟩,⟨(R u57 Z3033 57),(R Z6982 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4555,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5274 u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2346 u125 125),Z6090,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,(R (R Z7253 u28 28) u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z587 76),Z4715,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5488 u114 114),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6466,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7583 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z795 76),(R Z5013 u14 14),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u102 Z1955 102),(R (R Z5674 u100 100) u114 114),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2839,Z6782,Z2839,Z2839⟩,⟨Z3864,(R Z7809 u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4056 u14 14) u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z5034 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),(R Z5702 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2869,(R Z6834 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4346 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5179 u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2216,Z5836,Z2216,Z2216⟩,⟨(R u116 Z3117 116),Z7082,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4602,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R Z5294 u22 22),Z1391,Z1391⟩,⟨Z2415,Z6202,Z2415,Z2415⟩,⟨Z3471,Z7403,Z3471,Z3471⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1715,(R (R Z5593 u32 32) u100 100),Z1715,Z1715⟩,⟨(R u116 Z2644 116),Z6602,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3756,(R Z7668 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4107 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5054 u14 14),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z2054 u38 38),Z5770,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z2939 57),(R Z6859 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R Z4443 u32 32),Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5217 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2241,Z5962,Z2241,Z2241⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7132 u28 28) u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4646,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5311 u22 22),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2448,(R Z6310 u28 28),Z2448,Z2448⟩,⟨Z3550,(R Z7469 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z4959 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R (R Z5626 u32 32) u114 114),Z1788,Z1788⟩,⟨Z2731,(R Z6721 u28 28),Z2731,Z2731⟩,⟨Z3801,(R (R Z7736 u28 28) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4172 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R Z5095 u84 84),Z971,Z971⟩,⟨(R u121 Z2121 121),(R Z5790 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6894,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4485 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1233 u84 84),(R (R Z5249 u22 22) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6030,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z545,(R Z4682 u114 114),Z545,Z545⟩,⟨(R u93 Z1592 93),Z5470,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6390,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3642,(R (R Z7527 u28 28) u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4989 u14 14) u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1893 u38 38),(R Z5646 u32 32),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6754 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3833,(R (R Z7763 u28 28) u44 44),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4235 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5155 u84 84),Z1105,Z1105⟩,⟨Z2180,Z5813,Z2180,Z2180⟩,⟨(R u121 Z3047 121),(R Z7004 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4563,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z5278 u22 22),Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z6118,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,(R Z7267 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z591 76),Z4730,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1663 1),(R Z5494 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6506,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R Z7590 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z799,(R Z5018 u14 14),Z799,Z799⟩,⟨(R u102 Z1960 102),(R Z5678 u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2851,(R Z6788 u104 104),Z2851,Z2851⟩,⟨Z3880,(R Z7827 u44 44),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4074 u14 14) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5039 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),(R Z5706 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2875,(R Z6840 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4360,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1146 7),(R Z5183 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,(R Z5842 u114 114),Z2222,Z2222⟩,⟨(R u126 Z3207 126),(R Z7090 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4610,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R (R Z5299 u22 22) u114 114),Z1427,Z1427⟩,⟨Z2430,Z6230,Z2430,Z2430⟩,⟨Z3500,(R Z7418 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z682,(R (R Z4930 u14 14) u22 22),Z682,Z682⟩,⟨(R Z1734 u38 38),(R Z5609 u32 32),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2648 116),Z6630,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3761,(R Z7690 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4123 u22 22) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,(R (R (R Z5060 u22 22) u32 32) u84 84),Z928,Z928⟩,⟨(R u57 Z2089 57),(R Z5774 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z6864 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4455 u32 32),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1205 u22 22),(R Z5221 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2274,Z5978,Z2274,Z2274⟩,⟨Z3317,(R Z7147 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z491 u90 90),Z4655,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5434 u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2452,(R Z6334 u44 44),Z2452,Z2452⟩,⟨Z3568,(R (R Z7479 u44 44) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R Z4963 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1808,(R Z5630 u32 32),Z1808,Z1808⟩,⟨(R (R Z2741 u54 54) u61 61),Z6731,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3808,(R (R Z7744 u28 28) u44 44),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4186 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5117 u32 32) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2136,Z5795,Z2136,Z2136⟩,⟨(R u57 Z3019 57),Z6931,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4494 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5256 u22 22) u100 100),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2325,Z6046,Z2325,Z2325⟩,⟨Z3355,(R Z7223 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z578 76),Z4694,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1598,(R Z5475 u114 114),Z1598,Z1598⟩,⟨(R u57 Z2509 57),(R Z6410 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z7541 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R (R Z4995 u14 14) u100 100),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R u102 Z1899 102),(R Z5651 u32 32),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6760 u44 44),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3840,(R Z7772 u44 44),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4242 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R Z5160 u84 84),Z1115,Z1115⟩,⟨Z2187,Z5818,Z2187,Z2187⟩,⟨(R u121 Z3057 121),(R Z7018 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4570,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R Z5282 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6138,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3415,Z7275,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1689 65),Z5499,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6534 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3712,(R Z7594 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u76 Z803 76),(R Z5022 u14 14),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5683 u100 100),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2855,(R Z6802 u44 44),Z2855,Z2855⟩,⟨Z3884,(R (R Z7845 u44 44) u104 104),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4086 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z873 26),(R (R Z5045 u14 14) u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2022 71),Z5760,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,(R (R Z6844 u28 28) u44 44),Z2888,Z2888⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4423 u32 32) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1161 71),(R Z5190 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2230,Z5848,Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7102 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,Z4618,Z436,Z436⟩,⟨(R u93 Z1484 93),(R Z5303 u22 22),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2437,(R Z6254 u28 28),Z2437,Z2437⟩,⟨Z3512,Z7437,Z3512,Z3512⟩⟩,⟨⟨Z689,(R (R Z4934 u14 14) u22 22),Z689,Z689⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5614 u32 32),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u116 Z2697 116),Z6650,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3776,Z7705,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4142 u84 84) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R (R Z5065 u22 22) u84 84),Z941,Z941⟩,⟨(R u57 Z2097 57),Z5782,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2952 121),(R Z6869 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4463 u32 32),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,(R (R Z5239 u22 22) u32 32),Z1217,Z1217⟩,⟨(R u76 Z2281 76),Z5994,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3323,(R Z7154 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R Z515 u12 12),Z4662,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1582 93),(R Z5440 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6358,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3579,(R Z7497 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4981 u14 14) u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1816 u100 100),(R Z5634 u32 32),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2758,(R Z6738 u28 28),Z2758,Z2758⟩,⟨Z3824,(R (R Z7750 u28 28) u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4213 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1051 93),(R (R Z5126 u32 32) u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5801,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3029 57),(R Z6954 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,(R Z4506 u100 100),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5270 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z6070,Z2339,Z2339⟩,⟨Z3373,(R Z7243 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z582 76),Z4707,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1640,Z5479,Z1640,Z1640⟩,⟨(R u57 Z2518 57),(R Z6434 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,(R (R Z7557 u44 44) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z787,(R (R Z4999 u14 14) u100 100),Z787,Z787⟩,⟨(R u102 Z1905 102),(R Z5670 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2829,Z6772,Z2829,Z2829⟩,⟨Z3860,(R Z7791 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4250 u22 22),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1124 u94 94),(R Z5165 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2202,(R Z5825 u114 114),Z2202,Z2202⟩,⟨Z3069,(R Z7031 u44 44),Z3069,Z3069⟩⟩,⟨⟨(R u71 Z368 71),Z4582,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,(R (R Z5286 u22 22) u114 114),Z1375,Z1375⟩,⟨Z2402,(R Z6154 u44 44),Z2402,Z2402⟩,⟨Z3427,(R Z7322 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z599,(R (R Z4913 u14 14) u84 84),Z599,Z599⟩,⟨(R u65 Z1698 65),Z5504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R (R Z6550 u28 28) u104 104),Z2632,Z2632⟩,⟨Z3719,(R Z7613 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),(R Z5026 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5691 u100 100),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2859,(R Z6813 u104 104),Z2859,Z2859⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5031 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),(R Z5698 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2865,(R Z6824 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4334,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5174 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u44 44),Z5833,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7075,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4594,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1388,(R Z5291 u22 22),Z1388,Z1388⟩,⟨Z2409,Z6186,Z2409,Z2409⟩,⟨Z3446,(R (R Z7388 u44 44) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4919 u14 14) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1706,(R (R Z5590 u32 32) u100 100),Z1706,Z1706⟩,⟨(R u116 Z2640 116),(R Z6582 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3738,(R Z7624 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4100 u14 14) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5051 u14 14),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2048,Z5766,Z2048,Z2048⟩,⟨(R u116 Z2911 116),(R Z6852 u44 44),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4439 u32 32),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1171 71),(R Z5214 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2238,Z5871,Z2238,Z2238⟩,⟨Z3256,(R Z7124 u44 44),Z3256,Z3256⟩⟩,⟨⟨(R u76 Z467 76),Z4631,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5308 u22 22),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2443,Z6294,Z2443,Z2443⟩,⟨Z3545,Z7461,Z3545,Z3545⟩⟩,⟨⟨Z705,(R Z4956 u14 14),Z705,Z705⟩,⟨Z1773,(R Z5620 u32 32),Z1773,Z1773⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z6690 u44 44),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3784,(R (R Z7723 u44 44) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4166 u84 84) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5071 u22 22) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2115 121),Z5787,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6878 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4478 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R (R Z5244 u22 22) u32 32),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2306,(R Z6014 u44 44),Z2306,Z2306⟩,⟨Z3335,Z7195,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z525 76),(R Z4674 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1589,(R Z5452 u100 100),Z1589,Z1589⟩,⟨Z2487,Z6378,Z2487,Z2487⟩,⟨Z3632,(R Z7523 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4986 u14 14) u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,(R (R Z5641 u32 32) u114 114),Z1831,Z1831⟩,⟨(R Z2770 u125 125),(R Z6744 u44 44),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3829,(R (R (R Z7759 u28 28) u44 44) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4222 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5148 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2171,Z5808,Z2171,Z2171⟩,⟨(R u57 Z3034 57),(R Z6994 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4560,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5275 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2377 126),Z6098,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z7254 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z588 76),Z4718,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5489,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),(R Z6474 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3690,(R Z7584 u44 44),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z796 76),(R Z5014 u14 14),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1956 102),(R Z5675 u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2848,(R Z6783 u28 28),Z2848,Z2848⟩,⟨Z3866,(R Z7812 u44 44),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4062 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z5036 u14 14) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),(R Z5703 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2872,(R Z6835 u44 44),Z2872,Z2872⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4347 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5180 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,Z5837,Z2217,Z2217⟩,⟨(R Z3120 u128 128),Z7084,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4603,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z5295 u22 22),Z1392,Z1392⟩,⟨Z2426,Z6206,Z2426,Z2426⟩,⟨Z3472,(R Z7406 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z647,(R (R Z4927 u14 14) u22 22),Z647,Z647⟩,⟨Z1720,(R (R Z5594 u32 32) u100 100),Z1720,Z1720⟩,⟨(R u116 Z2645 116),(R Z6610 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3758,Z7672,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4114 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z919,(R Z5055 u14 14),Z919,Z919⟩,⟨Z2055,Z5771,Z2055,Z2055⟩,⟨(R u57 Z2940 57),Z6860,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4447 u32 32) u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5218 u22 22),Z1182,Z1182⟩,⟨Z2269,Z5966,Z2269,Z2269⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7134 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4650 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1553,(R Z5312 u22 22),Z1553,Z1553⟩,⟨Z2449,Z6314,Z2449,Z2449⟩,⟨Z3551,(R Z7470 u44 44),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4960 u14 14) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R Z5627 u32 32),Z1790,Z1790⟩,⟨Z2735,Z6724,Z2735,Z2735⟩,⟨Z3803,(R (R Z7737 u28 28) u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4178 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,(R Z5097 u84 84),Z973,Z973⟩,⟨(R u121 Z2123 121),Z5791,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6896 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4486 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1234 u84 84),(R (R Z5250 u22 22) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6034,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,(R Z7217 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z573 76),(R Z4683 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1594 93),Z5472,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6398,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3644,(R Z7528 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4990 u14 14) u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1894 u38 38),(R Z5647 u32 32),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2807 126),Z6756,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3835,(R (R Z7765 u28 28) u44 44),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4237 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R Z5156 u84 84),Z1106,Z1106⟩,⟨Z2183,Z5815,Z2183,Z2183⟩,⟨(R u121 Z3048 121),Z7009,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4564,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,(R (R Z5279 u22 22) u114 114),Z1361,Z1361⟩,⟨(R u126 Z2386 126),Z6122,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R Z7268 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z592 76),Z4731,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),(R Z5495 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6514 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3707,(R Z7591 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z800,(R Z5019 u14 14),Z800,Z800⟩,⟨(R u102 Z1968 102),(R Z5679 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2852,(R Z6789 u44 44),Z2852,Z2852⟩,⟨Z3881,(R (R Z7833 u44 44) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4075 u14 14) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5040 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R Z5707 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2876,(R Z6841 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4363,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1148 7),(R Z5186 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2223,Z5843,Z2223,Z2223⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7091 u44 44),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4612,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),(R (R Z5300 u22 22) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2431,Z6238,Z2431,Z2431⟩,⟨Z3501,(R Z7419 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z683,(R (R (R Z4931 u14 14) u22 22) u114 114),Z683,Z683⟩,⟨(R Z1735 u38 38),(R Z5610 u32 32),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2649 116),(R Z6634 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3762,(R (R Z7692 u28 28) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,(R (R (R Z5061 u22 22) u84 84) u100 100),Z932,Z932⟩,⟨(R u57 Z2091 57),(R Z5776 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6865 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4456 u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u32 32),(R (R (R Z5235 u22 22) u32 32) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u76 Z2275 76),Z5982,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3318,(R Z7148 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z493,Z4656,Z493,Z493⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5435 u32 32),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2453,Z6346,Z2453,Z2453⟩,⟨Z3569,(R Z7483 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),(R Z4964 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1813 u100 100),(R Z5631 u32 32),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6733,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3818,(R Z7747 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4202 u22 22) u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5118 u32 32) u84 84),Z1023,Z1023⟩,⟨Z2145,(R Z5796 u114 114),Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z6939,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4495 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),(R (R Z5257 u22 22) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2332,Z6050,Z2332,Z2332⟩,⟨Z3357,Z7224,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z579 76),Z4695,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1604,Z5476,Z1604,Z1604⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z7543,Z3651,Z3651⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R (R Z4996 u14 14) u100 100) u114 114),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u102 Z1900 102),(R Z5652 u32 32),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2825,Z6761,Z2825,Z2825⟩,⟨Z3854,(R Z7777 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4246 u22 22),Z141,Z141⟩,⟨Z1118,(R Z5161 u84 84),Z1118,Z1118⟩,⟨Z2188,Z5821,Z2188,Z2188⟩,⟨(R u121 Z3058 121),(R (R Z7027 u44 44) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4571,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5283 u22 22),Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z6142,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,(R (R Z7283 u44 44) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1692 65),Z5500,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6538 u28 28),Z2613,Z2613⟩,⟨Z3713,(R Z7596 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z804,(R (R Z5023 u14 14) u114 114),Z804,Z804⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5685 u100 100),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2856,(R Z6808 u28 28),Z2856,Z2856⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4087 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z879 26),(R (R Z5046 u14 14) u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2023 71),(R Z5762 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6845 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z287,(R (R Z4424 u32 32) u100 100),Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R Z5209 u22 22) u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2232,Z5851,Z2232,Z2232⟩,⟨(R (R Z3233 u61 61) u64 64),Z7104,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4623,Z440,Z440⟩,⟨(R u93 Z1485 93),(R Z5304 u22 22),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2438,Z6258,Z2438,Z2438⟩,⟨Z3517,(R Z7440 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4935 u14 14) u22 22),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,(R Z5615 u32 32),Z1765,Z1765⟩,⟨(R u116 (R (R Z2713 u100 100) u114 114) 116),(R Z6654 u104 104),(R u116 (R (R Z2713 u100 100) u114 114) 116),(R u116 (R (R Z2713 u100 100) u114 114) 116)⟩,⟨Z3778,(R Z7707 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4150 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R (R Z5066 u22 22) u84 84),Z943,Z943⟩,⟨(R u57 Z2099 57),Z5783,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2953 121),(R Z6870 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4466 u32 32),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R Z5240 u22 22) u32 32),Z1222,Z1222⟩,⟨(R u76 Z2284 76),Z5998,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3324,Z7155,Z3324,Z3324⟩⟩,⟨⟨(R Z518 u12 12),Z4666,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1583 93),(R Z5442 u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6362 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3610,(R Z7512 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4982 u14 14) u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1817,(R Z5636 u32 32),Z1817,Z1817⟩,⟨Z2761,Z6739,Z2761,Z2761⟩,⟨Z3825,(R Z7751 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4214 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),(R (R Z5129 u84 84) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5802 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z6961 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4508 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5271 u22 22) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2342 u125 125),Z6074,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,(R Z7244 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z584 76),Z4710,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1649,Z5480,Z1649,Z1649⟩,⟨(R u57 Z2525 57),Z6438,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3663,(R Z7561 u44 44),Z3663,Z3663⟩⟩,⟨⟨Z788,(R (R Z5000 u14 14) u100 100),Z788,Z788⟩,⟨Z1911,(R Z5671 u100 100),Z1911,Z1911⟩,⟨Z2830,(R Z6774 u104 104),Z2830,Z2830⟩,⟨Z3861,(R Z7799 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z164,(R Z4318 u32 32),Z164,Z164⟩,⟨(R Z1126 u94 94),(R Z5168 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2204,(R Z5826 u114 114),Z2204,Z2204⟩,⟨Z3071,Z7046,Z3071,Z3071⟩⟩,⟨⟨(R Z386 u104 104),Z4583,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1379,(R Z5287 u22 22),Z1379,Z1379⟩,⟨Z2404,Z6166,Z2404,Z2404⟩,⟨Z3428,(R Z7355 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4914 u14 14) u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1700 65),Z5505,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),(R (R Z6554 u28 28) u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3722,(R Z7614 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R Z5027 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,(R Z5692 u100 100),Z1977,Z1977⟩,⟨Z2860,(R Z6814 u44 44),Z2860,Z2860⟩,(R Z3923 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3967,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5032 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R Z5699 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2866,(R Z6829 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4338,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5177 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),Z5834,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u116 Z3105 116),(R Z7077 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4595,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,(R (R Z5292 u22 22) u114 114),Z1389,Z1389⟩,⟨Z2411,(R Z6194 u28 28),Z2411,Z2411⟩,⟨Z3469,(R Z7392 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4920 u14 14) u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1712,(R (R Z5591 u32 32) u100 100),Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R Z6586 u44 44),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3739,(R Z7627 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4102 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5052 u14 14),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z2052 u38 38),Z5767,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u116 Z2917 116),Z6856,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4440 u32 32),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1172 71),(R Z5215 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨Z3257,(R Z7129 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u76 Z470 76),Z4635,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5309 u22 22),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2444,Z6298,Z2444,Z2444⟩,⟨Z3546,(R Z7463 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),(R Z4957 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,(R Z5621 u32 32),Z1779,Z1779⟩,⟨(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),Z6716,(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116)⟩,⟨Z3786,(R Z7727 u44 44),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4168 u84 84) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R (R Z5072 u22 22) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2117 121),Z5788,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z6880 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4480 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1230 u84 84),(R (R Z5245 u22 22) u32 32),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2310,Z6018,Z2310,Z2310⟩,⟨Z3337,(R Z7197 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z526 76),(R Z4675 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1590 93),(R Z5453 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2493,(R Z6382 u104 104),Z2493,Z2493⟩,⟨Z3633,(R Z7524 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4987 u14 14) u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5642 u32 32) u114 114),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2771 u125 125),Z6745,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3830,(R (R Z7760 u28 28) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4225 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,(R Z5149 u84 84),Z1072,Z1072⟩,⟨Z2173,Z5810,Z2173,Z2173⟩,⟨(R u121 Z3045 121),(R (R Z6996 u28 28) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4561,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5276 u22 22),Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6110,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z7262,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z589 76),Z4722,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5491,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),(R Z6478 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3691,(R Z7588 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z797 76),(R Z5016 u14 14),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1957 102),(R Z5676 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2849,Z6785,Z2849,Z2849⟩,⟨Z3868,(R Z7814 u44 44),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4070 u14 14) u32 32),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5037 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),(R Z5704 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2873,Z6838,Z2873,Z2873⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5181 u84 84) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,(R Z5838 u114 114),Z2220,Z2220⟩,⟨(R u126 Z3204 126),(R Z7085 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4606,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5296 u22 22),Z1393,Z1393⟩,⟨Z2428,(R Z6214 u104 104),Z2428,Z2428⟩,⟨Z3475,(R Z7413 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z679,(R (R Z4928 u14 14) u22 22),Z679,Z679⟩,⟨Z1726,(R (R Z5596 u32 32) u100 100),Z1726,Z1726⟩,⟨(R u116 Z2646 116),(R Z6614 u44 44),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3759,(R (R Z7678 u44 44) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4115 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5056 u14 14),Z922,Z922⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6862,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4448 u32 32) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1189,(R Z5219 u22 22),Z1189,Z1189⟩,⟨Z2271,Z5970,Z2271,Z2271⟩,⟨(R (R Z3261 u125 125) u128 128),Z7138,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4651 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1571,(R (R Z5431 u32 32) u100 100),Z1571,Z1571⟩,⟨Z2450,Z6322,Z2450,Z2450⟩,⟨Z3564,Z7471,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R Z4961 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R Z5628 u32 32),Z1791,Z1791⟩,⟨Z2738,(R Z6726 u104 104),Z2738,Z2738⟩,⟨Z3805,(R Z7741 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,(R Z5101 u84 84),Z976,Z976⟩,⟨(R u121 Z2126 121),Z5793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6912 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4487 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R (R Z5252 u22 22) u100 100) u114 114),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z6038,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z7220,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z575 76),(R Z4687 u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1595 93),Z5473,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6402,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3645,(R Z7530 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z754,(R (R Z4993 u14 14) u100 100),Z754,Z754⟩,⟨(R Z1895 u38 38),(R Z5648 u32 32),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6757,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3837,(R Z7767 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4238 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5158 u84 84),Z1108,Z1108⟩,⟨Z2185,Z5816,Z2185,Z2185⟩,⟨(R u121 Z3055 121),(R Z7012 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4566 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R Z5280 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6130 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3390,(R Z7273 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1672 1),(R Z5496 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6518 u44 44),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3708,(R (R Z7592 u28 28) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z801 76),(R Z5020 u14 14),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1969 102),(R Z5680 u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2853,Z6790,Z2853,Z2853⟩,⟨Z3882,(R Z7837 u44 44),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4076 u14 14) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R Z5043 u14 14) u114 114),Z859,Z859⟩,⟨(R u71 Z2019 71),Z5758,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,(R Z6842 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4366,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1149 7),(R Z5188 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2224,Z5844,Z2224,Z2224⟩,⟨Z3211,(R Z7097 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),Z4614,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R (R Z5301 u22 22) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2433,Z6242,Z2433,Z2433⟩,⟨Z3503,Z7420,Z3503,Z3503⟩⟩,⟨⟨Z685,(R (R Z4932 u14 14) u22 22),Z685,Z685⟩,⟨(R u102 Z1743 102),(R (R Z5611 u32 32) u114 114),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2658,(R Z6638 u44 44),Z2658,Z2658⟩,⟨Z3763,(R (R Z7693 u28 28) u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4138 u32 32) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R (R Z5063 u22 22) u84 84),Z938,Z938⟩,⟨(R u57 Z2093 57),(R Z5778 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2949 121),Z6866,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4459 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R (R Z5237 u22 22) u32 32),Z1210,Z1210⟩,⟨(R u76 Z2278 76),Z5986,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩,⟨⟨Z512,Z4658,Z512,Z512⟩,⟨(R u93 Z1580 93),(R (R Z5437 u32 32) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨Z3570,(R Z7491 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R Z4965 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1814 u100 100),(R (R Z5632 u32 32) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6734,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3821,(R Z7748 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4203 u22 22) u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5119 u32 32) u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5797,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z6941 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4498 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5268 u22 22),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2334,Z6054,Z2334,Z2334⟩,⟨Z3359,(R Z7238 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z580 76),Z4703,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1637,Z5477,Z1637,Z1637⟩,⟨(R u57 Z2515 57),Z6422,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3656,(R Z7547 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z4997 u14 14) u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u102 Z1902 102),(R (R Z5666 u100 100) u114 114),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2826,(R Z6769 u28 28),Z2826,Z2826⟩,⟨Z3858,(R Z7778 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z157,(R Z4247 u22 22),Z157,Z157⟩,⟨Z1121,(R Z5163 u84 84),Z1121,Z1121⟩,⟨Z2189,(R Z5823 u114 114),Z2189,Z2189⟩,⟨(R u121 Z3059 121),(R Z7028 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4575,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,(R Z5284 u22 22),Z1373,Z1373⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6146,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3424,(R Z7287 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4911 u14 14) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1694 65),Z5502,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,(R Z6542 u28 28),Z2625,Z2625⟩,⟨Z3716,Z7605,Z3716,Z3716⟩⟩,⟨⟨Z808,(R Z5024 u14 14),Z808,Z808⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5686 u100 100),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2857,Z6810,Z2857,Z2857⟩,(R Z3899 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4091 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z884 26),(R Z5047 u14 14),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z2024 u104 104),Z5763,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6847 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4431 u32 32),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1165 71),(R (R Z5210 u22 22) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,Z5852,Z2233,Z2233⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7118 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4627 u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u93 Z1487 93),(R Z5305 u22 22),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2439,Z6266,Z2439,Z2439⟩,⟨Z3519,(R Z7446 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4936 u14 14) u22 22),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1767,(R Z5616 u32 32),Z1767,Z1767⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),(R (R Z6674 u44 44) u104 104),(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩,⟨Z3780,(R Z7708 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4154 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R Z5068 u22 22) u84 84),Z958,Z958⟩,⟨(R u57 Z2100 57),Z5784,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2955 121),(R (R Z6874 u44 44) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4467 u32 32),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,(R (R (R Z5241 u22 22) u32 32) u114 114),Z1223,Z1223⟩,⟨(R u76 Z2287 76),Z6002,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3326,Z7157,Z3326,Z3326⟩⟩,⟨⟨Z519,Z4667,Z519,Z519⟩,⟨Z1585,(R Z5445 u100 100),Z1585,Z1585⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6366,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3611,(R Z7517 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4983 u14 14) u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,(R (R Z5638 u32 32) u114 114),Z1819,Z1819⟩,⟨(R Z2766 u125 125),Z6740,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3826,(R Z7753 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4215 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1058 93),(R (R Z5134 u84 84) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5805 u114 114),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6965,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4510 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5272 u22 22),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2344 u125 125),(R Z6082 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,(R Z7250 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z585 76),Z4711,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1653 u94 94),Z5484,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2544 121),Z6446,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3665,(R Z7568 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5001 u14 14) u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1914,(R Z5672 u100 100),Z1914,Z1914⟩,⟨Z2832,(R Z6775 u44 44),Z2832,Z2832⟩,⟨Z3862,Z7800,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4319 u32 32),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1127 u94 94),(R Z5171 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,(R Z5827 u114 114),Z2207,Z2207⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7048 u104 104),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4586,Z387,Z387⟩,⟨Z1381,(R Z5288 u22 22),Z1381,Z1381⟩,⟨Z2406,Z6174,Z2406,Z2406⟩,⟨Z3441,(R (R Z7357 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4915 u14 14) u84 84) u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1701 65),Z5507,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z6558 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,Z7615,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),(R Z5028 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R (R Z5695 u100 100) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2862,Z6815,Z2862,Z2862⟩,(R Z3927 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31294 ok31294)
