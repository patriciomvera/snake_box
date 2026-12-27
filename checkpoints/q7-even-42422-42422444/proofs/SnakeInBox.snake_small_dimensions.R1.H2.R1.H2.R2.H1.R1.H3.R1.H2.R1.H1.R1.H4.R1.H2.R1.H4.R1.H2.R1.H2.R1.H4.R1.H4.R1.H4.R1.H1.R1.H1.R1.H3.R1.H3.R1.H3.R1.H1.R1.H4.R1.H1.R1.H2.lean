import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412535036313332006936) (lf 57349) (lf 57349)) (node (lf 1409195) (lf 9372026952319524274228) (lf 1409195) (lf 1409195)) (node (lf 1513254010252492816) (lf 1144039664308437092) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 9445881521099733975230) (lf 1103490773510832196) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10470137988) (lf 1035926880811532340) (lf 10470137988) (lf 10470137988)) (node (lf 169328347856932) (lf 1116992771199942710) (lf 169328347856932) (lf 169328347856932)) (node (lf 140202833862875) (lf 1130514566271811592) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178789) (lf 8781397851398063046664) (lf 3178789) (lf 3178789))) (node (node (lf 12282159251) (lf 98967589650476) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 14631305280) (lf 12953559213) (lf 12953559213)) (node (lf 8121098313) (lf 1130514567211335702) (lf 8121098313) (lf 8121098313)) (node (lf 3473749) (lf 792714901499150356) (lf 3473749) (lf 3473749))) (node (node (lf 12013887651) (lf 819754092120686644) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 9372026963314640552008) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007267) (lf 1130500274633703462) (lf 2007267) (lf 2007267)) (node (lf 12080021511) (lf 828755800930730020) (lf 12080021511) (lf 12080021511)))) (node (node (node (lf 1335443) (lf 9150449835259330035736) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 981890284097372214) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 131956428636266) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 1130534361910591562) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 125354795368506) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 13422362682) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913040483) (lf 1130494775330652172) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7674737322161552801800) (lf 3178801) (lf 3178801))) (node (node (lf 12416393367) (lf 11543199788) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672815) (lf 1026943873228505152) (lf 69823216672815) (lf 69823216672815)) (node (lf 69826572574827) (lf 1130512368456482842) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178857) (lf 101165136347158) (lf 3178857) (lf 3178857))) (node (node (lf 11611185285) (lf 1080962874132086836) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 15302656100) (lf 127008023044291) (lf 127008023044291)) (node (lf 2007221) (lf 1103478677137915946) (lf 2007221) (lf 2007221)) (node (lf 119859652853767) (lf 7231979452087373643814) (lf 119859652853767) (lf 119859652853767)))) (node (node (node (lf 10000343173) (lf 8412679151501408124952) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 117659958689846) (lf 1450033) (lf 1450033)) (node (lf 14967038151) (lf 9150666050922397696102) (lf 14967038151) (lf 14967038151)) (node (lf 3244301) (lf 6272559592575707807752) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 1080973872201597000) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1035945568885194810) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1099008066820260036) (lf 134700106776596) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391803) (lf 8191020978444014092300) (lf 3391803) (lf 3391803))) (node (node (lf 103914386186381) (lf 15033794604) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 9372062987713613070400) (lf 106115691389105) (lf 106115691389105)) (node (lf 139654084813030) (lf 138001460477984) (lf 139654084813030) (lf 139654084813030)) (node (lf 3539315) (lf 999900282413105174) (lf 3539315) (lf 3539315))) (node (node (lf 88859811120685952352403462) (lf 8855337974269622157364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416009) (lf 16643981418) (lf 5436416009) (lf 5436416009)) (node (lf 17114783975) (lf 1103489672657010736) (lf 17114783975) (lf 17114783975)) (node (lf 819740904289386520) (lf 891817192172601406) (lf 819740904289386520) (lf 819740904289386520)))) (node (node (node (lf 9740205138888510980100) (lf 1143997876692402200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 1035947773277290550) (lf 1466419) (lf 1466419)) (node (lf 123159665246360) (lf 1103472077786349576) (lf 123159665246360) (lf 123159665246360)) (node (lf 3293463) (lf 738665108095631368) (lf 3293463) (lf 3293463))) (node (node (lf 810733704834072708) (lf 136354072854648) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 1117019159478976570) (lf 136902151184565) (lf 136902151184565)) (node (lf 131407143297191) (lf 134700240994326) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 828753600296828940) (lf 3162439) (lf 3162439))) (node (node (lf 158331889188880) (lf 1026943871886327852) (lf 158331889188880) (lf 158331889188880)) (node (lf 15235326147) (lf 1035951073020133448) (lf 15235326147) (lf 15235326147)) (node (lf 141303419117745) (lf 1130500274499485732) (lf 141303419117745) (lf 141303419117745)) (node (lf 3506559) (lf 891802890870751264) (lf 3506559) (lf 3506559))) (node (node (lf 96768164659336) (lf 1035947773143072820) (lf 96768164659336) (lf 96768164659336)) (node (lf 14631395522) (lf 8855473100950141190230) (lf 14631395522) (lf 14631395522)) (node (lf 2056381) (lf 134703463465030) (lf 2056381) (lf 2056381)) (node (lf 7895981166252251250712) (lf 7674737355146901635140) (lf 7895981166252251250712) (lf 7895981166252251250712))))) (node (node (node (node (lf 548869) (lf 9150404799263056248856) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 12214288438) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353737) (lf 131956025983082) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249067233) (lf 1103503967650562116) (lf 17249067233) (lf 17249067233))) (node (node (lf 647185) (lf 1144013271868620852) (lf 647185) (lf 647185)) (node (lf 101716973740197) (lf 9372062982216054931510) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114603743) (lf 1130525561388253192) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 855785093397463048) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 819749694074175532) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 12885770304) (lf 12684992669) (lf 12684992669)) (node (lf 1621361844068057160) (lf 1130525562327777302) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3408215) (lf 936830091722489876) (lf 3408215) (lf 3408215))) (node (node (lf 55528894275619) (lf 7896026217641687826484) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 126458199326806) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023651) (lf 1130507971215212582) (lf 2023651) (lf 2023651)) (node (lf 864791188308672523) (lf 7305766427282834440228) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 1089541) (lf 8412616101106624823320) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 864791191127326774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 680005) (lf 8855473108646722584676) (lf 680005) (lf 680005)) (node (lf 3449251) (lf 1130534363252768862) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 12886179904) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1080973869248479290) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181459491) (lf 1130500272888872972) (lf 7181459491) (lf 7181459491)) (node (lf 3309873) (lf 5682263784414951669772) (lf 3309873) (lf 3309873))) (node (node (lf 12416393353) (lf 981890283426283564) (lf 12416393353) (lf 12416393353)) (node (lf 11732696719070832541742) (lf 8855464081656258527296) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 62129856897103) (lf 1130534358689366042) (lf 62129856897103) (lf 62129856897103)) (node (lf 3342697) (lf 1071939182068498454) (lf 3342697) (lf 3342697))) (node (node (lf 15369281669) (lf 105565196386356) (lf 15369281669) (lf 15369281669)) (node (lf 126458200129735) (lf 16644833400) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121147479) (lf 1103489672254357546) (lf 8121147479) (lf 8121147479)) (node (lf 1026930672914726923) (lf 855785095679164458) (lf 1026930672914726923) (lf 1026930672914726923)))) (node (node (node (lf 11074117765) (lf 119856968843288) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 126456051843126) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577650839) (lf 1144046255204073578) (lf 16577650839) (lf 16577650839)) (node (lf 3162383) (lf 7453151213295266594824) (lf 3162383) (lf 3162383))) (node (node (lf 3556974613) (lf 15302099044) (lf 3556974613) (lf 3556974613)) (node (lf 9076653868811560468630) (lf 126458467762234) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099008066820014244) (lf 1130494775867523092) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211583) (lf 6272568601973985820684) (lf 3211583) (lf 3211583))) (node (node (lf 103364630364300) (lf 136350985551916) (lf 103364630364300) (lf 103364630364300)) (node (lf 1153027620231151800) (lf 125357748158536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139654084813030) (lf 138001997414432) (lf 139654084813030) (lf 139654084813030)) (node (lf 3424633) (lf 7674701301061115166742) (lf 3424633) (lf 3424633))) (node (node (lf 126456052375714) (lf 14631206964) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027399367) (lf 123159933796438) (lf 14027399367) (lf 14027399367)) (node (lf 16577781943) (lf 1103492971191943216) (lf 16577781943) (lf 16577781943)) (node (lf 10470227992) (lf 1071961177267748926) (lf 10470227992) (lf 10470227992)))) (node (node (node (lf 13490135177) (lf 11544002604) (lf 13490135177) (lf 13490135177)) (node (lf 3557187603) (lf 1026943872557416502) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 1130496974085505032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 101164196823048) (lf 3490073) (lf 3490073))) (node (node (lf 47830433718291) (lf 136354475507832) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526425) (lf 139646433312826) (lf 12953526425) (lf 12953526425)) (node (lf 1108012517094375590) (lf 1103473178237517846) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293511) (lf 891813890684928012) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 8855464070661142249516) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1026930673317609544) (lf 14161633475) (lf 14161633475)) (node (lf 9445818464107209818288) (lf 1130507971080994852) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 10200743947) (lf 855777391849848864) (lf 10200743947) (lf 10200743947))) (node (node (lf 1400875) (lf 1035951071677956148) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1144031961552863318) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 138002669437008) (lf 2007277) (lf 2007277)) (lf 9371720692151699734552)))) (node (node (node (node (lf 548875) (lf 10201022488) (lf 548875) (lf 548875)) (node (lf 1351106279510458404) (lf 1026920777309962294) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16107962577) (lf 1144046261378203760) (lf 16107962577) (lf 16107962577)) (node (lf 17249018049) (lf 1103496271203270726) (lf 17249018049) (lf 17249018049))) (node (node (lf 647215) (lf 1026920781068402742) (lf 647215) (lf 647215)) (node (lf 101716973625493) (lf 119859652853818) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114587351) (lf 1130484879725854732) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 1071957875511640072) (lf 3309863) (lf 3309863))) (node (node (lf 18143619751945) (lf 7896026213243641315372) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244527) (lf 8412679173491640680512) (lf 35738356244527) (lf 35738356244527)) (node (lf 1630363545429098538) (lf 1130493676758532122) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3277151) (lf 882806691967041556) (lf 3277151) (lf 3277151))) (node (node (lf 10773348927599370608674) (lf 9150404814656219037748) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98530627489893313900199942) (lf 139652339056726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (node (lf 105557411708939) (lf 828759099599880230) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 4630585349) (lf 14630977560) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 981894682143948854) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 1117018059967381604) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 6272523563778688778248) (lf 3178761) (lf 3178761))) (node (node (lf 3422740499) (lf 1035933477881299008) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 1835066) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504007363) (lf 1103489670241091596) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 6272559594774731063308) (lf 3473717) (lf 3473717))) (node (node (lf 155032951603210) (lf 9371810775139363586092) (lf 155032951603210) (lf 155032951603210)) (node (lf 17114325175) (lf 8855473088855513284672) (lf 17114325175) (lf 17114325175)) (node (lf 61030076833871) (lf 137999849668640) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457387) (lf 7010501420816051503126) (lf 3457387) (lf 3457387))) (node (node (lf 8412526040113556504708) (lf 8855301945472603127860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 131956697071716) (lf 4899528773) (lf 4899528773)) (node (lf 8523800631) (lf 1130517867088445482) (lf 8523800631) (lf 8523800631)) (node (lf 125359358771207) (lf 999900283755282474) (lf 125359358771207) (lf 125359358771207)))) (node (node (node (lf 13221798021) (lf 1026904285038542872) (lf 13221798021) (lf 13221798021)) (node (lf 91882494649641645491191824) (lf 139650191573046) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101255833) (lf 1130480481410842632) (lf 15101255833) (lf 15101255833)) (node (lf 3293455) (lf 6124994647185017716744) (lf 3293455) (lf 3293455))) (node (node (lf 86321931657349) (lf 16644276344) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614297269) (lf 131956428636218) (lf 136901614297269) (lf 136901614297269)) (node (lf 6912794663) (lf 1103486372243030036) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 7453178237092054122508) (lf 3375425) (lf 3375425))) (node (node (lf 1564827) (lf 8486466138791496826924) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 136352864600136) (lf 1597507) (lf 1597507)) (node (lf 7584210993) (lf 138002668584992) (lf 7584210993) (lf 7584210993)) (node (lf 3187075) (lf 738675003700281370) (lf 3187075) (lf 3187075))) (node (node (lf 12416589991) (lf 12080463924) (lf 12416589991) (lf 12416589991)) (node (lf 114912455598217) (lf 1080983771698561110) (lf 114912455598217) (lf 114912455598217)) (node (lf 25233924214) (lf 1103503966308384816) (lf 25233924214) (lf 25233924214)) (node (lf 1026906487148806168) (lf 936857586492899398) (lf 1026906487148806168) (lf 1026906487148806168)))) (node (node (node (lf 352267) (lf 819754098697355316) (lf 352267) (lf 352267)) (node (lf 12282405043) (lf 1026920777712959542) (lf 12282405043) (lf 12282405043)) (node (lf 1126020317460381850) (lf 138001058430984) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277083) (lf 909801896485847048) (lf 3277083) (lf 3277083))) (node (node (lf 10256777027746147745798) (lf 1144039660147687524) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576115755) (lf 7896107289032050409536) (lf 34638576115755) (lf 34638576115755)) (node (lf 8121016421) (lf 1103478675795738646) (lf 8121016421) (lf 8121016421)) (node (lf 3244363) (lf 6493929535256949604372) (lf 3244363) (lf 3244363))) (node (node (lf 6644097059) (lf 8855473077860397006892) (lf 6644097059) (lf 6644097059)) (node (lf 6778593349) (lf 1035937872572366920) (lf 6778593349) (lf 6778593349)) (node (lf 974931) (lf 1130512369127571492) (lf 974931) (lf 974931)) (node (lf 98966515908619) (lf 108863999754272) (lf 98966515908619) (lf 98966515908619))) (node (node (lf 32438747488291) (lf 9150611980239078457396) (lf 32438747488291) (lf 32438747488291)) (node (lf 5302214727) (lf 126458871365734) (lf 5302214727) (lf 5302214727)) (node (lf 2089087) (lf 1103489673596534846) (lf 2089087) (lf 2089087)) (lf 810731502924365848)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976278525132824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1144014369366425654) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 1144039664711090276) (lf 5839151171) (lf 5839151171)) (node (lf 3162371) (lf 1130534361642156102) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 105563585773626) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 105560230330426) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 141302345490641) (lf 134699569905676) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260715) (lf 8781505937789120135176) (lf 3260715) (lf 3260715))) (node (node (lf 101715094462613) (lf 819749697295401004) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956079) (lf 1035947773948379200) (lf 69823350956079) (lf 69823350956079)) (node (lf 15906676909) (lf 138001058578458) (lf 15906676909) (lf 15906676909)) (node (lf 3391845) (lf 8191264177221939052564) (lf 3391845) (lf 3391845))) (node (node (lf 12148056227) (lf 12080070708) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 1785962) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 1103503965637296166) (lf 1728691) (lf 1728691)) (node (lf 125351036928007) (lf 909828290939273254) (lf 125351036928007) (lf 125351036928007)))) (node (node (node (lf 2483200005) (lf 131951596797976) (lf 2483200005) (lf 2483200005)) (node (lf 7449468971) (lf 900819988146356278) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672278) (lf 9372063007504822370404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293449) (lf 7453115184498247565320) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 963880281889751112) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 16643981370) (lf 135802102669463) (lf 135802102669463)) (node (lf 6778806309) (lf 1103496267310956556) (lf 6778806309) (lf 6778806309)) (node (lf 3408183) (lf 7231790286609372577804) (lf 3408183) (lf 3408183))) (node (node (lf 120407060603027) (lf 9150485875051465343020) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 1116998268758081600) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438291503) (lf 138000520839200) (lf 69826438291503) (lf 69826438291503)) (node (lf 3482023) (lf 828759098526138390) (lf 3482023) (lf 3482023))) (node (node (lf 10846928735012479320070) (lf 981894682009731124) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528713) (lf 131956831289446) (lf 4899528713) (lf 4899528713)) (node (lf 17114800375) (lf 134702523875376) (lf 17114800375) (lf 17114800375)) (node (lf 1080990361923141639) (lf 855785096081817648) (lf 1080990361923141639) (lf 1080990361923141639)))) (node (node (node (lf 581639) (lf 8855473066865280729112) (lf 581639) (lf 581639)) (node (lf 16174686381) (lf 9150548930943806783542) (lf 16174686381) (lf 16174686381)) (node (lf 16711950537) (lf 1130485978969063432) (lf 16711950537) (lf 16711950537)) (node (lf 3162391) (lf 7231799291609604079624) (lf 3162391) (lf 3162391))) (node (node (lf 6641530511650192507012) (lf 1080981568782991446) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639129) (lf 1117018059967332410) (lf 12416639129) (lf 12416639129)) (node (lf 131407143526599) (lf 1103496267847827476) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 891789696731185164) (lf 3547567) (lf 3547567))) (node (node (lf 1827007) (lf 9371909854331165917228) (lf 1827007) (lf 1827007)) (node (lf 5570650179) (lf 123159933681736) (lf 5570650179) (lf 5570650179)) (node (lf 141303419363537) (lf 1130494776941264932) (lf 141303419363537) (lf 141303419363537)) (node (lf 3383707) (lf 1071957876719599642) (lf 3383707) (lf 3383707))) (node (node (lf 11879620745) (lf 8412679166894570913844) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 8486529212276024311894) (lf 1663051) (lf 1663051)) (node (lf 2089211) (lf 134702926594110) (lf 2089211) (lf 2089211)) (node (lf 1116978479696379928) (lf 8191237178713918963774) (lf 1116978479696379928) (lf 1116978479696379928)))) (node (node (node (lf 1206973497100812292) (lf 12080873524) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388627) (lf 1035927976967716918) (lf 12282388627) (lf 12282388627)) (node (lf 192420910907470) (lf 1130511267736879112) (lf 192420910907470) (lf 192420910907470)) (node (lf 3211553) (lf 7305649318299359805448) (lf 3211553) (lf 3211553))) (node (node (lf 100615582834835) (lf 1117024659453182064) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629402) (lf 8486403099391829803072) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8121016393) (lf 1130507970141470742) (lf 8121016393) (lf 8121016393)) (node (lf 3244369) (lf 7674521155976508391444) (lf 3244369) (lf 3244369))) (node (node (lf 15235063971) (lf 1116987273641803820) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 1080973869248757832) (lf 125907571875973) (lf 125907571875973)) (node (lf 679987) (lf 1103512761596231716) (lf 679987) (lf 679987)) (node (lf 900814488306286599) (lf 909835981346619424) (lf 900814488306286599) (lf 900814488306286599))) (node (node (lf 90068884532267570048622602) (lf 9371981916323250487348) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1035953273251348580) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563509310) (lf 1103496270666399806) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 819738698957897752))))) (node (node (node (node (node (lf 90117) (lf 8486322012608304431128) (lf 90117) (lf 90117)) (node (lf 11544125602) (lf 9372062981116543303732) (lf 11544125602) (lf 11544125602)) (node (lf 12396716465226540187664) (lf 126458467795046) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445881521099197104318) (lf 1103492972534120516) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11543879812) (lf 98966516351028) (lf 11543879812) (lf 11543879812)) (node (lf 169328347856916) (lf 1144014369366818870) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101321435) (lf 1103496267042521096) (lf 15101321435) (lf 15101321435)) (node (lf 3195173) (lf 6494019600652427411464) (lf 3195173) (lf 3195173))) (node (node (lf 118209782145171) (lf 7896017206044386557996) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559197) (lf 15033958464) (lf 12953559197) (lf 12953559197)) (node (lf 1621361844068073572) (lf 1103496267982045206) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3490133) (lf 101165002129428) (lf 3490133) (lf 3490133))) (node (node (lf 15235113123) (lf 7084369478396991160372) (lf 15235113123) (lf 15235113123)) (node (lf 125357547602052) (lf 9372062992111659581512) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007251) (lf 134702523793446) (lf 2007251) (lf 2007251)) (node (lf 12080021515) (lf 828759099465662500) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 1597587) (lf 9371810764144247308312) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 1008911881861595190) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 1117024664016584816) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 1130525566220091472) (lf 3260675) (lf 3260675))) (node (node (lf 3288604689) (lf 126454307012666) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 123158724673594) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 1103475376589717516) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 8781541966586139164680) (lf 3211569) (lf 3211569))) (node (node (lf 101715094446217) (lf 94565114003500) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732417495893935570990) (lf 1080987068757049408) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 62129856929871) (lf 1130514567479771162) (lf 62129856929871) (lf 62129856929871)) (node (lf 3211625) (lf 855766396733489174) (lf 3211625) (lf 3211625))) (node (node (lf 15369347237) (lf 1116991671687921716) (lf 15369347237) (lf 15369347237)) (node (lf 117661167575234) (lf 15436873830) (lf 117661167575234) (lf 117661167575234)) (node (lf 2023543) (lf 1130500274902138922) (lf 2023543) (lf 2023543)) (node (lf 1080969471201902599) (lf 7453376409769309945894) (lf 1080969471201902599) (lf 1080969471201902599)))) (node (node (node (lf 11074084997) (lf 8855401009271242670104) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 14631223350) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577716439) (lf 9372026979807314968678) (lf 16577716439) (lf 16577716439)) (node (lf 3260685) (lf 6493920521460625080328) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 1144024266984898632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1144031961552699450) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1099008066820260004) (lf 137998641659924) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440955) (lf 8781316788803793485836) (lf 3440955) (lf 3440955))) (node (node (lf 103914386137229) (lf 125355869110316) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744817) (lf 117661166649416) (lf 141300197744817) (lf 141300197744817)) (node (lf 139654084813030) (lf 134703328296992) (lf 139654084813030) (lf 139654084813030)) (node (lf 3252619) (lf 1071957876451164182) (lf 3252619) (lf 3252619))) (node (node (lf 12282290339) (lf 9150485879449511854132) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614661) (lf 136355548954736) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114783959) (lf 1130511270421233712) (lf 17114783959) (lf 17114783959)) (node (lf 85772107989016) (lf 909831590682116158) (lf 85772107989016) (lf 85772107989016)))) (node (node (node (lf 9740205143287027277830) (lf 9150666008041444212760) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3691421747) (lf 119858982109238) (lf 3691421747) (lf 3691421747)) (node (lf 136354475983000) (lf 1130493675550572552) (lf 136354475983000) (lf 136354475983000)) (node (lf 3326231) (lf 747672307484590088) (lf 3326231) (lf 3326231))) (node (node (lf 810733705035423876) (lf 139652607737982) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416622745) (lf 1144040757645852730) (lf 12416622745) (lf 12416622745)) (node (lf 1108016365720846534) (lf 137998775877654) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211591) (lf 828755799320117260) (lf 3211591) (lf 3211591))) (node (node (lf 158333969637392) (lf 1080987067414872108) (lf 158333969637392) (lf 158333969637392)) (node (lf 13624729795) (lf 1080987069293920328) (lf 13624729795) (lf 13624729795)) (node (lf 1153054011731837136) (lf 134702523777060) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3539327) (lf 101166210138144) (lf 3539327) (lf 3539327))) (node (node (lf 101166211170440) (lf 119858847891508) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663170) (lf 9150621006130030886998) (lf 1663170) (lf 1663170)) (node (lf 2105589) (lf 138001998348358) (lf 2105589) (lf 2105589)) (node (lf 8486276976612030644248) (lf 8781560015069509140550) (lf 8486276976612030644248) (lf 8486276976612030644248))))) (node (node (node (node (lf 286727) (lf 9371765728147973521432) (lf 286727) (lf 286727)) (node (lf 26941055131661) (lf 963870381587251254) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430984) (lf 136354072559722) (lf 131956429430984) (lf 131956429430984)) (node (lf 17249067201) (lf 1130525565414785092) (lf 17249067201) (lf 17249067201))) (node (node (lf 385035) (lf 100066027585590) (lf 385035) (lf 385035)) (node (lf 101716973740181) (lf 900825483422728250) (lf 101716973740181) (lf 101716973740181)) (node (lf 140202699612375) (lf 1103512759717183496) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 882806691161735176) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768341) (lf 7084369473998944649260) (lf 18143619768341) (lf 18143619768341)) (node (lf 864795044384964764) (lf 131954281152576) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 61030076604459) (lf 1103512760656707606) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424599) (lf 7305649324896429572116) (lf 3424599) (lf 3424599))) (node (node (lf 29140078338053) (lf 8412535051706494795828) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630151028807) (lf 14362165334) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023635) (lf 1103489671985922086) (lf 2023635) (lf 2023635)) (node (lf 12214255627) (lf 7674701308757696561188) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 872488965) (lf 8855337958876459368472) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 9150449851752004452406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 679957) (lf 9150621013826612281444) (lf 679957) (lf 679957)) (node (lf 3514795) (lf 5460866824533992112136) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 119859653607488) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1117002666804314170) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 134702523580428) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 666609712812425228) (lf 3375413) (lf 3375413))) (node (node (lf 828746454143238280) (lf 8412580083304722071596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 9150611986836148224064) (lf 12953575607) (lf 12953575607)) (node (lf 62129856897071) (lf 134701180551200) (lf 62129856897071) (lf 62129856897071)) (node (lf 3359083) (lf 6272631657866327261206) (lf 3359083) (lf 3359083))) (node (node (lf 125906229502117) (lf 8412580087702768582708) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121538) (lf 17047486590) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121147447) (lf 1130512369530224682) (lf 8121147447) (lf 8121147447)) (node (lf 15435874311) (lf 882806693443436586) (lf 15435874311) (lf 15435874311)))) (node (node (node (lf 13221601413) (lf 1144034162321113112) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446929) (lf 12214681654) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 1144050653250650218) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 7674512142180183867400) (lf 3211535) (lf 3211535))) (node (node (lf 10182836929063844724740) (lf 15436316774) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719541) (lf 14630600762) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892455) (lf 1103478675661520916) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 6493929530858903093260) (lf 3244351) (lf 3244351))) (node (node (lf 846763051944411276) (lf 139649520484396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151792) (lf 126457259802696) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17047609574) (lf 134703730999328) (lf 17047609574) (lf 17047609574)) (node (lf 3449251) (lf 7453376400973216923670) (lf 3449251) (lf 3449251))) (node (node (lf 11879637157) (lf 15033860148) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614601) (lf 1026940576170016854) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577650871) (lf 1130514568956166192) (lf 16577650871) (lf 16577650871)) (node (lf 963856092365504536) (lf 891820490707484740) (lf 963856092365504536) (lf 963856092365504536)))) (node (node (node (lf 109961364447364) (lf 119858311430188) (lf 109961364447364) (lf 109961364447364)) (node (lf 3959873587) (lf 1035951071812173878) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 1103478674856214536) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162395) (lf 855758700152094728) (lf 3162395) (lf 3162395))) (node (node (lf 47832447000599) (lf 1035953269090599012) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711688377) (lf 1117024657037197370) (lf 16711688377) (lf 16711688377)) (node (lf 1108016365720617126) (lf 1130494776001740822) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342663) (lf 1071957875780075532) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 9150611975841031946284) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 8855464086054305038408) (lf 15235375299) (lf 15235375299)) (node (lf 1153054011731607728) (lf 1103489671851704356) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 1116976278524854279) (lf 855780690384781344) (lf 1116976278524854279) (lf 1116976278524854279))) (node (node (lf 32438747504683) (lf 1080987067951743028) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 9150666042126304673878) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 138003608961118) (lf 2007229) (lf 2007229)) (lf 98966247473176)))) (node (node (node (node (lf 286739) (lf 1026904284635545624) (lf 286739) (lf 286739)) (node (lf 1351104630041640972) (lf 1035927976698921014) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 131956429430984) (lf 1035953273654001764) (lf 131956429430984) (lf 131956429430984)) (node (lf 17248952545) (lf 1130517868967493702) (lf 17248952545) (lf 17248952545))) (node (node (lf 9961593105863934033926) (lf 1035927980323160118) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 103915996881045) (lf 123158187737146) (lf 103915996881045) (lf 103915996881045)) (node (lf 1144037465621479638) (lf 1103464381473275916) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162411) (lf 7231979435594699227144) (lf 3162411) (lf 3162411))) (node (node (lf 1261025489527685140) (lf 981884785868062764) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956091) (lf 9371909865326282195008) (lf 69823350956091) (lf 69823350956091)) (node (lf 1630361895557480490) (lf 1130494776270176282) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3318163) (lf 891813891221798932) (lf 3318163) (lf 3318163))) (node (node (lf 10773348923200854310916) (lf 9371765743541136310324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 1835226) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056371) (lf 1130514568285077542) (lf 2056371) (lf 2056371)) (node (lf 109955995090951) (lf 855785095410728998) (lf 109955995090951) (lf 109955995090951)))) (node (node (node (lf 1409392645) (lf 125354526933016) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 1008916279908171830) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 1144039658134257764) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211529) (lf 6493884492663606050824) (lf 3211529) (lf 3211529))) (node (node (lf 5570256915) (lf 1116998271174115392) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091751) (lf 15301640250) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 1103490769752735756) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 6493920523659648335884) (lf 3506485) (lf 3506485))) (node (node (lf 155035032051722) (lf 109962706092076) (lf 155035032051722) (lf 155035032051722)) (node (lf 139650863194294) (lf 9150620994035402981440) (lf 139650863194294) (lf 139650863194294)) (node (lf 69826438324303) (lf 134701583253536) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 828753600967917590) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 9150449850652492824628) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 136354743648356) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 1130525563669954602) (lf 7986798679) (lf 7986798679)) (node (lf 125359358771211) (lf 1071957877793341482) (lf 125359358771211) (lf 125359358771211)))) (node (node (node (lf 73735) (lf 8855464059666025971736) (lf 73735) (lf 73735)) (node (lf 11216124835161333678096) (lf 981902378725457974) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711868617) (lf 1103463281693196296) (lf 16711868617) (lf 16711868617)) (node (lf 3326223) (lf 6493929528659879837704) (lf 3326223) (lf 3326223))) (node (node (lf 99516339658901) (lf 17046929534) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 1035953265466703930) (lf 12953526455) (lf 12953526455)) (node (lf 61029808365607) (lf 1130507970007253012) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408193) (lf 738667307118886924) (lf 3408193) (lf 3408193))) (node (node (lf 1826971) (lf 963864885371519020) (lf 1826971) (lf 1826971)) (node (lf 4765294659) (lf 139651399532616) (lf 4765294659) (lf 4765294659)) (node (lf 62129856716849) (lf 138003608223776) (lf 62129856716849) (lf 62129856716849)) (node (lf 3219847) (lf 792718200034033690) (lf 3219847) (lf 3219847))) (node (node (lf 11879637129) (lf 131953475846196) (lf 11879637129) (lf 11879637129)) (node (lf 13490495625) (lf 1144034166481862742) (lf 13490495625) (lf 13490495625)) (node (lf 17249018103) (lf 1130525564072607792) (lf 17249018103) (lf 17249018103)) (node (lf 1035913686403563544) (lf 1071965575314260038) (lf 1035913686403563544) (lf 1035913686403563544)))) (node (node (node (lf 614411) (lf 98966515957812) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 8855464076158700388406) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 1103486371437723656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293467) (lf 936823494652723208) (lf 3293467) (lf 3293467))) (node (node (lf 10256777044238889312274) (lf 1080990364876013670) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 34638576050203) (lf 981894682815037504) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040457) (lf 1130500273559961622) (lf 6913040457) (lf 6913040457)) (node (lf 3342667) (lf 828744804740546580) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 9150620983040286703660) (lf 11208532131) (lf 11208532131)) (node (lf 6778560517) (lf 8855473093253559795784) (lf 6778560517) (lf 6778560517)) (node (lf 974899) (lf 1130514568150859812) (lf 974899) (lf 974899)) (node (lf 125354795368455) (lf 130854232637472) (lf 125354795368455) (lf 125354795368455))) (node (node (lf 58827831894059) (lf 9371972909123995729972) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 15034171498) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 1130511271360757822) (lf 69826438225983) (lf 69826438225983)) (lf 8855247886883911794712)))) (node (node (node (node (lf 1204357) (lf 1143997876692008984) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 7379562420672666271798) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1080990369439416422) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 1103496271471706186) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 109961632350266) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 1080969471201902650) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17248821457) (lf 137998104789004) (lf 17248821457) (lf 17248821457)) (node (lf 3309867) (lf 7305793433487435923464) (lf 3309867) (lf 3309867))) (node (node (lf 10268893333) (lf 9150404810258172526636) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 119859653197888) (lf 34638576148527) (lf 34638576148527)) (node (lf 131957302001836) (lf 1130507970409906202) (lf 131957302001836) (lf 131957302001836)) (node (lf 3457381) (lf 8781559987581718446100) (lf 3457381) (lf 3457381))) (node (node (lf 15369281699) (lf 1026919677798334516) (lf 15369281699) (lf 15369281699)) (node (lf 118210990497987) (lf 16107913328) (lf 118210990497987) (lf 118210990497987)) (node (lf 9224480056518695862450) (lf 1130525563401519142) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 125351036928011) (lf 936849888703545382) (lf 125351036928011) (lf 125351036928011)))) (node (node (node (lf 4630683653) (lf 136349643374616) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 8855337975369133785142) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419007622332438) (lf 1080990361923174502) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326217) (lf 5534689829625983565832) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 123158725361736) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 17046683706) (lf 105015642841239) (lf 105015642841239)) (node (lf 6778560549) (lf 1130534357749841932) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 7305577262904345001996) (lf 3424567) (lf 3424567))) (node (node (lf 119857237680274) (lf 9371846803936382615596) (lf 119857237680274) (lf 119857237680274)) (node (lf 175926223028256) (lf 1144019866924957760) (lf 175926223028256) (lf 175926223028256)) (node (lf 110620845065368920025317422) (lf 16443179040) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359091) (lf 855785094336987158) (lf 3359091) (lf 3359091))) (node (node (lf 10847144907794593103878) (lf 1008916279773954100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416069) (lf 136354877866086) (lf 5436416069) (lf 5436416069)) (node (lf 16712130791) (lf 138001058758704) (lf 16712130791) (lf 16712130791)) (node (lf 1117024657037197319) (lf 891813893100847152) (lf 1117024657037197319) (lf 1117024657037197319)))) (node (node (node (lf 1122313) (lf 9150620972045170425880) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 9371909859828724056118) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101141145) (lf 1130488177992351752) (lf 15101141145) (lf 15101141145)) (node (lf 3211543) (lf 7305586267904576503816) (lf 3211543) (lf 3211543))) (node (node (lf 702645114753925252) (lf 1144031963566293078) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711622839) (lf 1144039658134208570) (lf 16711622839) (lf 16711622839)) (node (lf 127008828350631) (lf 1103503964429336596) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178821) (lf 909804095509102604) (lf 3178821) (lf 3178821))) (node (node (lf 122058542629014) (lf 1035947772606201900) (lf 122058542629014) (lf 122058542629014)) (node (lf 13356277955) (lf 1035947774485250120) (lf 13356277955) (lf 13356277955)) (node (lf 141303419363505) (lf 1103475378200330276) (lf 141303419363505) (lf 141303419363505)) (node (lf 3408255) (lf 765702099425329184) (lf 3408255) (lf 3408255))) (node (node (lf 12416491657) (lf 8855401024664405458996) (lf 12416491657) (lf 12416491657)) (node (lf 1486230763019452426) (lf 8855464093750886432854) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2056411) (lf 138001461477438) (lf 2056411) (lf 2056411)) (node (lf 1144000077460652056) (lf 8781532989073698357310) (lf 1144000077460652056) (lf 1144000077460652056)))) (node (node (node (lf 9887652990688889487364) (lf 119858848301108) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 819754100241744018) (lf 8855473083357955145782) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 192422991355982) (lf 1103490769484300296) (lf 192422991355982) (lf 192422991355982)) (node (lf 3244321) (lf 828753600028393480) (lf 3244321) (lf 3244321))) (node (node (lf 12282175639) (lf 1144046257217454192) (lf 12282175639) (lf 12282175639)) (node (lf 1414164371814563866) (lf 8855337980866691924032) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8121098341) (lf 1103489670912180246) (lf 8121098341) (lf 8121098341)) (node (lf 3260753) (lf 738671705165398036) (lf 3260753) (lf 3260753))) (node (node (lf 11476983971) (lf 1144008871808679980) (lf 11476983971) (lf 11476983971)) (node (lf 125357748953282) (lf 1117002666804592712) (lf 125357748953282) (lf 125357748953282)) (node (lf 1666396739890462770) (lf 1130534359360454692) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 11543085063) (lf 999907975236206624) (lf 11543085063) (lf 11543085063))) (node (node (lf 90068884532267569981440010) (lf 1116991671688314932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 125358956167268) (lf 7449862223) (lf 7449862223)) (node (lf 140203773386943) (lf 1130517868430622782) (lf 140203773386943) (lf 140203773386943)) (lf 7084369463003828371480))))) (node (node (node (node (node (lf 155653) (lf 819738702179123224) (lf 155653) (lf 155653)) (node (lf 1400994) (lf 864791188308705334) (lf 1400994) (lf 1400994)) (node (lf 1513271052884099088) (lf 1080990369036763238) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 17249067257) (lf 1130514570298343492) (lf 17249067257) (lf 17249067257))) (node (node (lf 139271) (lf 1080962877085319220) (lf 139271) (lf 139271)) (node (lf 1387137825643986964) (lf 9150666024534118629430) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140202833862871) (lf 1130517864806744072) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227941) (lf 7010528434717234380808) (lf 3227941) (lf 3227941))) (node (node (lf 14429905047) (lf 8412526040109193527340) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 125357211287616) (lf 12685058221) (lf 12685058221)) (node (lf 1621357445350457416) (lf 1130517865746268182) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3539285) (lf 882786895388737556) (lf 3539285) (lf 3539285))) (node (node (lf 8338730055520019054755) (lf 7379517383576880857140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125357748953220) (lf 14631485526) (lf 125357748953220) (lf 125357748953220)) (node (lf 2007219) (lf 138001058676774) (lf 2007219) (lf 2007219)) (node (lf 1026919677798285319) (lf 855785095276511268) (lf 1026919677798285319) (lf 1026919677798285319)))) (node (node (node (lf 1597603) (lf 109961363914776) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 8412580088802280210486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1144046261780856944) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 1103512764549021776) (lf 3285391) (lf 3285391))) (node (node (lf 5436088337) (lf 136349911810106) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 1026930672914726970) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181492323) (lf 1130496974353940492) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 8191264170624869285896) (lf 3244337) (lf 3244337))) (node (node (lf 10268876937) (lf 1144008871808286764) (lf 10268876937) (lf 10268876937)) (node (lf 11732696719620923932718) (lf 8486529200181396406336) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 62129856929839) (lf 1130517866014703642) (lf 62129856929839) (lf 62129856929839)) (node (lf 3228009) (lf 882787994900365334) (lf 3228009) (lf 3228009))) (node (node (lf 12148056197) (lf 1144013269854797876) (lf 12148056197) (lf 12148056197)) (node (lf 126457260597442) (lf 1835114) (lf 126457260597442) (lf 126457260597442)) (node (lf 8523817079) (lf 138001058709546) (lf 8523817079) (lf 8523817079)) (node (lf 1144019866924613639) (lf 8781559997477323096102) (lf 1144019866924613639) (lf 1144019866924613639)))) (node (node (node (lf 13221568645) (lf 1026940572009267224) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446959) (lf 15033876534) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967038103) (lf 9372063008604333998182) (lf 14967038103) (lf 14967038103)) (node (lf 3293453) (lf 828743704423596040) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 1786012) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 15034171450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1099004218327990436) (lf 1103472078591655956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473723) (lf 675616912067182604) (lf 3473723) (lf 3473723))) (node (node (lf 86321998758028) (lf 126455380754476) (lf 86321998758028) (lf 86321998758028)) (node (lf 869299194305118384) (lf 14631370824) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16108085478) (lf 138001863180320) (lf 16108085478) (lf 16108085478)) (node (lf 3375481) (lf 7231979443291280621590) (lf 3375481) (lf 3375481))) (node (node (lf 15503515811) (lf 9371846808334429126708) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 139654083887216) (lf 13490512069) (lf 13490512069)) (node (lf 17114783927) (lf 1103490772168654896) (lf 17114783927) (lf 17114783927)) (node (lf 864776900563173400) (lf 936853188446388286) (lf 864776900563173400) (lf 864776900563173400)))) (node (node (node (lf 10268778629) (lf 9372062965723380514840) (lf 10268778629) (lf 10268778629)) (node (lf 3959857203) (lf 1080983769551077430) (lf 3959857203) (lf 3959857203)) (node (lf 136353804779672) (lf 1103473177297993736) (lf 136353804779672) (lf 136353804779672)) (node (lf 3408153) (lf 765686706262507528) (lf 3408153) (lf 3408153))) (node (node (lf 1237015) (lf 125359359230052) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 131948912394298) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720846502) (lf 1103472078725873686) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227975) (lf 828759097855049740) (lf 3227975) (lf 3227975))) (node (node (lf 1297071879269580816) (lf 8486529189186280128556) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 14161600707) (lf 1144037464077221960) (lf 14161600707) (lf 14161600707)) (node (lf 1153054011731837104) (lf 138001058660388) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 900803493189845003) (lf 891803990382395424) (lf 900803493189845003) (lf 900803493189845003))) (node (node (lf 101166882275464) (lf 1144034164200161332) (lf 101166882275464) (lf 101166882275464)) (node (lf 1786059) (lf 9371981935014948159574) (lf 1786059) (lf 1786059)) (node (lf 2105581) (lf 138002266783818) (lf 2105581) (lf 2105581)) (lf 774702705905336344)))) (node (node (node (node (lf 155659) (lf 864774695634288664) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 119858981716022) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034097864) (lf 139652607492202) (lf 15034097864) (lf 15034097864)) (node (lf 17249018097) (lf 1130534361507938372) (lf 17249018097) (lf 17249018097))) (node (node (lf 385031) (lf 900819991501799478) (lf 385031) (lf 385031)) (node (lf 99517816152213) (lf 12885426234) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967070935) (lf 1130534357481406472) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 891813890416492552) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 7379517379178834346028) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 58830516477995) (lf 1130534358420930582) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490135) (lf 828753600833699860) (lf 3490135) (lf 3490135))) (node (node (lf 55528894341157) (lf 819754095341912116) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 131955757547606) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023603) (lf 1130511269750145062) (lf 2023603) (lf 2023603)) (node (lf 1026920777309929479) (lf 8781505953182282924068) (lf 1026920777309929479) (lf 1026920777309929479)))) (node (node (node (lf 1409359877) (lf 9371846792941266337816) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 9371810780636921724982) (lf 3288719403) (lf 3288719403)) (node (lf 565269) (lf 9371981942711529554020) (lf 565269) (lf 565269)) (node (lf 3547567) (lf 630578716770140168) (lf 3547567) (lf 3547567))) (node (node (lf 5570207763) (lf 123158188490816) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 1144024264971190330) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 138001058463756) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 6051198665889813790732) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 864785693569187884) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 9371972915721065496640) (lf 140200686117047) (lf 140200686117047)) (node (lf 69826572574799) (lf 137999715434528) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391851) (lf 6493992586751244533782) (lf 3391851) (lf 3391851))) (node (node (lf 125905692565637) (lf 8486367063997741006900) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 126459138850916) (lf 1646665) (lf 1646665)) (node (lf 8523800679) (lf 1130514568553513002) (lf 8523800679) (lf 8523800679)) (node (lf 15435874315) (lf 891813892698193962) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 11074183301) (lf 1080987066072694808) (lf 11074183301) (lf 11074183301)) (node (lf 11215908654132681342992) (lf 131953610063926) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101255881) (lf 9372063014101892137072) (lf 15101255881) (lf 15101255881)) (node (lf 3244303) (lf 8191020976244990836744) (lf 3244303) (lf 3244303))) (node (node (lf 99516071190675) (lf 1278058) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 139652607492154) (lf 12416639157) (lf 12416639157)) (node (lf 7449927751) (lf 134702523645972) (lf 7449927751) (lf 7449927751)) (node (lf 3277119) (lf 828744804203675660) (lf 3277119) (lf 3277119))) (node (node (lf 103364630315148) (lf 981902378054369324) (lf 103364630315148) (lf 103364630315148)) (node (lf 1153027620231119024) (lf 13422641224) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1974385) (lf 138002265882656) (lf 1974385) (lf 1974385)) (node (lf 3506553) (lf 8191246163922941165590) (lf 3506553) (lf 3506553))) (node (node (lf 12416508069) (lf 125356405981236) (lf 12416508069) (lf 12416508069)) (node (lf 13490512009) (lf 1035947775424774230) (lf 13490512009) (lf 13490512009)) (node (lf 9372063017957162926262) (lf 1103496269726875696) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 119857237655576) (lf 936856486981271620) (lf 119857237655576) (lf 119857237655576)))) (node (node (node (lf 106507) (lf 1035922482765021228) (lf 106507) (lf 106507)) (node (lf 3959840803) (lf 1080987068085960758) (lf 3959840803) (lf 3959840803)) (node (lf 1126021967331868826) (lf 1130500272620437512) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195163) (lf 882780298318970888) (lf 3195163) (lf 3195163))) (node (node (lf 47832446984211) (lf 1080989265364385892) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622809) (lf 1144050653250650170) (lf 16711622809) (lf 16711622809)) (node (lf 9076870067985174806694) (lf 1103475377260806166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162443) (lf 7231979437793722482700) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 9371972904725949218860) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 9150611991234194735176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153054011597390000) (lf 1130511269615927332) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 1116976278524854283) (lf 104465953177632) (lf 1116976278524854283) (lf 1116976278524854283))) (node (node (lf 58827026571307) (lf 8486529193584326639668) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 9372026971011221946454) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 134706147819630) (lf 1941693) (lf 1941693)) (lf 8412526029114077249560)))) (node (node (node (node (lf 548883) (lf 83569997725720) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 100062672142390) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 125359358820452) (lf 1728595) (lf 1728595)) (node (lf 17248952513) (lf 1130525565549002822) (lf 17248952513) (lf 17248952513))) (node (node (lf 1140957193) (lf 1080963976596946998) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 1026926274868150330) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101321425) (lf 1130485979237498892) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 7305766411889671651336) (lf 3195179) (lf 3195179))) (node (node (lf 1261021641035644936) (lf 8412535047308448284716) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356211759) (lf 123159933616192) (lf 35738356211759) (lf 35738356211759)) (node (lf 16175177957) (lf 1130496975293464602) (lf 16175177957) (lf 16175177957)) (node (lf 3342687) (lf 7231979442191768993812) (lf 3342687) (lf 3342687))) (node (node (lf 10773348927599370608644) (lf 864790088797077556) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 98531217821732469624815622) (lf 15302606948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859795) (lf 1103496269055787046) (lf 1859795) (lf 1859795)) (node (lf 475147) (lf 882806693175001126) (lf 475147) (lf 475147)))) (node (node (node (lf 2483134469) (lf 126454038577176) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 8412616117599299239990) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 9150666049822886068324) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 7010393326728413020168) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 1144019868938387520) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 15435874362) (lf 105015777091735) (lf 105015777091735)) (node (lf 1035953273856082082) (lf 1130512367516958732) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 828743704692031500) (lf 3522869) (lf 3522869))) (node (node (lf 1270046982567772170) (lf 8486403088396713525292) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1581121) (lf 9371981922920320254016) (lf 1581121) (lf 1581121)) (node (lf 69826438324271) (lf 138000118136864) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309935) (lf 6494019608349008805910) (lf 3309935) (lf 3309935))) (node (node (lf 56628540137507) (lf 9371810779537410097204) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436416071) (lf 139653278580836) (lf 5436416071) (lf 5436416071)) (node (lf 7986798647) (lf 1103512761998884906) (lf 7986798647) (lf 7986798647)) (node (lf 1080989262411497479) (lf 7231979454286396899370) (lf 1080989262411497479) (lf 1080989262411497479)))) (node (node (node (lf 188423) (lf 9150611964845915668504) (lf 188423) (lf 188423)) (node (lf 11216124835161333661712) (lf 963870382929657910) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430052505) (lf 1130484879457419272) (lf 14430052505) (lf 14430052505)) (node (lf 3178773) (lf 828744803935240200) (lf 3178773) (lf 3178773))) (node (node (lf 99516071190661) (lf 119861130002518) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 125351439925306) (lf 106115288719513) (lf 106115288719513)) (node (lf 56631493189671) (lf 1103489670777962516) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440961) (lf 765688905285763084) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 8855401020266358947884) (lf 1564823) (lf 1564823)) (node (lf 5033730115) (lf 8855401035659521736776) (lf 5033730115) (lf 5033730115)) (node (lf 7583965233) (lf 134706147213344) (lf 7583965233) (lf 7583965233)) (node (lf 3416479) (lf 828753601236353050) (lf 3416479) (lf 3416479))) (node (node (lf 12416508041) (lf 136351522422836) (lf 12416508041) (lf 12416508041)) (node (lf 14027399305) (lf 1080987070233444438) (lf 14027399305) (lf 14027399305)) (node (lf 16712130745) (lf 1103512762401538096) (lf 16712130745) (lf 16712130745)) (node (lf 85772108382232) (lf 7305793463174249873470) (lf 85772108382232) (lf 85772108382232)))) (node (node (node (lf 1155085) (lf 864790094971142196) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 9150611981338590085174) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 1130507969201946632) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 6272631650169745866760) (lf 3326235) (lf 3326235))) (node (node (lf 10256777044238889312262) (lf 1117019161895043174) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 32439015923739) (lf 1008916280579260480) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121098343) (lf 134702523662358) (lf 8121098343) (lf 8121098343)) (node (lf 3178833) (lf 7010438369321756573716) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 9371981911925203976236) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 9150620998433449492552) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811091) (lf 1103496268921569316) (lf 811091) (lf 811091)) (node (lf 125354795368459) (lf 882809985133166624) (lf 125354795368459) (lf 125354795368459))) (node (node (lf 90067113590792198824411146) (lf 8855473082258443518004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 131956429504624) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640414) (lf 1130512370872401982) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 9150395792063801491480)))) (node (node (node (node (lf 1335429) (lf 105563317338136) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 1117019166458445926) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 1130517869235929162) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 14631010362) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424645268) (lf 1116998268757737530) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140752589668560) (lf 1103472078054785036) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 7674728314962298044424) (lf 3391789) (lf 3391789))) (node (node (lf 101715094462601) (lf 9371765739143089799212) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705591) (lf 1080983770222166080) (lf 69823216705591) (lf 69823216705591)) (node (lf 1957999) (lf 1103489671180615706) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 738672804677025814) (lf 3506533) (lf 3506533))) (node (node (lf 125905692565667) (lf 1035926877187293236) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 16644784248) (lf 127007083520195) (lf 127007083520195)) (node (lf 2040053) (lf 1103512761730449446) (lf 2040053) (lf 2040053)) (node (lf 7114014727) (lf 999900283486847014) (lf 7114014727) (lf 7114014727)))) (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 9150485880549023481910) (lf 7449468967) (lf 7449468967)) (node (lf 14967038163) (lf 1117019159479009382) (lf 14967038163) (lf 14967038163)) (node (lf 3178765) (lf 6051198663690790535176) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 1026930676673052744) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 123159664312378) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603336999258325028) (lf 1103464382010146836) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 7453151215494289850380) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 117659287601196) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 9150666030031676768320) (lf 175926222913568) (lf 175926222913568)) (node (lf 110621361578709332299202606) (lf 16845832224) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3391859) (lf 882806692101259286) (lf 3391859) (lf 3391859))) (node (node (lf 10847144912192639614982) (lf 8412616116499787612212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 139653412798566) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130775) (lf 1103486374122078256) (lf 16712130775) (lf 16712130775)) (node (lf 774704908015599640) (lf 8781505959779352690736) (lf 774704908015599640) (lf 774704908015599640)))) (node (node (node (lf 9739988966106397196292) (lf 1080947480969691160) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16174817457) (lf 123159933534262) (lf 16174817457) (lf 16174817457)) (node (lf 16711950489) (lf 134699301470216) (lf 16711950489) (lf 16711950489)) (node (lf 3227927) (lf 7453160220494521352200) (lf 3227927) (lf 3227927))) (node (node (lf 810733705035423890) (lf 15034171548) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526453) (lf 126450951569466) (lf 12953526453) (lf 12953526453)) (node (lf 135805726941383) (lf 1103512760522489876) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195205) (lf 999876089398689804) (lf 3195205) (lf 3195205))) (node (node (lf 35736342700049) (lf 119858311020588) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 1144034165542338632) (lf 13624713411) (lf 13624713411)) (node (lf 132507191877809) (lf 1130496975964553252) (lf 132507191877809) (lf 132507191877809)) (node (lf 3441023) (lf 792723697592205344) (lf 3441023) (lf 3441023))) (node (node (lf 12416589961) (lf 9150548929844295155764) (lf 12416589961) (lf 12416589961)) (node (lf 12175328513094792527882) (lf 9371972927815693402198) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105595) (lf 134703329247300) (lf 2105595) (lf 2105595)) (node (lf 7379472332187444281368) (lf 7674737351848366751806) (lf 7379472332187444281368) (lf 7379472332187444281368)))) (node (node (node (lf 95118293049477) (lf 123157383184436) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 9150620988537844842550) (lf 1482805) (lf 1482805)) (node (lf 1576329145188270158) (lf 1130512367248523272) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3277089) (lf 7010510420318724866056) (lf 3277089) (lf 3277089))) (node (node (lf 14429659287) (lf 1144050655263965304) (lf 14429659287) (lf 14429659287)) (node (lf 1414162721943142426) (lf 9371846814931498893376) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7584129097) (lf 1130511268676403222) (lf 7584129097) (lf 7584129097)) (node (lf 3342673) (lf 747678904554356756) (lf 3342673) (lf 3342673))) (node (node (lf 12013854883) (lf 9150666019036560490540) (lf 12013854883) (lf 12013854883)) (node (lf 109964384813188) (lf 1144024264971468872) (lf 109964384813188) (lf 109964384813188)) (node (lf 2023669) (lf 1130496976098770982) (lf 2023669) (lf 2023669)) (node (lf 11543085067) (lf 828753601907441700) (lf 11543085067) (lf 11543085067))) (node (node (lf 11544125602) (lf 1144013269855191092) (lf 11544125602) (lf 11544125602)) (node (lf 1712209) (lf 1080989269525135460) (lf 1712209) (lf 1712209)) (node (lf 9445881521099734106334) (lf 1130525565012131902) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 7379517368183718068248))))) (node (node (node (node (node (lf 286725) (lf 8855256894083166552088) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 900819985864540214) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 1144040763820064870) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249067249) (lf 1103496271069052996) (lf 17249067249) (lf 17249067249))) (node (node (lf 385041) (lf 1116991674104348724) (lf 385041) (lf 385041)) (node (lf 169328347742228) (lf 9372026953419035902006) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321431) (lf 1103503963624030216) (lf 15101321431) (lf 15101321431)) (node (lf 3326245) (lf 7305676339897124077576) (lf 3326245) (lf 3326245))) (node (node (lf 963870386017198226) (lf 9150395803058917769260) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058205) (lf 126456722931776) (lf 12685058205) (lf 12685058205)) (node (lf 1621361844068073544) (lf 1103503964563554326) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3359063) (lf 891794094777696276) (lf 3359063) (lf 3359063))) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 125358687682646) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 1103486373450989606) (lf 2056439) (lf 2056439)) (node (lf 1026919677798285323) (lf 7231979450987862016036) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 106663500726404) (lf 981894680130682904) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709976289488486540) (lf 8486367065097252634678) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981902380672499858) (lf 1035953265735155812) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3318163) (lf 1130534362313244752) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 139648446742586) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 1035937872303685690) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7181459523) (lf 1103478675124649996) (lf 7181459523) (lf 7181459523)) (node (lf 3260721) (lf 5534689831825006821388) (lf 3260721) (lf 3260721))) (node (node (lf 12416393365) (lf 105564659515436) (lf 12416393365) (lf 12416393365)) (node (lf 11732696719620923899950) (lf 1026926275271098432) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 69826572574823) (lf 1130525562596212762) (lf 69826572574823) (lf 69826572574823)) (node (lf 3309929) (lf 891795194289324054) (lf 3309929) (lf 3309929))) (node (node (lf 15369412773) (lf 7379562419573154644020) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575462789314) (lf 16107962480) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121147495) (lf 1130507971483648042) (lf 8121147495) (lf 8121147495)) (node (lf 1144019866924613643) (lf 828759099868315690) (lf 1144019866924613643) (lf 1144019866924613643)))) (node (node (node (lf 10000375941) (lf 1035947771264024600) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605713) (lf 125356540198966) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430036119) (lf 1117024657037197418) (lf 14430036119) (lf 14430036119)) (node (lf 3326221) (lf 7305577260705321746440) (lf 3326221) (lf 3326221))) (node (node (lf 3556941843) (lf 1835164) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651826838) (lf 125358956118074) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003074083391570215076) (lf 1103473178103300116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 6051207673089068548108) (lf 3522875) (lf 3522875))) (node (node (lf 103364630364308) (lf 131952938975276) (lf 103364630364308) (lf 103364630364308)) (node (lf 9445602264933595545776) (lf 15034024008) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17047617775) (lf 134703462531104) (lf 17047617775) (lf 17047617775)) (node (lf 3408249) (lf 7305766419586253045782) (lf 3408249) (lf 3408249))) (node (node (lf 15503646887) (lf 117659824472116) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 139654620758136) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781975) (lf 1130512369932877872) (lf 16577781975) (lf 16577781975)) (node (lf 900805697582202904) (lf 999903583229689918) (lf 900805697582202904) (lf 900805697582202904)))) (node (node (node (lf 13490004101) (lf 810742501396086828) (lf 13490004101) (lf 13490004101)) (node (lf 3557187619) (lf 1144034164334379062) (lf 3557187619) (lf 3557187619)) (node (lf 136354475868312) (lf 1130494775062216712) (lf 136354475868312) (lf 136354475868312)) (node (lf 3424537) (lf 792708304429383688) (lf 3424537) (lf 3424537))) (node (node (lf 30238247673875) (lf 126458870857830) (lf 30238247673875) (lf 30238247673875)) (node (lf 136901614280857) (lf 136347495776314) (lf 136901614280857) (lf 136901614280857)) (node (lf 1071983720075411622) (lf 1130493676490096662) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260743) (lf 855785093665898508) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 1026915280154820652) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 8486529204579442917448) (lf 15235342531) (lf 15235342531)) (node (lf 1085498367919390896) (lf 1103486373316771876) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 10200743943) (lf 792726996127137824) (lf 10200743943) (lf 10200743943))) (node (node (lf 101166882259080) (lf 1026943872423198772) (lf 101166882259080) (lf 101166882259080)) (node (lf 14631395522) (lf 1117010363385987158) (lf 14631395522) (lf 14631395522)) (node (lf 2105533) (lf 134704134553680) (lf 2105533) (lf 2105533)) (lf 9150359763266782461976)))) (node (node (node (node (lf 286731) (lf 900803493190123544) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 123157516599350) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107839688) (lf 1117024663613931632) (lf 16107839688) (lf 16107839688)) (node (lf 17249018081) (lf 1130514570432561222) (lf 17249018081) (lf 17249018081))) (node (node (lf 647175) (lf 12215091254) (lf 647175) (lf 647175)) (node (lf 103916265447589) (lf 963875879145439290) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114587355) (lf 1103463281961631756) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 936849886690279432) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768329) (lf 100067101294636) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244535) (lf 139650862661696) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545429098570) (lf 137999044313114) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3211615) (lf 855785094202769428) (lf 3211615) (lf 3211615))) (node (node (lf 10773132750418740527108) (lf 8855256909476329340980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687948871) (lf 136353804124246) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056419) (lf 1103490771497566246) (lf 2056419) (lf 2056419)) (node (lf 1026920777309929483) (lf 828755801064947750) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (node (lf 186922480205844) (lf 1080989262411546724) (lf 186922480205844) (lf 186922480205844)) (node (lf 3383707) (lf 6051162634893771505672) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 1026926278626541632) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1785914) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15369789603) (lf 1130507969470382092) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 6124985642184786214924) (lf 3424565) (lf 3424565))) (node (node (lf 1270046982567772170) (lf 9150449846254446313516) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 17114341567) (lf 1035933474525855808) (lf 17114341567) (lf 17114341567)) (node (lf 69826438324327) (lf 134701314785312) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441003) (lf 828752501456273430) (lf 3441003) (lf 3441003))) (node (node (lf 125906229436549) (lf 864790091615698996) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 15301689444) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800663) (lf 1103496269324222506) (lf 8523800663) (lf 8523800663)) (node (lf 16643981323) (lf 936849888971980842) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 13221666949) (lf 8486529178191163850776) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914795126800) (lf 136351656640566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711950551) (lf 1103458883646619656) (lf 16711950551) (lf 16711950551)) (node (lf 3260687) (lf 6051207670890045292552) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626131) (lf 16107405424) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974297) (lf 125359358771258) (lf 101717107974297) (lf 101717107974297)) (node (lf 7449927719) (lf 138001058529300) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 8412679162496524402732) (lf 1269911) (lf 1269911)) (node (lf 1153027620096901296) (lf 131954818023496) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7584211025) (lf 134704133701664) (lf 7584211025) (lf 7584211025)) (node (lf 3539321) (lf 8191264178321450680342) (lf 3539321) (lf 3539321))) (node (node (lf 11208532105) (lf 126455917625396) (lf 11208532105) (lf 11208532105)) (node (lf 14027399365) (lf 119861129592918) (lf 14027399365) (lf 14027399365)) (node (lf 2039929) (lf 1130517867491098672) (lf 2039929) (lf 2039929)) (node (lf 123155772538904) (lf 999906881764573252) (lf 123155772538904) (lf 123155772538904)))) (node (node (node (lf 221195) (lf 1116987276057837612) (lf 221195) (lf 221195)) (node (lf 3959840787) (lf 8486529194683838267446) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331803290) (lf 134702523547656) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244315) (lf 891787497707929608) (lf 3244315) (lf 3244315))) (node (node (lf 10256632912558071889926) (lf 1117018062383415396) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9150449853405433594008) (lf 109964048269376) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 7584145509) (lf 1130496975025029142) (lf 7584145509) (lf 7584145509)) (node (lf 3195211) (lf 6124994653782087483412) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 1035922479409578028) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 9371972920119112007752) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 1103490771363348516) (lf 974947) (lf 974947)) (node (lf 98966515908615) (lf 107764488110112) (lf 98966515908615) (lf 98966515908615))) (node (node (lf 58827831877675) (lf 8855464075059188760628) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 125359359737956) (lf 7449747535) (lf 7449747535)) (node (lf 1153058959936815292) (lf 138004682702958) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 8486313005409049673752)))) (node (node (node (node (lf 548899) (lf 1080947480969297944) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 1116992771199549494) (lf 97318390292621) (lf 97318390292621)) (node (lf 712787) (lf 1080989269927788644) (lf 712787) (lf 712787)) (node (lf 17248821441) (lf 1103512763877933126) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214731789) (lf 1116992773615976502) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759956) (lf 1035933474257109050) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17248821471) (lf 1130488178260787212) (lf 17248821471) (lf 17248821471)) (node (lf 3244331) (lf 7674701293364533772296) (lf 3244331) (lf 3244331))) (node (node (lf 84122774184073) (lf 8486322023603420708908) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 1026940574693621824) (lf 69823350956087) (lf 69823350956087)) (node (lf 16175177901) (lf 1130500273828397082) (lf 16175177901) (lf 16175177901)) (node (lf 3514795) (lf 7453340371076686266388) (lf 3514795) (lf 3514795))) (node (node (lf 11611185315) (lf 900818886352912436) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768226848774) (lf 15436824678) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859763) (lf 1130517866820010022) (lf 1859763) (lf 1859763)) (node (lf 14630207495) (lf 891813892429758502) (lf 14630207495) (lf 14630207495)))) (node (node (node (lf 4630618117) (lf 10201415704) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 8486403093894271664182) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672326) (lf 9372026978707803340900) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260681) (lf 7305541231908302716936) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 13423050824) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 16107044922) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 1130514566540247052) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 7010429357724455305228) (lf 3359031) (lf 3359031))) (node (node (lf 14698127515) (lf 8855337969871575646252) (lf 14698127515) (lf 14698127515)) (node (lf 35738356162593) (lf 1080969471202246720) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438291535) (lf 134701985955872) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342703) (lf 828755799991205910) (lf 3342703) (lf 3342703))) (node (node (lf 56628540203047) (lf 109963242962996) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 15435907174) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 1130534359763107882) (lf 7986667575) (lf 7986667575)) (node (lf 1080989262411497483) (lf 8781505956480817807402) (lf 1080989262411497483) (lf 1080989262411497483)))) (node (node (node (lf 319495) (lf 9371972893730832941080) (lf 319495) (lf 319495)) (node (lf 12953460909) (lf 8855401025763917086774) (lf 12953460909) (lf 12953460909)) (node (lf 16711868569) (lf 1103464381204840456) (lf 16711868569) (lf 16711868569)) (node (lf 3195157) (lf 7010438362724686807048) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 1026938373254447190) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184567) (lf 1080989262411497530) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808136231) (lf 1103490770289606676) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 792710503452639244) (lf 3522881) (lf 3522881))) (node (node (lf 1826967) (lf 9150548925446248644652) (lf 1826967) (lf 1826967)) (node (lf 5033746499) (lf 9371909869724328706120) (lf 5033746499) (lf 5033746499)) (node (lf 132507192107217) (lf 138004682096672) (lf 132507192107217) (lf 132507192107217)) (node (lf 3359103) (lf 999900282681540634) (lf 3359103) (lf 3359103))) (node (node (lf 12416589989) (lf 139650057355316) (lf 12416589989) (lf 12416589989)) (node (lf 936859236700815496) (lf 1144037465016746070) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1153058410315284664) (lf 1130534360165761072) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 1080949682677350424) (lf 7674728344649111994430) (lf 1080949682677350424) (lf 1080949682677350424)))) (node (node (node (lf 9887652990688889487364) (lf 900818891990171700) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388643) (lf 9371972910223507357750) (lf 12282388643) (lf 12282388643)) (node (lf 69825364418639) (lf 1103489669972656136) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 6493992579054663139336) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044238822162438) (lf 136349911810154) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629418) (lf 8412616123096857378880) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7584145481) (lf 138001058545686) (lf 7584145481) (lf 7584145481)) (node (lf 3211601) (lf 7305586274501646270484) (lf 3211601) (lf 3211601))) (node (node (lf 12013838499) (lf 1080958476085968940) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 9371981927318366765128) (lf 125907571876035) (lf 125907571876035)) (node (lf 811059) (lf 1130525563267301412) (lf 811059) (lf 811059)) (node (lf 136349911810055) (lf 936853181466918944) (lf 136349911810055) (lf 136349911810055))) (node (node (lf 90068884478223274941366282) (lf 9150620987438333214772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 139653010899070) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640382) (lf 1130514569895690302) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 9371756720948718764056)))) (node (node (node (node (lf 1597573) (lf 8412580072309605793816) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 7896071254737473241142) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 1144040764222718054) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 1130525565817438282) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 15033663546) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 1144019866924613690) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 1130493675819008012) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 7453376393276635529224) (lf 3457325) (lf 3457325))) (node (node (lf 10268893321) (lf 864785690750566444) (lf 10268893321) (lf 10268893321)) (node (lf 69823216705583) (lf 1144034165005467712) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129856929895) (lf 1130511268944838682) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539301) (lf 792716001010778134) (lf 3539301) (lf 3539301))) (node (node (lf 12148121765) (lf 98963160514612) (lf 12148121765) (lf 12148121765)) (node (lf 127008023060679) (lf 17047437438) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007269) (lf 1130534359494672422) (lf 2007269) (lf 2007269)) (node (lf 7114014731) (lf 1071957877524906022) (lf 7114014731) (lf 7114014731)))) (node (node (node (lf 9463472261) (lf 981902376712192024) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 9371846809433940754486) (lf 7449600047) (lf 7449600047)) (node (lf 14430134423) (lf 1144040757645885542) (lf 14430134423) (lf 14430134423)) (node (lf 3195149) (lf 6124985639985762959368) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 1035937875927810120) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1026938369496236090) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 125909316706469) (lf 1130485979774369812) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359035) (lf 7674512144379207122956) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186389) (lf 14631141420) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 9372026958916594040896) (lf 106115691421873) (lf 106115691421873)) (node (lf 140203907735783) (lf 134702925594656) (lf 140203907735783) (lf 140203907735783)) (node (lf 3424627) (lf 891813891356016662) (lf 3424627) (lf 3424627))) (node (node (lf 10847144912193109417990) (lf 8486403092794760036404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4899512329) (lf 16107044970) (lf 4899512329) (lf 4899512329)) (node (lf 16712130743) (lf 1130507971886301232) (lf 16712130743) (lf 16712130743)) (node (lf 810733705034629144) (lf 882809992917844030) (lf 810733705034629144) (lf 810733705034629144)))) (node (node (node (lf 79791760533807327459983364) (lf 1116976278525526040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131954281685164) (lf 1026940574022533174) (lf 131954281685164) (lf 131954281685164)) (node (lf 136354475983048) (lf 137997836353544) (lf 136354475983048) (lf 136354475983048)) (node (lf 3277079) (lf 7674521149379438624776) (lf 3277079) (lf 3277079))) (node (node (lf 810731505810817156) (lf 126458468204646) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 1080990361923141690) (lf 106115288703129) (lf 106115288703129)) (node (lf 135805726941351) (lf 1130488178931875862) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227973) (lf 828752500785184780) (lf 3227973) (lf 3227973))) (node (node (lf 1297071879269580816) (lf 1144034163663290412) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 14161584323) (lf 1026943873765376072) (lf 14161584323) (lf 14161584323)) (node (lf 132507057660081) (lf 1103478676735262756) (lf 132507057660081) (lf 132507057660081)) (node (lf 3473791) (lf 855774093314916384) (lf 3473791) (lf 3473791))) (node (node (lf 101166882275492) (lf 1026940573888315444) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175328513094792527882) (lf 1035945569153761366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056429) (lf 138001864130628) (lf 2056429) (lf 2056429)) (node (lf 94568200896536) (lf 8781541996272953114686) (lf 94568200896536) (lf 94568200896536)))) (node (node (node (lf 94568470126724) (lf 1026919681556774964) (lf 94568470126724) (lf 94568470126724)) (node (lf 29140480991253) (lf 9371981917422762115126) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025195735) (lf 1103492968507588616) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 7305658325498614562824) (lf 3326241) (lf 3326241))) (node (node (lf 118209782161559) (lf 7379508371979579588652) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 117660629778496) (lf 12953559221) (lf 12953559221)) (node (lf 8121000009) (lf 1130512368188047382) (lf 8121000009) (lf 8121000009)) (node (lf 3391829) (lf 765693303332274196) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 9372062976718496792620) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 9150666034429723279432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056437) (lf 1103478676869480486) (lf 2056437) (lf 2056437)) (node (lf 119858310512647) (lf 7010510435711887654948) (lf 119858310512647) (lf 119858310512647))) (node (node (lf 11544125602) (lf 9150666023434607001652) (lf 11544125602) (lf 11544125602)) (node (lf 62127843434569) (lf 1117018066544164964) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445881521099734106302) (lf 1130534361105285182) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 100065759117336))))))
set_option maxRecDepth 524288 in
private def p32241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f402b864d0c421a3426781ba9b7701b404980971a7132b62ed83f507f2372c80f8dc6857b142c1ab83de811f21ac85090990bc217742ec808f069e0ccc15e81591b7608e40388cad041602646f58cf707f60154349c0930c92186c3508551049d023e11c8071210e08042ec81cd05660754199833502b2055404790530d26326c64a8c9f21363142829cd391ac231b484d8cf28d2701c410580990d25023e2ed808f07ea0fec1fc90532187407c70a50a1a132421c10090a110d5430632e80eea14b017400280ee84a309440495099a132073484c909510d617842ee85d902b205540a8834f06660a7c0e78cf7214a36ea85fd0b70125429685690a4a16742cc04950bd8e86197285dc5d9167e2cdc2978b30a173177c2ee8564a16f197485ac7430c99429663880550466027c69e8d19214a043c05790b38c9e05e407742518ca20944858c6270d5142be00483928d2708cc2ed824d20ce1a84005805500b2186c6778cff0d26407c0fb850b1a0142b603780711a2942ae0248082a1471d4432c5099a12a21ac0ac8155214201c411c90991ac2339c6968d7701460fec854810f1aca0754631509990d64254850823900e205540ac90991a7233cc6e983fb2136428c63650a980aa3832851c1d51b75426e02a802f013a043c830c05d01264184318509990d6425484c90a102d608e4038815502b217842ef82230bb617642c785870412426c85182b30666072419a824d09c61a8480f861b0d2607dc2858d0100aa414a84dc5db0146426c853c3e51a99429667b8deb00aa0fec04950a38bb6426c1f28de4a14305440aa81591b4634546778db31a6a08cc037805507f6028c04986490c361a846d282330bb20acc1998335213f1544129509d8e6619c284dc5db0a16257284cc01d0bc2177c84a90938446020a6b6cd6d18c60ecc6b85053847201c46e58d731a9a387c10480a307f6419a435c5e10bbe21ac8298cbb2126425e111909582f60812849ccbb211a37ba848c3c306fd423e2658398a11b17641a0907385660cca65dcd9f211a375c847886b1976085c6db823500e2015c2ec81591c52416c049864d0c421a34834829f20e5423e8468dd71aae176404e8c8d02aa423c839d0730665423e2c9858703ba0b12846d0531af6367c0b4886b040e0544694806f211e42340518d56a11f416c0ac8e28a11b08bc02b85d90126419c32683350c420ccc346829f0371414e65d886b040e176410c821b1b6e375c038822d02b205547148d0d1aae416c02a80a301261934310868d20a6367c8339069066a0a7c1995053997621ac10c8db700e2086c6eb822d02b238a482d81551a1a01546ab80a30126192430d86a1040e09342ec833520a60cca83ad0750d1142263a88688997732ec43590871aae025c03685e10bbe42246db822902b205547148d0d211e043c846508f80aa416c3128093046a072c6cf508d83b23232845c7530cd9422665d886b210e355c04b806d040e08546bd803502a234a403b863d0c3619ac0aa8d0d015e04c2843c5e10bbe089c115908582ea0812841c7510dc14206336907f8ea6192a435cdef040236dc2ec8d5710d6375c1a08333053e0ad41598d0d1b3e01540b6823503ae07740dc8d7b191a1a24017809d021e41f630d863100b921ae1008db710d608246bd8d5703b6323402980a3045a01c40ac81551c52343482d810f1c1b024c312c64907ff186c33b81608717028c02b815f0cee19ec33e861b0c42189432486890c6a1a9c04981bb00c6017412984cb07160ffc0188e191c4e400c706507b8cbe1ccc347507981de017483bc65920eb1d44318486b82a221aa839c3411bdd41c601f8082a0df189c348506d8eb61cb63aa872ca0d71a4404986270ca141a60b681b8a0cf0934832c09320c71a84830c7510c9121ae2f085db10d6417e0a48147008e020a82ec04700fd416e2ed83f707e6386480f8e20a0b311d424e50578b1e161c0e384e4a0ab069c80d5053856637ba828c5d90a951af62a585648bff181c29f85fe8c5b18b435e5033a0661afa827c17d02fe166a315c62b0e99413681b862f8c5e1d5a825c0ff058941262d285f8a05b40b435f504784ca41162e8828320871d1c820c7550d5940fe2d0903e8c5f18bc3a285d0a07f09c414b503d8b3a18342eb503b8b4a17420bbc177004d40e631786d0a06f16c42fc46b78da21abe3ac86b68c531abc19d86290da940d63ab90338eb21aaa818c263050540be07582aa8e7f1cfc2bd46698c5619a2816c7590e8940ae31486bb05551c1e3ac8706a0531d2c357433d8496057419e502780321b6c3a88618a04b18142eb50238b620c5c15450218036008c1be501f86c60f9a80dc5a105ba0bfc14a5019a032406c277901d89f62eea80dcbc309e22ee280ccbb3176213d45d6501795662ae427d8ab6a02b093c809c6890ea21a82808c6e702f31ccc32f417782ee05e42cd500f87aa01aa806c3d300d5402e2ec8ae8a0131d4437a4499893217ba803c5a1034e1322802c35d07c1400e1e1835b074940061e583a49fff0f440354ffd87960e8a7fdc3030bdd3fe60bd81fc8e331d5438c4ff78b32162c16c81c70589030605d80c1028d3fd62fb8ff38e8a3fc63ac87569fdf16a42e84fed8b5617427f5c5d10ae60a027f4c5230a4a024a7f3c26b061e0bda7f2c17b0391) (ReplayFast.packedGroup 6 0xbc62ec82f10cae09ac18e830f1676176418682070b2644a480d89fd040215fc2c785d90bbe449c6ae465785e209bc35f87590d56081c4c68657062626bc1008da48caf0bc41868657029e44d24d7c57f0b1e177c88e82d3059a26bc1408187098644e288ec57f0b1e177c514911d0502061c896498d85e20c342c98587131909be2c9858704de0c3417882fd04d626361329135029e195c189898d225e073488e82c9145126362c98587226e447480d82c3131944de2f0857f0b2626bc51482cd052944d610382011a290bc610382f1226e44d4189913b1a22346489ec57f0b1e177c2619139145229c40c6911ca2730b4c16689af031a2c9a89ac57f0b1e17642ef8a832272344489e82cd226944f62f0857f0b26163c2ec85df052a44d289ccd19040e44e289bc2f1040e176418e830f167644dc89dcd192273075c68b820b2156325a89bc57f0b26163c2ec85df1a22406c89ac9fd224f06342618c3285e30bc418685e10afe163c2ec85dd0bbe449c18e830f167644a489882eb18960d2c12e8c49098644ce27d8c32a26317842ee8348a25317842ee8349030e176417582dd189627f414086b50db21d3c7f65127829e0bc418685930b0e195c1899127030e44bc0e682c9145244741758a8105021694894512f829e17842c985870bba44ba893c14f0bc2164c2c385dd224e44be16183491451449e2c99127059a406c5145127829e195c2bf858f0bbe449c4c68a2905d62a042d2912b225b06342618a70a2570a04894c6b50db21d3c2e851278afe164c2c785870bbe0b2416982db038e2ce42618b2f09e22c9a32bc57f0b26163c2c385d90bbe2a0c16182c905b607340e38c4b098630fc2788c3284df0be417d826f04d609940f586558cae19540a88c5b1a3244860ee81db1a2e082468846559a3631d40a78cf9224232bc8918cd31a82042c0a78cf92246334c02a80ef0cb2197c3a887330caa1a3c0659069007236240e78d68a24308341058d6903b236fa32bd1211a3635040a78cf9013a043c892805300ba18c431987510ea61a2432b90691b12032c657820d041635a40e58dbe8197448c0658cd2a247176c89151258bb600ac0168caf19a6448e05b813d02754486029807102a205540ac8cdf1a4e343c04e810f01de197c399864f0126447e1f98dcf1a45447616982dd13194126135831d05f11d5e3ac87572091446e32b87530c65446668a850b1a4542662b6854684ab095412085e10bb2177484c825521f6164c2c3911782aa0b1288ac58f0b0e1764889c4e90a954446116822f1af944168508d7d1b5613440df50fb8482186c2f085dd069e32962ec8333038e414212ac20104821764652861b02aa05440ac854b0a8e42b42a690fb03aa071c27090f306660cd412a86a50e8618d48888cef18b234241168053220a4192888d0f300aa443469a8d531a9208b41fb9064a21b0154887822d20ca441470a910d1911443e02a8c691b56443608783b900c544161fb83f31b9e383a87dc5db0b1e161c6758d7d1a62366c2748055045a028c80f906507e6364a86fc3f707e643ea652d0f1221a32940d982010b1e161c2ec91050132029c051854b1936354486f84e8a21b329410090f3220b08bc0d980570b1e161c2ec81590a96151c2a6815109d242b41c3910520ca44241f98db2a20b08bc02b85d90a96151c265854d202a414a652c2410c35327e8828c9f1949442e087805ca213176c6d6901f1b55441e3a1868ca20b083c1058d5ca20719ec880c7430c6943fe2ed8c81203e31f2877c05721dd43f62ed83f507f243ee6c9901f1b2143d602a8093216e03da6ddc0af21e9186e6dd808f0c36373c6c950f98eb21afa87bc2011b5943d60a88d12a1e7028c04f8c5ea177176459790bb0a4e2cea878c5d905d20b64199461b8c3636ee4358dbb011e177c2ee85db0b1e161c2b284e50aa2133c6024c9f8412327a30dc08f0c363612877c02d00b9186e0478d3110d6023c6dd815521de35f42858ceb00aa0fd403982330bbe17742ec80a30126192430d86a10aca1544832825304120cd46ac833303b60b64633810f10b943be675805507ea01cc1198201040e34c4349c0a30d2543b66c984d71c1d43ae3a9863ea0cb419412750e9899a3642873c5db1a26348c26b901f1a4143963248092a1c7012403f50e180e2015c0b6905303ee1a2c3a98694a1bf00fc1e5806aa16b42d434650dd80ae414a86dc09300f2436632487510c79435e01f807ea1ab21b4440818d11d5434e2ec8ae30a422b72868c5e1219e01ac08b8146a19f178401f8041029543361fa83f91c1d189e34486910c36189c31886e9215d432e32680928c43024c324864d0c36188431886e5215f42bc03050c981260e4c32690c78e861b92862c6910e261ba2850c05700b23642843c1670409414e0b681ba9b7705546dd4dcf8bb60f926ddccf320a636ec4358cad011e360411e858f0b0e05646e98d39014a02746e78c6d2142076c27284cf210d42862f085dd0bb2164c2c382c521330d3c1995087807e015c2f085df1ac205a40dd86910c4e1ba48438025040a424a843c5db07ce40046e58dc707330d5c21a8398a0a721ac656808f1b0208f402b81511a2e01bc049864d0c421a3426781bb02ce05b41028da29b7721ac656808f1b0208f402b9087195208046d18dbb02da)) (q (ReplayFast.packedGroup 6 0x17648394215842a080a4bbc10d12ed3296179812e989302bc07741f585e607d2597c31306712b9e328809307e6373c6a64a298eb6267e3aa86c092f7014c04e815f01de25e685e867a8d331ccc34c49778222338a323c6fd0d9e191a4b7c69b0e2619124b3c21b21c524b638686d49107220c06487d49247053c2ec81530a8e34242f98d0c92331ccc32747618aba151a315c62b0e051d262ec834106651c363a587488dff194404946939a36053c67c45438e1a1c5c3b0426f8eaa1bfa12ac10b050507ae13282828197176c2ec80cb03d609542a1814f04de36fc67c80551a82028c0a98dfd0d26369c1029095004a36241f3822f1bee01cc1f990650a9a151c40ac5511bfd1a4e05185d900e208b43498dff0a8e152c2a684cb20ca43841fb8d8909c237d2349c3fb0d251f961f38df68d2708b403886928f3b07346ed46d1840a369a137c14f0bc2177413786d10696195a368c5e10b26161c2ef82c9058642540e682d304461b42137c5e10b26161c2ef83350da2195416482c3212a09ba32ac3350f3a195480546d18bb2248c4bd83131259150e12a81eb0bc217741a585428caf1e7454c45439a1e07ac68b82551a36176c19b8b1a84ab07ac06585d90c36054468b82551a26015c11785430666414414f84cb0a8e343c0df854d014640522a1c1eb0196054468b82550c360cd4689822f00ae176c0ac8d0f222a349c051901f1a4601cc1f9906684ab09542f085df212a43ec137c1cd044507ae06581eb02a2032c0f585d904de0ccc1a08d1884df032c13781eb0afe161c2ee865704ae0d0412e820112ee34542a181c70bae25bc27a89788a871764689823521c2132c29385431975195e06581eb1a1e15fc2c9858f0b0e177c0aa8cdf0cae0b1487881d703ba0b6c62d84c3021e21443f2885f04b213ec42e465782b2349c0aa8cdf1a1e072c0e98ca5212a344462d886b1a2a42b41fd8239213509be0f5857f0b26163c2c385d90bbe25ec12c825718920ccc0aa881512320b120f5c1eb0afe164c2c785870bb2177c1378d1b0da2096412b879d0cae0c4c6248815058224660e581c7098630fc2778c32902b15fc2c785d90bbe075c16d84c32266312a32bc1eb04de346c36882570f3a09642c98587102a071c32b82c0902b17642a190bb1a511b461378d1b03d615fc2c9858f0b0e17642ef897b06260c74496891904ba0b4c4bb82c10396071c261896f09de259a137c1eb0b26161c2ec814f04de074416486d10f3a095c4bd831d12311e762ec879d061e0c7459d479d8bb22a0c1898a288da309bc0a785930b0e074416485db0cae298c0f5824104d61afc17c46578b1e15fc0eb85df0986195c0e885870bb224b45938259166e13bc1788b2e8d7f0ce481c86be8caf095c175825d12ee259c27d897884df053c0f585930b0e1764161826f04ae25ec32b891884df164c2c382c303d617641378a291676195e18e8dda84df164c2c382c303d617646ed8313061e2a0a0f5c5930b0e402c491825904ae2b9454c81eb04de053c32b82c30da1195e572857f0b1e161c2ec85df03a2075c2618ad509de2b74178c54709c909be805857f0b1e177c68d8317142a34640eb82db09862b9c27d8ad483d7054413740cb8196054406582f103d609be68c8d0f21e207740aa826f1029032e17881eb201615fc2c9858f0bbe032c68d8d1903ae34442618ad5031a267c80d82cd1532195618b8a148197402c2c98587029e032c1618a152262195c54c40cb829e0904805857f0b26163c2c385df03a2075c16484c3142a2b540658a9905d6097457384fb15c9032e1038201029e0c5c19c8cf91b4e362436982350542410406542f183d6402c2bf85930b1e161c2ef82f10caa053c890879d1b7e410c54c8317142a0b2416681cd133e3584261818d15a9410e2f085dd06951e762f085dd0f3a0d2c54c479fa0860a023ced121029e402c2c985870bb217742ef824915ca1e7418b8a150592071c35e479d848e090c1038201029e1e7c3ce8cf91b4e43bc104820b1b1235a4657816d03b6448c0fd8c7519a61a5c892810d0e8618d402e5121829e402c2f085930b0e17741a382c315321b4650a8657862e376a32acd191a2e07ac1788d1b046207ac3cf879d2016081c2ec82011a2a08248908d1118b6073404f8d1302da07ec34b86950e861d4c34686a320d2414c18b84cb099e094c694854d0a850bc6103820102a2345468c90f102aa448440a8d0f04df337c0878c5a83d707ac0a88d1903d6081c10085db21e205540a88d0f19be34548908c5b021e21220f5c65705e209bc35f87590da207ac6df865503ae35a419c913c8cab0bc46ed41eb8cae0bc468d814f19f2081c1008da703d609bc35f87590d5608241058caf2246334c0548655223b0994140465785e209bc35f87590d56081c135865702a208046d381eb0196362488dcddb21df07340e88d69041236fa065c151040e08046d38071029e33e46ed80cb041236fc0ee8c7502a637f46a0909b13fb0fcc4d7cdcf1bed26366fb83f51bfd032e6ed82071ad20a040ed81d718ea36fc0658caf0416369c3f8c1750405032e04f9125029e33e48918cd301520434877911b0195195e135829f05e209bc35f87590d56081c2ec8d1b04020ccc68a815519be343c68c90f105ba0d048908d1718b6082408782810fe1) (ReplayFast.packedGroup 6 0x161c2ec85dd0b220e546618093046e08e40f98dff0a96151c2ae84e1093a112c6fa84351579330e029907c997f326c8918cc2872b04b406585d9013a02846a88dcf19a635320f6d095064e054c0a880531bfa354c6d9809d00e208dc0f680930c921d4433b8cbf066e37ac0e88dd283db054c8858dcf1c3d03b6193878902a6054402985db053e07b46cd8dfd1aa6425404e810f1b6637ac0388237039a35dc017816b2136017431887510dc218648858e1f203e0f9c70a802506a20d740e480191c16132c07683b30729442e2ec83f107ea3854714863f89c2152a0f6c3270f12054402985db03da40e46c48d31021e35c485790df1afa08041028207004a0f9c6c9807322161d4c31f8077194243846c083370462419a885c64b0cf2024c18a815ea1bf1e248578d71064e34c408781511b1240e40298071046e4182857c02b005a32848918cc8a11f014c01883bf00bd35c62ed90de83db176c2ec81ed15cf0fcc1fd83f720b6152c27083e51c1d07b6193815100a62b9c37087510c6207b40178d71211e35026b8c1ed005e2b9c37087510c62425419380531ae234d4847c09d2215421e11f8db69ae32b9c37287430c9a014c02d8071046e421c049809d21e635760e88d3899a7142c3b08d5683db2b9c37287430c9a054402981ed039a35746b48d2d00e208dc6b841ed95ce1b943a1864d212a05446d281ed00e2421c6b441ed82a20c9c84a8da515ce1b9c399865f0dca1d0c32686e10ea218c414f812d0196054c02d85d902e607240e58dcf1bca01cc2858def0a8e13842a690871a82334c6df809d03da4432843c053046e34f46b8c09d012535b684a85dd0bbe15342b284e11b56371c6a48df5046e027c67ec33704a52b9e14f832700a6176c5738cfd1ada05cc0e681c91bca132c80f83e71bc60d441dc83929adb014c02d85db1ae6407c1f38d7106a20d7421a8d6d0721357684a8da5039a357267ec32700a6054414f8ae7211e42542ed90871b5a442467e83e6a11f176c6fb901f07ce37d40128351086a423c0e4508780e22b9c19380530bb608dc84d8d4d203e0f9c6a48cfd86a210d41dc839095cf4254193812d019605440398ae70a16369c69a823f1b4a073484d8d5c95cf0a7c193805315ce33f426583991bde13846b881cd1bc537be6bd81cd1bdd33f62ec81c90a9605cc6bd4ae780e6425419381510bb233f42a58073212a014c265839909c237d46a48ae71b5533f66ff8d571b6e2b9e11b909a864f1e2409680cb02a605440a7805319d6338c67c8d09212a02748978cef00e208dc04986490c9a1d443a186310dca0c9c14f8ae71a02142c3c88d0c95cf014c2ed901f07ce33fc012835106ba072467e84cb0d9b0ecc1c94327829e054c684912f02a233e43c48ceb212a33bc11b8ce3013a014c03880930c9e1ccc366864d0e861b9432487510c621e4468685f3064e0cdc67b81d119e51e4602985d90a9613842658cff077242ba3c4c15302a2053c029879115ce338c67c8d09013a08ec89787892266024c32687430d1a248e83481b9210e33ba3c4c14f02a22b9c67c823b19c602743c885930b0e06cc164812d0196014c2f085dd069633cc19b878912452b9e02d914315ce450604e90f31a712b9e3c88153029e014c8a0823b20f225dc0878cc31aa6448c64d806d22961a443898ae6a29741a40dc9147a10e34d283cc053214a1c4c34881b90026001c83c51438f22054c02991410476451c8a18d53021e4294389869120d206e48a4d0871b65429602986390cc242928a3d14104761e44029809d012a326c89190e1198634d408680a920d241ec0775143a28208ec3c880530bb2450c399864f0d1e06e40df800f0996024c2a5914587f6416a85ad0b5037d450e33e91410f22053c0a885930b0e06cc16485db0bb2299c89d85f3144232fc12e85471aad45060a88053224a350404e810f00ba44fe31a8743227b19ec0b0513b8bb6176453391398626283289bcd4d203e3522896cd35042a34b265fc10f02bd1e46896812d019605440a780530bc217642ee8ce319f2027411d8cbf069644a419b89230f220c743d34923829e338c0a88cf9066e054c684912f0bb2024c8338649040e1d4410086a119de094c0f7854d12462a7a65fc14f02a63424897815119f208ec671809d00a644cc04986490ea218f465f8c95005601e289acd050ec2343283ed07d0c9132fe0a781531a1244bc0a88cf90476338c04e80532266024c32487510c62448c65f802d02220172899c07100da33bc898d0e1192944be2ed83f307ee340480f8cfea25b054402982a3224a350404e810f00ba18c431987510ea6192432c863f19a6022c11782351b7e369c10090e1040e01dc6574cd382a23504087809d02a637f402985db225a334c05480f1086a37d480f8df700e60fcc049512d82a2350404e81531bfa014c8918caf00da27f404951299b7e0a8c6795127815e01c417982a3025e312485e866e8cab195454c507f8032024c83f861c8d371c4c34d50859ac242146d15121856a1d2287dd0fb1a5108560ba8214a1f70bcc6db50ef87ce372a36fc7430dbd438e32983970dd71b3c37550e1842e080286cd0d9012542063258092a0e70bcc821c093210204ba804c093080e40243245039813a34c280ac0ab0152344c0a78ceaa017368c1798dbe9977))) (q (q (ReplayFast.packedGroup 6 0x55c66f806f19c6027410090e1040e0e5464a432380de08ec2ed85d912461a44344868d0e261d443a186510d421b2c049832305e633bc1028201004a081c1f3824d1a0233cc1fa83e9226906f602985930b0e03940de85290c4a1d24186823b05460b24886912d012a44448a58c9b0d1a43843a18d350d9641f2896c30d01ca03b40ad82a30476443405780530bb61764888914b0d221a3438987430c72198436580f7064610c41798493225a12540178d5107820182892c5db07ea0fe489b5111861a17842ee834b03d9404e2ec854b0a8e132c2a69013037d44360768d0e8e931d240de8d40a1bf08f4029809f0126192432687510e861a8434682530376153428f84cb217542be11785d90a96151c265854d0376404e80982528e9306f4312852901da17646878749215e08bc11a823d1a7234d46ab820104b6151a857c0530bb234f41a08d39013e42bc6ab854b0a8e132c2a682530d4a1d0c34681bb20a6451a860c2051a6942be28e861a8c4b06f407686251a1d36ee0ac8d408c4b06f431283350e9235026c6c3a5075a01824bdc7550e7a15ea3a4c529037a1764199829f0e9208bc11a823d1a7234d46ab820104b2151a3a4c053015e01bc8a586910e2619cc09846258a5203942c98587061a0a8c164913a8a5306f469841f38bb6176489d830f062e2b320f6c5db0bb2288458f831d152106f60f981ed037a14a4312829f0e923612312c1f303da06f46dd810f12f514a60f681f3037a043c04e80530b1e161c2ec861b0a9613a45eb806300ba423c1d680291b1a0e2e1ad837c837b0564087809d00a606f431290af0cf619f43a187330c6a1974346864f0d4e01740878053000a03c4218810f013a014c03183ad071642146e9823520a610d426583a91b8d0e2e0038003013a014c2ec822f04a6024c0dd854d0a52151c1c550af821e359604e815e8c4b043c04e90ae837b06f414f8159021e02743a48deb0c4a3594857c65f17af18d43a1867b02c918960768d1900de043c04e8053042a3694312823501260fcc6e78de48cbf014c5eb41ed83e6043c076865f03da42bc68d41ed8cbe07b4087809d047641e20f6c65f03d942be057897aa0fb0bcc191465f83e6197c83e8d88a14b4404352507da0fa32840768d1303e6043c04e815f202a19f418d82f30e6635f4353820121c2081c1268d80a0fb03b4689806f03e6043c04e815f202a19f417987331afa190c100820707294056057806f114e04ba32fc0ed021e027402985e10bba0a8c68d8ddb0da201bc057865f029241f40af834b0cf619f487087430e66369c30f86350cba193c11a80f1012610c480a805f00320eb41c48351074637d280ac02f03ae35a232fc2a3202907ce19a81f320fa197a32cc0ed1a3602bc037810f013a014c2ed805f0c621d4430c8659003203c41a8843107ce37dc1aa83571be637d484dc3c50745405680a810f213600a40158081195d426e04e8053227e017a368c16702da1b4280ac0e501da056c80a909b1bf540561db9015088237d284dc0ed1a3602bc072815b021e0274029909b01e20ffe1ff8658a137176c2ec8431092a124a83ec0ed0bb20a7c19982a31a3602bc072815b021e027402985db02c219ec3a186350cba332407884310926405481cc4951bf540561d683b7077a37d46f98d5d86b60e8a664c10f1987027465fc05300c5229e33687530cf2058232fc3350bb207cc14f8333021e03b42f08d89061e0c5c6c2881b0cbe1e2609381468cbf1764453431f808e02020f9c10f013a03940768053063e06f4689806f1892196432f87510e6618c432781f301261e246ac8bd7805e01723c4c09d00a60174014802b1942259c03f8d81043244421cac02b00ed07ce2c985871ae2366c0ac82c9227636220dec10f013a03b44bb81f31a2e06f46888215072a34520dec10f013a03b402985d902d241e4852823d0e2634a434881bc83e725dc0f9810f013a014c62486590ea218c43c48ca9005601724bbc10f013a08bc83c478980a6043c624865f0e661a3c32c87510c6202742ec878920f2017411e8007005e25dc0dec1bd157b132c2a549779b6e08546bd4789821e02741cac23520f10c9e2a58dd6863f07b42f080ed029207ce029810f03e6312432c87510c62197c399868f021e027402985d920f201741178235047a001c0179085037a4384265854b1b6d07ce087809d01da41e411782351a2e438468a41ed81da043c0298d1300de02bc624865d0e8619bc09840ed8bb6164c2c3814f02a2054c3c4832701da07b41648d891b3634c486f8d7d04020814103802507ce364c039913b021e42bc81c815f12f619f480a87331992190c8918077194107b62ed85d9212a07b418f8ae703e50c7e03880731b9e36b20f9c1ed212a03b4193815302a2053c02981f31b4e34d404e810f063e024c32683950e860014860431fa12a161c2ec85dd0b2208fc1188db71b46152c2a3855d09c212742258dab086a2f5c18f8abc872b0c9c84a8d35021e027466141f3864e05440a78053072a07cc4bb810f1a7a350465f82370056024c32487510c7a01dc1058d5c83e70e54076832702a2014c0f98005224a03bc11b90be872b016c04e90f3072a34e20f9c05b03e645040a881f319a64186029906099a708dc1168dbe83e707b4193812d0196054c0a8814f00a6) (ReplayFast.packedGroup 6 0x1e740ac86930f220cdc6908d2307e209423cec1750bb2152c27080ed212a42b40298e151c3e0fc48324791845a17742f081bd0a9a176c1a586930d530cdc1798a908d2705d42ec854b09c2014c6fe8df502ae0ee467c824f021e1aa403187130c7111f619b82f3123d06f60ba85db0bb22b9c2a685dd0bbe15940768175212a42b402981bd064a024c19186490ea21a8467e879c864b334c1188da68647024c83286490ea21a8467e8da7041235a20dec1750bb2152c27080ed212a42b402981bd19760cd4191822d0d26024a191c17519760cd40aa909500b633bc0878bd7221d06f60ba85d902aa42542f085dd069e0ccc14f81bd045a36920dec0ed02ea425485680530126192432687510e8618c4372865d0f22043c6248d1882eb03b402985d906460c940aa81750a8e153423e81bd1a2634c46c48d9b1ae201bc04e80930c921d4435087a719fa36023d3c1bd1a6202740768d1300de11f402983231b3635c404986490ea21bd42ec81750a8e15342ae8d970d2f0f0420341bd88fa17640ba854b09960c8c0768053037a1a5c6938d5300de02746578d091ba60cdc857816702da1e9a684c5d90a8e152c2ed858f0b0e15742748e23203e0fa470f4caf812619343a1868d0c8a414c8a447a7840a36ca34bc47d0bb205d42a584cb01da014c2ed86971a1e027488f86cd040a00940b383e70c8a01cc69146cda15a34540b686448d2f11f42ec81750a96132c2a380530bb601bc34b86cd0da219141f983f7226d1b4604f80a11a7215746a846cd82ce05b4860469780de06f423e85d902ea152c265854700a6176c2c78587013a13a41c3901f0d2e059c009816d040a44241f980930c961d4c33681308d2f153432281bb07da0fcc3448e1d0ea215743508cfd1b951a4e8318252837b11f42ec81750a96132c1928155064606f402986931a821b446fe806f013a27f4322447d8bb205d42a3832502aa11f411d822f046a369c1ca8dbe88fb17640ba8547064a05546c48237046235f46c0839584b208020bac32502aa05d40fdc1fb047a08fc6c441fb9b3e08ec6ff41758d2e0c940aa832301da014c0fd8d9f1a5237fc714905b00de024c32487510c621a041ca8db7040a08040b38175040e35ec017864500c213cc0c9439581da34a4037805320b6024c32587530cda0bcc09941fb8d2e0c940aa832301da176c1ca8d9b1bfa349c23e8db305e607ec1fa83f90a53430c70f41fb88fa36cc0b680ed1a4e01bc02985db0126192c32687530e861a5437281fb0a16387c80f83e71c2a0d441ae84d70d9a382a23ec0ed1a4e01bc02985db040a00940b3817507ce35dc70f802f07ea191404984cb09ae192470a8751195d0e5634b832502aa17842ed85d90bba0e541a585290f4e11f46988d891b0234162f98d0488fb11f42ee85e102aa0d2c2ed85d902ce05a43688205210a17cc69a8d05866e2c7a23ec3fb00a601bc049864f0e661c4432687430d1a19243a886a10bba17840aa834b0c8a06e426b829f1a0a132c1fd8df51b4e36fc1028201004a081c1d5824f0862149c23e4d058be607cc2ed85d9163d1e9e2ee85e1064a05541a583fb01da17646898d1b1a1e345c68a85f3066e08143d3816721bd14a62ee85e1064a05541ca834b07f603b403885291a26346c6878d1702da0cdc86f439587f61a5c07680530bb60e540658d131a0a42b468a91190126142c80f83e70c9a439c690835106ba1d0c68f86e50d9934160768053040a43840128167192e01b401580930c8a192426584d70ea23484657c6311b190e561fd869700a601bc04985290c9e1ccc38886490ea218f41928155124601bc6d3820121c2081c1ca8cae99bf13941d449238be611ea3a4c5f3180d14a61fd869700a601bc049864b0ea61bbc336832502aa176c1f2806f07f61b2c6fb850b0a511b2e2ed85d90be60bcc56646518bb619446a04697864a055407685db013a027c04a8d0f1a82355c69c8c9b21c2373c69a86519a9a189617985318a162b2a192c323037a03b40298cdf19d634240378325225e14c467786251a1a08f42678645013e02548988cf28c4b06f40768cdf064634242988cef19d60804897832500de014c2ec854b0a8e132c3128645045e09646794645a0d606ea298c1bd064634248978ceb064a03b466f806f00a6176411a85311a1a152c2a384cb03761a4438986510126189604f80a119e615746824531837a33ac11a83231a1244bc0768cdf00de014c6e78d010a16338c04e80930c961d4c33686ef0a530f7c00a8130864706f40ab815919f2164c2c382c903e606f40ab8ceb064a03b466f806f02b233e411d8ce3013a164c2c382c900a6176c2ec83230376132c298854b19e6343426b8cff203e34041fa80930c92192c3a887530c7a1a542948cef05e6142c0fd4531864a03b466f806f19c6027467c80530bc21774120834b0cae42bc686853121bd0c960b3816d040a33ba191c053037a055c0ac8cf901da337c6758ce3013a0c8c037823b0b26161c16485e10bb2177434886890e261d4432886a1064a44a41a582530cae15347f485471a190c960ab81bd19c602740768cdf00de33ac0ac8cf90476014c34887130ca2024c34687430d961a5c32285db0b1e161c2ec852919de05b4179832503f614cc686854b0a8e15742748d05203e0fa4680452981da)) (q (ReplayFast.packedGroup 6 0x43c21887e507be37923f2c05306a200241d183ad00bd1e760478de28d2f05d484a8da48a47192c3a986ef0cda42b42ed81330262005429182f31bea37fc80f83df1bed148e32787330e22369c6d989231b6d0af60ba8063011e09440769095215a014c15e85230dfa0554367863f0ca7194c04946939a1a0fd4680462182ae056404780ed02ea42548568d4919fe188408788a68c7f18fc11b82391bea0c9c6ff463fa12a369c6d583270c7d196632687430cba19243a8867702b205d484a8da70cb234d2310ccff1b5637d40578ca48b231d0c30f4531a2120fd46db452380c605d4076815b211a023c1938de284a3176c29191451c2a442c12845238bb2151c193855d1c2a0fb470942bd811e018c0ba85d90a8e0c9c2a6855d0d2e384a047c0ed02ea42548568053011e14c415e8d291a2a1e7411c8092857b0af43498531011e03b40ba9095215a014c29180930c420e1c2ed85870bb21644225815b0fca21aa291c2bd0d26018c0768175212a42b432587530cda04c4057852319f118860ac8da7047237fa15ec6930a62023c0768175212a42b402981551b4e37fc11c80930c961d4c3778621057a37da310c0ed02ea4254856853100a61a4c0478dff1b4e08e404985db07ce18841ae8df28fcb08e46778db3086a2f3c29a8bd28f4f024c32487510c6201823cec08f01da176c37283e70c420d7468f479180a6043c078469381da05d484a90ad0a62014c047863f0126193c39987110c9a1d0c32e86490ea219dc3c88db70d2634d23c8c08f1b9e1b9417983b901da05d484a90ad0a62014c047863f0126192c3a9866d0c921d443188061000a04ba372c175212a03b4370c0cb223234a21efc50b07bd1a5604181488d2719644918db28cb303b40ba90951a2a014c0ab8cef021e312480a830f02bd195e2ed85d90be6238a31fc237210d188632487510c62014c01883b300c114c604783871b9e18d2296c10f2029023e03185db0bb2151c2ae808f07e20fac1f28e1c811f014c0ba909501da42b42ec854b0996023c1dc853100c6151c2ae854d080e36c411b852c8a63176c37c86fd0e861b3c37286530726024c1a88357046e0f9c6d6408f80c605d4076808f1a36423468c408f811e35040318175037b423469e408f8772018c2ec85470aba15342a584cb00a6023c23a8159037a37ec29883930dc21d4437a84068a63002400b8658811f018c0ba808f1bfa42346f5408f8772018c2ec85470aba15342a584cb00a618840aa8531015e023a310c5db1bf6101c37c87430dca0e4c1a883570fc914c6031817501da056c291d08d19ed07e688086f8811f014c087852280c705d407680530bb2018c68b81f91b7e05540ac808f1a7233cc6e9854b064e043c05784cb1b8e0ee41fb8523886a03c4808839683f305d403185db03f232b46eb83271b8e0fc41f28dca83f305d484a80631b4603b468b82f30bb607e46e3901f1b960c9c2988dd6864f176431f41f981da05d484a90ad00c6368c11b8053012619343a186e50bb60ee40fc839306a20d5c87741f98bb2132c266832680c7148c11885d903f205d42a584e10996018c0769095215a176c6a483b90a5a0fc4853452d80a61882291c1f902ea17642a584e10996018c0769095215a014c6dd8d351a8235246a9822d02aa0ee41fb8ce3012610d487141f980c605d40478d4103f205d484a808f064a018c07690ad00a617842ec85dd1aae4494049864d1a1e34d41a5874305e62a7c54c86e50a1614b20fcc0631aae014c076817500c6023c84a83251a8242b40fc8d350a164494049864d0e861b9429685231a1d14b689280530bb614bc6a6901f07ce35241a8835d07260ecc6a2452385e6018c0ba90950bc217642ef8d3d039a34b41118209124907e685680cb1a6a0bcc0fc86950ea6192c892809284a3407c70f41f98bba177c0fc82490aca2b92031c1750bb2018c2a3808f04a2148c19b88148a47018c0ba85d90a8e023c2ee85e10696094432b9095064a03b42ed852d0a4643ec548452381da05d484a90ad00a6148a296c0ed02ea425485680531bfe148e83385d90a4614b459d46578bb2151c40a82490bb2151c0ba909501da1a4c54c865721f6071c85d4693849217642a38175212a1a4c54f85211b6e08246f746938bb2151c0768175212a154487d42518bba17840ba85d900c6151c047834b0bb6094458e9095066e446c6d3425182ea42542ec80630a8e023c19285dd0bc20d2c07680530d2642b42ec8251167e2a6c59b853321f637fa349c3371bfe1a4c1fa89ae8d2703b40ba9095215a014c83240638bba177c03185648c6b433470c83f11c4106f66fe815719f1018e0de80ed02ea425485680530bb2152c2708693040e1e44116820904161e7431a815900c6373c3188e1f0ea2442c872479d82ea1e740ab8d77039a37aa31ac6930f22082c10381750bb2152c27080630f2208b40ba85d90a9615340769095215a014c31886350ea21d0c32486a5012635b467e83f1135d1e760878ce7039a33da031c05300c601741dc8029010632d23c8c1750bb2152c27081bd0a9a425402d8db302b2055c1928da719de33f4852910e8d2705d42ec854b09c206f42a680ed212a42b40298dcf0d2636cc6d58dad02b20fc419290648d2705d484a8dcf0bb2152c27081bd0a9a03b48568053045a) (q (ReplayFast.packedGroup 6 0x177c0ba46e58c9e024a365c0570bba17840fd834b0ca21aa436582f30d9b1b9401f85dd0bc20d2c2bf85db0b26163c2c385df0a5207b454882c9066e04747ff81db098e35143668d2c8dcb00fc2bf85db0b26163c2c385df0a5207b4164811d1ffe076c6e184c71ac21b3625d8ac68d9700fc2ee85e10696148c03785930b0e368c69a8db3014626bc1f9852901260a7c164864d023a1d0c035868d07964412354c5e102921aa417985db11391aa62ed8da31a6a0cdc455465180c6176c6348c6d0d52317a294c5e10b26161c2ee82c109db0d1c0f643df88a211340354395840e41c215ec5dd093a176c6d18d35066e2c520fdc1fb1a36348c689807300ae08ec15e86e11a520854870820107ea344464b8207006a01ec04b8d0e857b344c11d80571a4601cc2ec86ef0a96349426583e9072a43841028c9702ce0af21cacd230dde34941f485d90a96132c6898395014a343a1cac23b00ae1b320fdc1fb07bd0af604d864483f707ec0318c8103ba37920fdc39503f60af42c7858709da08548708205004a1944294806f00c6319c6468c5f18c6314402b83f5006a196604b90da8ca313b410280250402081c87082150b0e0e5415e806f0b1e32b427283cd074916462ee85df0ac64062276c6510b26161c27682c9072a07ec15e858f0cb216441e584e50ce711041d4465780ae449a2c8c58f0b0e17742ef856309ca195c1798ae51b3e343415185908caf36dc6be84cf0dc91946276815a8a53139480044ed872a0af40ab84ed0a520f2c8688657003a081432846578b1e161c03580fd19bd19462ed865105e62272328cdb70cae36ca294c0630bc2323464486cb18d243840a4865689db055c1ca84ed0ca2164c2c38c4889db177424e80630bb617646468c890be62fda1cac2bd00de1764377854b0a8e132c2a684ed1b26015c11d85291a0202bc151839505e605b40e086910e2619cc0974395872a36b2294ce1d070e055c6028529012619243a886f5080e0eb41dd8e050e930d6c22383a289db17642a383950b26161c27682c90bb2152c26586ef00de2a6437282f30e9233ac6cb8d3100aa02bc1f480a520851d2603185910546329462c46e580de36c469a8d7d19de0fa4052869380ae0a8c3ce44ed8bb2151c1ca81570dde13b4328c5dd093a176c2ec8a5d17ee0c7456245918bb62832276c1570dde177424e85930b0e0b040ee8063194231a215ec2bd07bf018c56e42bd8b0e44542c784ed0b26176415e8d931c4243b437291151c4243b42c3858f09da176c2ec81570e92387a15ed11503f6161c2c784ed0c6a4284037859311c60b2454d82bd03d208548708201040a081c0b383df0ca236446758d310d2635641ab80af006a025c00c859100ed19461518cff19c6325426b80970c890f7e1ef90e9099e0f7e2ed8a60857b161c2c784ed0ca20af46c88d7d05e6142c1ef4a9b8b0e163c27685db1b3e343470c82a309a22982471c587222a17842c985dd02ae238c0ee82c1069207b2372c2c91a020a8c5098a7914fe0bcc18985211b5a289c3728a7a857b0a8c15e82f319dd194654d82f30ca119660318c6905e61962656c063191a0fd463380571959238e2c3858f09da018c2ed85d918ce323463e88e3191116462c88640995b018c6338c8518c6314411d8035013601ee86c807a994b077467b4add994a31d215ec2a319fe343456e82bc8cb3018c6338c590cb2323254dc5db0b1e161c6d584ed15362982652c1dd1bb52fce2ed85dd093a2fca572c50b0cba2b92650c5db05e62b12624c1dd0581301670e80a51a992f5e0318c5f014a321254cca99046e08d46c44a999532369a56ecadd1a192cfe6e58da30a16375a573c4090ad90c9666983251b452b762858cee953736dc26b8d7c953308ec6be41f3a10618c20f6c1f303d926be19b81ec931b32b46eb49798aa23042491c2011b4d238e2f984d7180d229e2ec85dd0bbe426240ac5db0bb23044604852f1809192e04986d10c951f964bc81648f3b42d40494761846a41a2377c5d90ec11b9612d82008da31d4c37745298bb60fb41f485288d2f014c04986490ea218c403080070c891a4e6be90e1194119b604990b701e119762a685d915d2149c8698ade8cb30a8c328c50b142918fe1de84008c43059c3224531886243d2296c2a320f1148e118823b1b010f7e2668adc857b135c56e425190d637fa0dec053076e0e4a0baccb7044e082c23e40ed8bb60f9a047c58f0b0e176484a911280c717640768063013e02840478d171a4a373c3b086e4811f018c04f809d02ea34e40de8063013a373c0ba90951a6a023c3288d56811f018c04e85d90da2151a031c17501da176c04780631a42407c19386e480c7023c0768175212a42b402985db0bb2018c0ac81570c7e0944310901f057a0f7c33687530c96024c349898d05e62b34565852d0a66355a1efc131026602bc1798cf8857b05d404781590c7e03b484a90ad00a614c432c809284a305d403183270c41018e0ba909504a20af4047863f10d608e4031908d1b49094615e817500c6023c12880ed212a42b402980930a4642340aa886b01da05d484a90ad00a6024c32587530dde176c34b879d203e197400a80af07be340232ec79d0d2e34f42ed901f01da05d484a90ad00a6024c32687430cba192c3a986ef0c921d443188cf70f22) (ReplayFast.packedGroup 6 0x3cc065809300f60d04120830d00c6176c62f8c6916362b2c17a83390da61d5435690f1059a212412a89e281e7024c03980f3037708548708201040e07740318c5b18be318c62880af006a025c03b81310c7a05d63a8866a81e707740318c6718d208d428581751919024e03d912100c6077462c407b8126376c079807b0126164c2c3814f058617742f084ec812703cc03d809300c632040ea8d9303b635cc0b48df70a46053c6808055054606e434487510d42164c2c382c91b9604b406585e10bba0d2c6a680a3066e281412681ef040e43da049c09303aa076c0a781bb00e617640f68d891a8236fc6b4822f014605a40a98dfd13fa191426584cf0a9609420f6c5dd0bc20d2c0f64093829e018c2f085930b0e177463a8c6d04620d2c62f8093212a0b244d7409380e6053c0318c6d21e6316462f8055066e089c62a810b02a632241f980930c921d4433b8164844f018c6348c6d0bc2176c2ef912318a2089c1058928857b02a408580ee80f7018c03d81d103a631c2136c023070507ee0318c7080f7018c56e80f300f607742f085dd069203cc0f6c14f0b26161c35441bb80aa015c675407b825a032c0a7806318ce320462f8c5900ae08ec03982a302ea32341fa850b18d2080410a90e1040e318c6288097006a01ea0bac07300ae018c3778c8517ae0fa4049864d0e861a340ba81c102ce05b41028c6882eb176455e40f380c603cc0ba8c5b03aa34620bac17501e6018c63a81d51bb505d62ee85e103760d2c079909500c607b46408d4d02ea00fc84a85e10bbe0ff20f6c5dd0bc206ec1a580f30bbe07ec0f682bd04da0f2c2b2840e84db03cc0dd85dd0bc20d2c0fd81ed06460bcc1369095064a177c31a832707fb073c849432785e64254856858f0b0e07540e784e307fa154c2f085df044e375c6ab8c9f08f90c8e2ee85e10696425419290ad0bbe368c6db8d3507ea028c19b81cf0aca15443d18322857b07b407981bb0bba17841a581fb212a177c28682f304da073c111832701060af2193c3e907ea389a15ec0f3212a06ec2ee85e1069607b428682f30bb61e5c2f080f3212a06ec2ee834b03f6073c2bf81d50b0e175c0f6850d064a42b42b48327038e0af42aa8de88ad3163c2bf85df098616422a9c3270a161972286c5dd0bbe15a42ed8da31b6e34d46d883370aa62c720f6c0f3037617742f0834b0bb2152c0e381ec864f0c9c2868d390132326a286c0a3012e32a21fec0591bc50c9e04986490ea218f41938d61195200d41068076864f327c832426d8bb6433c44e41fba12a19420ddc0f300c607ec0798063037609b407981d3212a018c2ed8c8d0c4a31a2136c0f300c607ec07985d90a8e153419386ef212a42b41368dad1c3a3014707823700b20fac1da900884db03cc2ec854b09960c9c3779095215a074c0318c6917ae321463e823707d201641ab83b5219107ee0e98c748377074c64040f381e6344c02b8d2300e607ec68d85231a2e032c2f085dd0696343c19b80a303761b8469483f5012619243a886a120ce33f4103851f0c42080a0ddc0a31a360cdc6898057135e0a7c809411d808a3ffa079c0f303f637dc08e82511b7e163c2c385dd0bbe15942728551102904766ed8dbf1a82028c6c4822f00ae018c63a85d9023a229c1ea81db1ad205a4136854d0a96132c0dd86890ea21a8412782070412248a136c3fd2072104a08ecd4100c631d40378dfd07e609b4286808f040a0f2c00e815b023a01aa286c06318ea36fc0518057045e024c32687430d1a369c28681db0645143611780570bb215342a084cb20a509b66a0806f1b7e028c02b822f1bfa0fcc049864f0e661c4432687430d1a14742ee85e10696176c2ec849d17e62c545628bf708f216bc2fb875b0eaa1b0439e850d05ee3f9c13681b88a1b143417a84170af514a628f8c0681e707ec07981570b26161c16485dd0bc20d2c0f642bd967e402c32a40f38bba17840fd834b01e6018c2948c6d1b0234e44c68dd71ba6015c15e45298bba17840fd834b01e6176c34886cb066e14a46cf90fd1b361e8415e46cb8bba176c2ec85df1aae354c2f9856512f114a62ee85e10696176c2ec83370a522c6c58f852121722c72294c0a300ae148c0378e29228a024c29489af0c9a0a7c3a1868d03b606e40b48d7a8d23018c2ed85d9191a317c6828c888cc3015c0dd42bd8a4601bc2ed85930b0e17642f9852903da2c7c164811d1096057423d809312321c42079c2bd040a059c0fd80f30d96364a079c5dd03f6177c15e8201040a059c01282070b1e161c2ec854b0a8e1b340ab80f30cc215b427483cb1ffa121c206466180c6319c62f90f300ae0cdc85740f38996059c012801d0a46018c2c785870bba177c6368d8119e644a402b80af038215b4274869107963ff4389806b0862198408480f28d9b17742f0834b004a0074291806f0b1e161c2ef815b11561b342b684e907963ff407e806a8d9b018c64483f30d9922ae01280630b1e161c2ee85df18da15b427481ed020a3ff2366c06318ce317c8798057066e419a15ec1fb057a364c6d6816d0d97015c6e58d4d066e028c85742bd8bb2151c0fd85e10b26161c2ee834b057a055c354c2c903d90af62ee85e103f60d2c2ef86510d520af417986cd0ad90af62ee85e103f60d2c6be86cb057905d66d68dcb0bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x353607f85cb08aa35126a4c2cf192d34362e2832d1a19351620e846b18e2112a6a0c2eb1a3d34f62f6905e9a7312ac2604c67898613040288c669a6b147c252850e9a630ddc1bc802684db006c1364d2d9cf63e541d98f9698c716ec68f471f98c61c7a694c19f05391e763ce80609a4f14bc7a1457f8b8215fa692c2ff0529348e1078ee29a4316ec2864d1f8c22143268dc31d1919346628a85ee9a2f41040f54d1581924112689c65d0d6114f629e86350dfd34463a390412239343e2db902e9a1b182c2914d0983de0bf428886c58cd61b124c6c3f1131933fe2d58cfe9a0b267c35c4d01a0561d7267eccfd055533fe15585d119fb18b43a74bf38b422fca67cc3011909060e0c081830b3533de0418309010133ce057866c99df038c1f34ceb80e60fcc3484ce78476432a671c04719bf085c0414cd38b5a17da386c6d30daa41043868fea9977010c0354cb789fe13ec5b94b6b89ea13e42788b6a8eaf1d5c3a24abd894612f2494cabd1fd9246648c8390855f0fac1db8929072d0a9e1538573055d32d602680de995f13840e44643a13a190c03c4cad815e04d2320c6ef0c8132a605480af1d51329630086328cdb01543364ca18c1214a264fc3f9099a0e4a64dd0bf01e9325e1388307052d325681486d4991b07bc2908fb699130c7482642e785ce0a5a642c257069d3206069829698fb067c14a4c798b7e40f2071c41d08d90376071801b01b931d629085f698e30d8c1d24c6d8c1a17ba634c2850aee12f21c2c5150ad90dee1bd801f0709319e1ae837c98c719f414042fb86260bea62fc1ab0535316e07f8c598b96112a62ac61504ba1592628c2ff034e0a72624c6130bdd30261318317055530162ca84c3098201441af837c97e70bfc2f74bd784e20a6259fc2ff052d2c7e361902903d52c7625684c0963717b42f38562962b185412e834e95cb1d1c2e84add895e12b40134abd925a0cea54dc1a705292a6613282fc941b095c1a349fd8e1a17424f1c0570dd2431c83790cb001e19824d7c35b21350ca61798328931b0d5c1dc8979872624a60f98060924700c404f83bf00c124660f9805e91c7238c73880951db5238e04e80971c7122ae20e846a8e6701dc3998160914f0a8c077486b883a11fc235484b8096020a424c02f00c1136626c84dd0b350ae622383c9020e0e8c15882b9102b0d9c1b2859a8f4701c411b90728f430c1c14a479da0ea19823cbc04b0ec31b741be475987920ea210ec21d01051d5622381068ea71624286475184e20a523a5c3cd00d51d0e1f686908e83170c30484850a45046608c80d88d6f1adc19c45618aba103a2afc5610abe17ba39fc4a109791cf604a802b00b91cee10d80828e73036c07180b905291cde1a983908e6b058403c8733a1d619e2398c661002e0e4a395c26505ed1ca6027838a8e4f0a0482086d306711c96078817900311c6e22083a28e2f00840d84715807e403a389c5fb06651c461ad83aa8bfb018483a85fc8e17440403047038b42167417746fd89a20d4c1c942258b8614a2110c2250bda088205ec021017a0a5c0d846f3a20232fa377d10100b91bb6316857a8dc30d6c1c046dd86c20d7c2cd45d780ba41dc2eb46d98c12170c24285288daf1abc35542c7809a0b1a367c10f0bad1b3622383a8858f0a4406f42bf857e163416346cb837e1b1e86283928c8b015c32246c180ae1e72313c0590c4d07d603881f48c7f028431f46bb87da101a35ac23119f90e661f98398837b0fac0de406180a6018202ec05300b9017e029805e8373015c0dc41f780e207da098c06f026104d60378134872701641c9407780da01da1eec07307b90e4602c8390872f01641cb413380de04ca0e0c057038106fe02b81be81ef015407b40f180aa03c207ac05501e90f6e03983da80f301b403c46ad8e961cfa354c74b0e151a7e3a586ba8ccf1d2c333469d8eaa1a72301c7430c051a663a187248d0b1d0c34246918ea243922ffc7510bfd1a363a886ec8d131b6436b46838db21b1a33ec6d90d6919c638b87028cd71ce4398465d8e721c6a30cc7590c3119563ac872a8ca31b3c39b464f8d9e1ca2326c6cf0e29192636786fc8c6b1c4c39a46258e261c9a311c7330e211886399867c8c031d4c300461f8ea61b7230ec7530d0515ee3a0857a8c331cec2bd40198c460062301c61f0031180630e80188bff186400c45fd80ae1d822ebc0af01df01540774591809602022bfc5d90bfd15a62ce90248987167c26142998b420a6214dc5a10535154e2ec86028a5317642fe45238bb21802236c5db08d911be2ed846e88e3176c238446b8bb611aa260c59f098113262cf84c8898b167c26244c78b3e131a14bc5a1052d0a762d0829c852b168414a450d8b3a175a239c5db08e5024e1ec809280c7018c87f450b86c60e8a276c063191111f60318c8087fb018c63e434d80c631e21a2c06318b10c9e0318c74864b18242f7412f80de02ac09743238e721a7a17ac3010445089e11880a3066e09320f6c03f010106ee34c867081970d342f38344812701ec0a8807b0bb2024c19985db0b1e161c0658c0d04ba151c60484e5037621aa065c07b0126176419985db0b1e161c12e85470195024e03d85930b0e024c88b41bb8a4e300a079c6cf0de5032e272886b102a1484294409380e6024c0dd81dd053e) (ReplayFast.packedGroup 6 0x17428b5c0bf020d45a61718c8095370b9454d5167834e13128b2c0d7035e0a6a8b1c3d303c545861758b14a2bf11d41869014a2bb0bb4286515b9a6213028acc52120e9455e0e684e8a2ab0de42625153848e090c3724c1f8a3e307a2fac75b0be9450e2e39142a2a30714274514f85b2412a8a6c4ab0989452e23a8522a29317248a151478a2a378a8a2c5150991450e1cf84e88297020c0a55141803a00941be513b808a078289bc1a9099144d6252852f0a2144ce35781b32263098c2d582a8a15f280c4fb90af13f544be2d285ab0b4e29fa896c4af0336131a895c4a50a3e1442894c50109ee27da893c54709c5449628089bea24706a42624e1f8b3e145470f512186ba0f8a88fc5a52089446e87b83e2a23317240e384ab09c9445628a8c6ca227366c2fb5111874613a2887d075062e366a886c5c11d39442e8208708a19b18148664b69a21613ec2808b68a21730bc27f8b78a21314742b2510584c641121bfc04f06fd43fe257819b098543f62e3859a9a27344c55e50fb838a12cc0c24dc78146371a87bc51520dd43ce29790c120da334a393c3170e4d43c6028838095cb098c4bd8ae4a1df24744ac80eb0fd143b621a8ec08dd3189437450e993e2439e27989f6868f09741a34d139a260a1a872cd9b20e9438e2558d44a1c312ac2e490b8a1bf128c13185b11ad21ac4355865d0c3210a455e50dd81921f1a86cc18d0f3f1e7c7f650d384c644aa216c5d10e8e1c648208abd085a0a1a868c60d219f16fc16d850ca19b16e429450c98482159a862c18d1ad3098c140436986d235a2861c18d050d4306252852f0a1d42fe2048562a177090411150b584c642d285cc1c709d142de12c90ac896b0dac25a50b5899e0aa2857c52f0bed42b60d18222a14f105c5e550a18b4a16b4615479f84c61e7a84dc1eb0506098c50844eb89d6174284cc4fb09fe2702849c4fb09fe2302846c4fb09fa2dea4fec6c30b4a27f2843c2d3057d24a61878928a02b181480a5085862e24a283ec023003e037a142c263050941ee2ce860f0bdd107e20f8026a0f3096411550758b620c5c2fb5073838e139a819d0330e551c76338871ca0df0dac1ae84c0a0d740d42fb50698b76138a833c1db03ba08aa831c5210a5e2dca82fc0eb1e85416e290852f1835414e06487da89d713ac3a34c6d8b3a31b2826c6130939410e2be85ee95332a64819911ca073181c2a947578eae17420b8c1711fd93fce335875f0bed33767f98fec99b7336c66885f319b940be2938cd2a05713e46094c9b80aa326a812c1a30991407e1e484e6a02b16e4291501385da1182808c31d209228a651485f6991316c46444733812e1cca15cc121057102f605a80bc9c47025c7114d8181423602673c05719cd0abe05082ae865308dc1944de58772379265bc4f1196d403e04d807895cf184c57341f5846e07d235dc0a50d751ad605186b4873301641cc4e5587d23952640c3071901383e0198e0ea0170c5c81b4c5185ba314215ec05505793ffe0a8807a9a93034c6a44c698c0e31a27fec04903613fae037807115313fa622089ae9fc306341094fb785d615a27d6c59709d114b6087852c9edf16641624979a0ee017a313c9790c4d3c8624580e29e0718242914ef989f613d45694ef38b6616a42d78c449dc713f427b850118552dd65ba8b770a3e2df25bac5270a422dc25b5c4ef09fa13ec5ba4b6796da2dac5b34715823e1c5276dc169047606e274ec59b0dba397e25980269cab0d541ed4e4b807a0eec25d837488fb0c24309847c9c7305cc0e44e298462029c2aa90089aef135c6bb4e278b0615f422543e788da0f9a317c62f0be9388e01987349c43028c3364e05813a00b47024e1f8c0e17ba70ec43501e137fe1df8dfe9c330efc7004e15813a3812377c6ef0cf5384e24d85ee9c1f025c03c4e0b8b960b226f2c3b51bc93816087913f00b937fe1e08fe09bfb145469c4dfb88f219343314df784de10ba6fac169037137be0f78fe68c83043c32047058e0a19f41434641813a19026f5c16d0c8937a611a90dc8d471874351447d8a2e17ba049c09308f905c63a39041206105be0b8816f0c3137961d88e9c9bc712ac261465980de1962296c23b0a5913ae820828689cf13ac2c484e69bb73cf40878f6e9baf0ecc7e64dd39f5a082c7dd46418056190403c4dcb854608ec64d4dc782d235f2325c07306ae192c1ed4dc39b6e3a324bcc017000e25e26dfc515098136ee018805f0c3f0dd430f86329b6f0edc1de8fca9b6716fc16b8d1e9b6314642f74dad8cbe18c40db86908e4f098c3934daba14a093a6d3c10b1ca936966d2810f02223bca6d2cf03021a3c8207bc1c120f603da6d1ce5f0216392a6cfc317206e366e19c8d978d121d8a6c9d0410505364608781111df1363617685689b1312ac27445698b7215a26c0c6370dce0edc1c8800900bd35f611786448c4f189c3304d7b82d235de11e86608e171c2c37c4d73807e01aa6b8c0ab026135b602a86fe9ad30dac2cd4d6188d2407a2b5c04f0705159e2b385e50ad5354e5cd8d530b46107424280e310d6053c2258d5986c60f8a6abc36b07c5354e2d48b8c8cab19543554d5190fe03243e84803900613c44004c698a7e170429447018b96166a2bac3710e0210bc2ba8579097a344c14147018e021c1432e867d18d1)) (q (ReplayFast.packedGroup 6 0x163c89682031bfa30142cf83330886184c624855b027e446c2a584710ac6042408d84951eb2195c5cf85f31e763db477386411d11156e0a284df829e04aa221d217172505ce28a84430c26156c2b2817318b6152a0b9c4430c2614542ad856d1096159488d9021180a167c2e69219023a17d419982ef00f607940f38173097e09ec2a584df0b3517d6181814c8b9b167c28a84430c26156c4258ef30bc215948108c050bea013c1be8025095a09ec2cd899508a217324cac4df1037049c09281e48beb145422186130ab6212c2b28145025a167c28a8ef3060614742a5881b1bc6061c5cf8b9d20763fd43a38995062646ac4cc455b8ab640842fa92190886212c62d8515180a051423281530b96470c801904c903704dc0a245f58886212c2fa855b0a2a0b64510837d095a43dc261818703b2206c0628da7173e2e742d28b9d09d62722510c045009e206e07d812a8beb14542cf8ef28ab7097422190210a2a30142cf855b030e06a425f819b03b2072c0eb837d18ce09ec049835b0b36168c425824106de206c2e384e708ca14742ae904d02ae11d4241812b018a17d48e48bc6903740842e68451089248643fbc1451b4a04b49008a21103621843f48a990fed288681d87470e9e26543448339234e1fe618987f88ab7212c12e82410a2a167c261858f0b2e16243b0804f028a04b409b8b9f173a40ec3a3874f133e1a242ad8339234e44e22adca9120922882221c4430ab6316c7a0455b8886316c425855a98b714546f184ab038e48740d4838a8ab71454602855b0352072c0eb837d06b6119c22f8c5b02b2477a2adc5150b3e130c2c785970b121d84027854b081a2c6c0a64443a0421454602859f0ab6478c1999223035212fc0cd8c6704f601ec2218e9d1f6648345c944438a2a156c91184bf18ce30142cf91e3066601ec810819b04f6166c2e68b9308864832911c59f0a2a378c261858f0b2e16242578761008a48860e481e0a3c718548f1455b8a2a30142ad84bf18ce2e4c90fc46b242b054c238455b909614542cf8de30986163c2cb85890ec2013c90f855b2429487e7d3840d0ac548762e484e8833b12bc0ce84c2a43705340a480b719693d062068f40a433013c06f5217a3e6009a90ac40d23ef152c2b1506ba3ee2d02779cc490292176c0a8921297cb3bcc5f24e69862641ac88e42fb83de0bea6d3c04f027e0df41af8470842307bc1084a1788fe038a2fac62f0bea41041378a17085e105c4ee4da59b4a39a46d38e44a39317443a389e52082472232ac6550a21484e1f2807aa423082419c520f84121caa7d3c5e702993e0628a84c29a473e9c6918f80a41b1454602911b08d5482e2f38564a4130c5c1898908940b0c4c17c4995933e41044ca9049223a260a4cac9950f3e28124c9c30f1325481e27391bd0a15471609c91c48e03107438052059f723b9c1078f84a4070144260500f806e403a900c81910be1fd43f38a9983de2a628ffc35d004d47f605480f093f727ec48340ed81da01ea50bc281223a098c50b51c9a23a4722314c629050147a68f4897ea3f716c460451f9886a33ca8fbcaed061e2a228fac313067547ce212813907c611c28f8c3e308d51b5e6b486d7181147be09b846ca3c710342b64cfd8b4a33f481d503383de40ca8ead1d523c547b61898a06a3d700b402f4b3b953e07bc59d40bf858a02fc2cd49fb934607bc4fd51e9989607bc57651e78986165c25684af0536479606780269f6309cc13a80269eaf09dc13c80269e83152c2b346579f623e747a08f570cae3f1a828c613189241442b24ff58b4a3fd27d9c493026e11c27accf591f663e7c7e486571e8518be2d2862ea3c72a7418e8a2aa22f445c16051e182a2051a210c5cb084209e42cd4e0b82b2124c0ab8e0aa097172c82551df81fe0afa8eec0d30539476e2cc82c098b7119c62d845ea3b30c4c18b8a0aa3a741d48e985f6a3af0c3c40d51d5862e474e1898a16a3a3055c15f51cf820a31628e6c69f0eb902e605c80bb0b3529662d28a58a06744741899032a3970c5c4c351c99ad228628e3c313205d4716212846ca387121c082844a97cb169c5f251c193060c744ca51bf88460f8a8dec5c709c92fb62d285a917d92a1e2d285ab150d46ee0a78146a37313c427d89f4a36f146c83d51b586b60e9a8d9c9ff09fa270a287c4a30a1d46c60f28cbb03bd46be2798c40a35b0b7458a51ab8f3e290a8d4c4090acd469e18b8338a34b121463451a392fa06344ff51a18b62467e18b85210492444a52cc5af0b6229628cec6d10ded466e1b88b50a33313fc4d34e5f8962397a8a8c4b322a1465e0c6842ca32b16bc075900b0a87150c21c4e9d8b8e3a723abc5a50ead0d1e30a83468e3f1c7c55e4a538b5216ac52951938332069401351918b92071c258839d09d1463e28e84e6a31b0ba458a514f8b96453a323c64708011a360ac8c688c7b1a3431e4ae58b562b928c5c6d70505439618b852121c9442e141910b08714626372862308f115d60648574a0b709246cd4c1fa0b6307c612518784c603241415185825a051a38bc04d0e2d460e1758c62a303402c81a8d68931316bc2d889889fe73fcc8bfc4a30a2145f612f81e0a2f7007401080dea2f30094213517785ca15a28bac815075545ce28d85eea2e3051c8b7c14922db011c06f4ff59fea) (ReplayFast.packedGroup 6 0x68c28c84c2a48b170c24885228ac714542b1424d83be078403482ee831f027c116816b005e082412686a3031d490e029809f045a1b92920c5ed02913bc6778865e8bf3176c2f745438b5e150c2fc5237863a09ac17b5233859a1d42917ccf7028d476e2f58146a31b3f042688f92a297162c8ed4a978b8e454491a8026944f2cd454b831d144d187e01883550c3e429604a80608d7f3f9c18786be9fc70b4c0e381de9f4b182c19785228d531a7c35482ab0af210ea7d1cfe31f4613347d24fe389a2133c7f1504b8dba0df2353c1630c421a9a377c02b0ddd409e0578130a01b0c0c0a4415f821e057a778d0a504993b3e1e18d5c823302d408c4d9386ae0fc41c949e38056017a17cc26b05f1173677885cd1c8524fe038806f1d9d1b76012802304f61b723f2c7e501dd24f6022900c924f010406f4921820e006c035401786c60eaa008c9e30726004400b86448efb355c238912109891dee02a805705590bd628b82f48c5712042364437816a041a1bac0c91b250b4649080e9929203a44a384fb0a0213d44a18933128a167c25583751a7213142ef8187033606a4168890f038e17248c88b1b004e02fc16c914a85a324844a480e9128e13ec4a184f5128a0dd425584c5030e0b443cf890086eb24844a480e9128e1404315893281d324844a4893f127a16a4168890101d224cc27f84f91286249c4a240e99242252449f893d0b520b44480877d0ef60eb482587df1fde1d1c3a2826f0e0e452c4a086130812127423a8417019210e421b842f208a03a41a9803d09760dd41339026a317027c6d58060a29724844a4893f127a1f7c16889010b52032427550d385b20974917462b86de24fc49e82d1120218ac3ef904b88b62502315c417019210bc3158fee9813105c57284b90f3d2a6e181918c929748d47ab904a927f48cc1688901124225244998501128e13fc4a184f9128a1a344a585a5124f451c0c38dfd21a6316c487440387d2100a490c921127a113c4a0492192420b44480841705da0b6c3ef890f019203ac13185b7124e0a0c4a586ab0b72181435787070556452c21c492784c60bb417587df124e03ac8c58c08924324fc28685bd127a16ec4a285bf121e168c2c482d11202105c4a0845d08b21f7c49980eb019213dc279838d128e250c21d851509821c241b78df685a30b444a48921127f183c4a0492185a22524434894305ca14342dd894509e624cc22c894090d30b940d38869052a17b42f38753098521a62c685970a1a179426142d185a2251427884f909ea250c49989470a2a401c87f83771a6224fc8f9886885a30b4454d894309f613fc4a389211265337618b8ff49243248489189269243243c4908cdd0b82252c8058475128240fe204904c9243243c2d5903f1fda1d147f886af246e13940d991ad124148de28e853f20ea252a81fc90f093e3fb43a3903f127a48ce2268940a07f16ac20b897b04d6248254dc2d1121e16840d384ab098a451c261836f128e177c2f6850112660de41bb8fb1053603147f6874704de10bc20a84170b36171c49e42d1a466252416885bf0a1a179c3a8903f009a48dc4a382711536250c27e84ef126625148c881c7232602f4162523384e20b3491f9233128948fe166923d84e2172491dc1c7222d48e60d384ab052a17b4261523785a240f291ac4b1074213a2919c4f109f213d44a18933128e069c28a82990986132487f8d31016e24fc6abc5951aae11c2387c4790262422c387523188ee1b92917c32b019548ae17f922aa45b0bfc0d3922a85970b2c81f522b85961d42914c30104b618541a55037891622aa36bc5b10dad34062d88d01206d1e9e02987a6a44f00b4055809d0262190402f522587aa488e24a840c9de304440878ef0a2970c348a55217813e0182906c5a9208d1b1e1fc81690d8d48061868756a3c7173c231510384ca0be20afc09d02be440c02f51df82160cea8eec4351f3947261328618994b329403051ad84d60c3c15451ab8a2e185412d8564a2cb48742cb82c88307060c1025139821647f2896c30723b9448e17f91aca1ef0c1c8b24e1f8bb2387a859c617093942a628c9024833b14640ce4dad80ae36b26e5c0571b95360602a90b29aef01bc85446c789ae1b1c6bb4919877a00c402f4005821e36041db81790f220054002891899e701bc6794c678c12319a7d9c04f2042036a7acc4b107453d06020806a98fb0c1463e468d8d1a15fa779c4c121fe34c274ec3050bdd394e027837c9b4f122424e4c678902127258dc27904ee12ac8c88d3122463d5a114c20504512a66025804f028905ce28a8173060e069c261859722ca479a548c3132225288616181cd05911e5e07c82c482e714542cf81730612068c12c84c9098608ac2c785970b121e5a4cac30316291fde0f7872a8caf132426184ad06f91736088810b1ca5156e0e882c88887165c2c482c282e714540b98dfd0ab644b489b84c1095a110c30986bc8ab714540b984c10b12165c26481cb03ae445c28a81730982163c2cf8c05225a44dc6fe84c9030e12b4120825d088631242ad808303ae07642c485cd01be02d423286570a962c6a32bc3a5092a112a320d08b0c6517360a2814f0fed156e28a81730992075c0e584c10b12165c2ad80fb0589156e28a8173226e020c26481d70396076412e84c1095a))) (q (q (ReplayFast.packedGroup 6 0x3c4757822f00ae15349518ead02da05a4298811d00d649e48a2801f0f52187435286a1220e1a4433081bf0996400475d461d9d561ad475b8151028a22f2298c0f1002238ac95182410252077a0b6c54d0482004471580f103be14c493c816c8a6304a408e416d81e23abc75681690482077c0088e2b1d56028c1178eb902da00f41d88eb11d7604a4035801d003e400426586610d1618740c9820703f904d676d8eac8023004404e8eaa811315742094011811203c475781351d7613441dc801104763adc32f91f9057341dc65f413581e23abc0448c91191e356475e8073079204d432f8eb719ce441c2988ea7088e0e8c01182b91d6914c611d82a30d8206e426580130a620ea232fc1550f2104d66ac8ebd00e603c4757817b1d82022409a908f0cbe017475c8ead000e400c26586451afa08d4296ceb3042a3ac209ac07301e23abc02b86310c6e4404851817519d618846738235045e3adc0aa81510d9e3aac7538ea9195204d435f816489b708f43ce4089811205ec76083f707e63aec6ac8ebc82f703c4757815702b23a9c0bd8eb6837f02440788eaf09a20fdc0df8ec102ae056475382a31d6d05ee2968eaa81e33aac95c80f1021e05ec04e8ea71d863ad40aa814f02ae07340e88eb71d523b047568eb3046201bc01784db1d7e1b3475d83b907ee1e9a366c4e107921b3226dc05307820fb471440f19d6a0754778909f214643d40aa815123f23a9c6548ebb09b603c476190ed195d47e60aa815102b23a9c6548e1d1d81427e31892b9213e43d404f8923197e197c75c83b91d5a3aec71c84e1135e3b0c22384db1d4d43d69478ead213e43d4715802f053e027c02e863121463bc4367c15502a23aac3678ea682f74aec0bd45d7888e11920bdc17b1d5e175c3c8d1f91d4d175e11e8eab013a4aa43ce417b80a6016c26d817b0bae3a9c75b814f1d523aac037809d0d223ad43508790a5770fe41fd83ef07ea3aec7608ebf1d7a0f2492852a9875a0ee41df8ebb0e923ae226dd2a91d56136c08792b9a1ea38aa954d0f51c563bc48fcc10f1d553bc67788eaaa13f427c75944dba1ea056476083fb02a23aa40378e2b013a05ec26d4ef1a13e3bc2367c6cf1d513bc67598e2b1d6e0cdc118809d251e3ab4778820704123fe4758509f83a23ad23c8c1d11d660cdc84f45d782aa05440ac8eab1d4e3aa4760809d021e01bc26dd1f925523aea0bdce2b010e08e411f82331d623adc759817b02aa05440ac8eab1d4e3aa46548ec1021e072c756802f00ba175c3188639053e428c31281c90f2238740e884cb08623aec09584db135e3ae42629279077e20a428283c90a9e3afa954c06f19e641842188031135e3ae2876d2a909c243b2954c431004a0eac876d0ed1d750f761f4835507b943d60ea8eb48d471554201416d82da08d475c8ead24f200f410492a90d46064a0e0c3551c9503de00f83a2801f0154151800f219643d488380130381003e006800f01ed40261f69008a56f08c434852b580e208dc86552b3805e4ac2876c15921d94ac605080608dd31ba41c952af9d664ab60ee8eb4880f029c2aa8406a557134433052a98412093a374c6e90a094a9e08f811ca54b03ec1614deb80e237aa94dc1291d691e76267879d25354a8e0ed8eb48f3b000c007879ca51f073475a5271844e1a9e19b86a68437086c42552098a2e09649384a27944e2b8c1878a7ea3af29dc596830f15b524964928a25063a2a52492c3170626284248fca27062e4a3a485c9251216247c18e8930924b482448e830f124941ae3fc91d71045202e71c81e68ff31fe44054f2da3aa41aa549c31d15253b2e672820d19253b1e763820d04123b2a763cec704163cb2433d2450a951ef63de80c910cd491630392449bb7376c745470b81421c2c20140f5821e03d2950c8330192273294fc447021a33d294ec051070549a6025859f24d1038602780e0a53708f434b4e17a13a04c26c7cd8f099e134470b4d8f9b3a13346c75299824e31ba94bc3b5078231ea94ac01507211fee3e980c911011fe63fc87faa5270ee493f5291a0a62222507c313062e283a8f6c31723d92b0e5618a5b061e2c4a5f9cbf306060372947c313142548868a39220a51b071c0f2528b859e2f5a944c2490d7d4a1e7f6902d1fcd4a160d39146a1c30e7c870528384b215920f9c02b03e64292940c58d0b2e138a93fc02b0a12429493ec64f0c753a8e0f786be8fef43e43fb4e779eda043c79d4dff877237fa719c4d11d45374e6e98ee89c6304a40354e2f9c6239dc71782091c6539de105820d1ced49ee0ea84e89f5b16347d652799d5a12ec75c4e838c0a433a73ad0f9220538c67188e75041e3a0a93bc025004609ea93ac19f225931b628b8c6c864b1764192527393322ae43cf8a08a4e30c140cf8222844b122c11250d7842e435a937c3d90a1d49662ce85a124b227fa85cc5810afa0e7c85c526d8bc617a42b651b9a37227b427a89eea4d7028404f8dcca4d30d741c15267845e1982932c37b1c0124660508918a4c7167c1bd5261808a1b8292fc37b18ed497627a8852a4b7032444352598192218a92bc5c90591495613282fd83de0bf21a3c2dd068d28361758a0ca1770c3c7f3833903d242ea929c3cd07454946220850aa49f02e4013524d82a611aa925c09f0cbd49262e78466a48f) (ReplayFast.packedGroup 6 0x43444aa4c919a2240ea647cf7d1f0a0a8c79746a78d4e1ad2638c3d306f52e0e27e84fb170517ee2fd854a98bf04449134c118b2e09e413b8d311b7d30363069282980f0cbc9224c018c160d2209dd24d02752fde183907a8703013c83e838097eb01d47638f2b041e3cd25f8c0750416348a40ac81507452f4e00e802101b52f2606b80cf1cbd2dfe16f8d2496d717042914b679c82390c1048e3c96b30c3c18e8afc959b0fcc1ed4a678292011c0a346c583de44aa20fc0bb083d131e28886c505ed06ae56e81ab098d287e40a83a68c87476450f4135826a3b8c32184ff09f230a2321cee30c8630d2529c48323dd190e25b8ee3235d00de01b80970c8604c2510c1251e81279628b8d3c92f30b8c896495f95ba131245ec517034241e2453cef321fe2b74698913690cf35a481a9074901b185428b825b0ad91d062559154859f09c416780d50531168e5c981038e82040c2d18609091214a23fcc309028d1d0608185a50b4e301c2d58a670b522f4c3a087f7873e41ca3a0c5a50e82300427f8b5c8f5312c41d084e28ea3130c2f687508e8316942d58a670b4e446460341038b52169c2d585a50ae6168c3a08bf717a6299c60387a913ca1fe4606880d228e37f40c38051038e18740cd923512be009c7ab810305022884355830d0fee2b32406c5a5180216942d48bd309fe11345ae47f98b4a30442d38c070b56299c0e385a50b4e301c2d48bd30b4613ec2808c0116ba1f961cf8d888f5316ac2d28a67059a16942d38c070b56299c2d1879d84e248ea3c8c305033e48ca3a0c5a90b4e16ac3ce87910a7e29845f88bcd06621d023cec5a90b4e16ac2d184fb0a021e743d48b59179229745f7839f038e36223d4c5a30a0216ac2448f030662294c2268a308f3b2fc45e6844d16b51e466a98bf48e97032443d47319b66118a38dc61706060d22385c06d045a082c83246fd8a2e103a11ac2351bd51bd609682f308e20f6487946e5860a09d40678c5e8d9f168474e44c78a32131a0fbc0a320c906ee91b904903ee06ec09846cd863a09ac0758cfc8d8307bc91b4697a0760c5c3a78ff50d12147486483388d2746ec095466189462b9232fc26306ea1d1c7f746278b2e1624160461d8a32068c6f14531821203746d2452d8ff241ac18b831d10190e5e181834a859701043a542b982a205120dcc55d04bd05ee041801f07c505b617f82ca826b2d9c65b8b6b16fd03c602591fe811700c41de92b0802300c41de870a801f08bc1f583b509a2101c37c90c7220e1cc2006c46907c1001615181b8800703c475780111d7e05b409a8e2b1d56003c760815702b2054c7538eb719520a8c006800f1d8204d47158003075a001475d810900d6007c38d400f826a38ac00183ad00223afc007810900d601141dd8eb8801f004475f81351c563aac1f6816d01e23abc02b800f1d4e05540a78eb71d5208ec03786e50c42022c0b2400f80223afc1f681351c56000c1d6816d000a3aec0788eaf02f6054475b823b0546003c26583a918e210c475e8073193505ee09a8e2b01e23abc0bd822f255d05ee75480111d7e0fb409a8e2b00060eb40b680051d7633cc21883a31d6a007c7184135800600441e08ebe8007004475f816d00060fb4760813502f638aa09ac0111d7e000c1f48ebd07da3b040028ebb079a4942006c08b0fc9000e0018e2b2536000c71580051d760f340088ebf02da04d400680f11d5e32ec0358ead003e01140b483a31d7219141cb82b881170cdc957400f81e23abc0088ebf02da003411d8692801b004475f816d000a3aec0788eaf00e601bc0458ebd1d520d8c0a781511d4e3adc007843124a5000e75580111d7e05b40788eaf0a5a01bc001800d1d52053c0a88ea71d6e043c4bc88a68a5b004475f816d026a03c4757869704763adc0aa81510cbe3a9c7548ca9197e385c31b44db8c9210020b6c0a51d5504d626580051d7604d471583cd02d90e5e0028ebb06c603c4757823b1d6e05440ac8cee8573004475f80f11d5e015c75e835508021be437a86df0d22392c11a822f0a5a3ab20b6c0051d7603c475783a5075231c400f836508623af40358073021203f47538dcb1d6e05440ac8473168904d626580051d760ae40b683a518e20d6c75e8eb900e604d215cc0f11d5e08ec0db8eb70cbe0ae4367416d8996001475d80f11d5e0f1475c84db00623b0c3d3807300de3af475480170a8a0544433413580621e9a002c0f11d5e001475381551d6e08ec0088ebf1d56029409a8e2b076e0fac2688626826b03c4757805700223afc0028ea71d5602941f5814f1d5201bc0aa8eb70476432c88390c702da047c09a806b053e01144908eb9086206fe1d7873682db004475f83eb000a3a9c0a78ea900de03c475780571d5602940aa8eb70476432c863816c800b004475f83eb01e23abc02b8eab014a001421a8ec102b2054c75b8ea9195208ec151806f2196360486391070212043c715813502db0eb41e986fd1d7104d60788eaf197604d2002c0111d7e3aac05283eb01e23abc02b816d1d6e0544754806f0a62001486590c7076a0e5a002c0f11d5e08bc75980111d7e3aac1f580a5000a06fa298c0f109a23aba0b6c0111d7e3aac1f580a501e23abc11d84d1001d00460b68eb3002206fe9568e2a82db004471583d5081e00447158eab0146)) (q (ReplayFast.packedGroup 6 0x1d2c8458aa1233a2bd41358fed1912337467f8d770e8e0fec36680e7133e1c3c502519d95421a2c071874b145e422c577919d021235de1358fed191233744968cff0e8e1d3c1fd899f0d1248dc5028b2f045a35da8cec26b1fda32243a38475133e41345028cef025a285c5a2519b87f614d40ae9188a117038c5a947fd9e9e1ff26f4c1ef1fe535de0518d769707185c1cb4a358c2e0d3a345cb5115422d6451a868b026924a618e826b0b4a33747f689290e8e1d143a78c89133e1abc34483fb246e0aa459780a304691a2e2d8831d04d6132c2e88cff0e8e1d144cf86af05f20bdc15480af1bd21a2c51ed08b026128d651e8a3496b3038c5b78b8317011d2e3a58b59143546160178e1496b31d2c5ac8a8a8e971d2c18791ed147d42fe18790bea2f30ba4675515b83de45fa8aac6b71c8544de0a884891e053cd62db8f349f4f3e9c15c8522a1eb01ac0f150a5808a01aa809d2771029038e8528b4501c62d1487a90130b7244ae2408f03223f0544886c4810c56122e8df846e81c7122c63480e2a1eb43d45a3510b86623c0a87acb49214a2d142408c6916a243ce2788b4aa1db107452950e38b1643260a8862aa17f128c0f784c6a14b42943028b45168e42de24090ad881e1272852cb4f169213ec5a8509f8b823e9284cc6b91a1d38f61968e3c990b0b7417f8c84947b28ec27d8a3ca12311042734c0d8a2e3032846c02122f1421e51f90d91275404e809856896db466c5b64ca1890232822e1c46501c7170c0714bf38bda2fca4b7c2e9019500d601a820d02d601dc4b781f4a0f3035c8f250778c2642fa839c58d0a1940d616f82ff2003185c1a44fe78c2a0e127b7c61706060d3a7a7c0c9208d3d36087810b18a53cd6075826322153cae8448631242d3c261f583909ce73c240868e729de30c3c9088fe69dc7146485d4edf8612146483d4edb8c26145c3674c01865e3002654c14f19513b460ab8155202936ae19892449a9b42541104d298ff241c25b4cb69186242346234d17823e248264bc2091dbd01b603680731da1296e2d48a5a9897145c57346c98d923d2c1f98f4c8d930fdc1f88f4e86530ca417986c9211604ca58bc5db0b36108e2128423004d19066b8864111152bce0308eb5005a000a491c3051a511a8e05383bb0d4523760b492aa916b2d2c1b88bac813f027c6d5892291670104927489f988a31342778c38913325cc4be84ef12d5222e016809d02220172444cd4d189521ee04e80951db106b628c81ad033a34c243ac2cd192d1f6e16e89948f9b16342cb84e48e9747b455645cb8e96172c18488dc8f8b068c12c9145033a164467941ad835a13023e1cd170da51efe57984ff162d06b656e81ad09911dc60ce915a8e9711443a541a1832e068401340e1a04203823b7c8c309fe23c23a5c5cb06120c1443d8305089e0c242e588e10f9a22742d1874b208d172e184830506023bc476d85cb0ede22d4459889910ea1f1413280c9223d1dbe228889e8b97227c2288a17025a0c2476d8431060a3cac2e587bf01921dba2e5cf2b113e11441828309142e04b476d84310f7e172c3b7c88910e61dc43b7903b06263514496874f1fea0fec0ae8689231208cc59745cb86123b6c44f8a17025a3cac0a7844d08fe17ac469903b223e3b8c3a3857904c2098c44d826f085e222c1b885cb0e02438c45047bf8fb61efc77187c29e570c24778889f08a20c1450b814f08fe21ac1808edb083a23f47958d5918b11f6692d87d89e57037419982ef23aa1f640a78ec69327264c4d2489f9e563cd444f83011605227e20e889f08da11d46a28ab0913f0c2477888d106120c14180812d1db62eac44f8b031dc6272a79acef11e5f0c244684f2b9db62eaa790c30f05f13bce84c91b29de3113c18488c69dc727f47604edb8bce1112764c1d505913b1e7878f6d02163cea11bc23b046e3e3a761c1a3228935161898756888b122c79085c302a2148a071cd45088a053c0714925924a475a760c31322053af62c685851d793afe2c68ebd8b2616640c14a5b8b56169452d400584760012506c301141901c603892429d77027c65f4eb987824aca50fc581143d06fe1f581be8f53171c3d442cb824a0b2a75bc2e324e9278e04a89e285eb096c17a4eb580564292759c5c724692f962e78be49d630f54510493f80da24fa757c5d922193ab618391e6817f09e405f40bd803602f2380c5db0e012f962d28be49d57172c8e14ea98a3242da6fdcdfb23f9202e40581e482ef01340bb4ea7812e058274ec3f31caa467431f4e7782463d021a1c30903f90cfe19f83430bdd135e11e84d68be7162c7b7453d8be614f26e1cdc31fa1287e2c485970b1e287a72fc35b212124b68fa892d2075390e1878e169c830c346874e3d85a6300268cc59f1a3138c62dd8de3039a3622715c30918d9385e1358d0e9bd703148c24dcb838e421a6d8c59f1b61316e62d8dfc9b03066c4af46a781461a9a6bec5190602095c8564d4d9a9a31042978c469a9b14842938c3c98973114626851f1895344673b8e888d973dcc7a1810f1d21135e1fc84d70d9533f624691ee896712cc1024cf3840a0882677c46308121192675c30116292fd65fa8ec71d91339e07582ac996f013c81080de995f3d8c799810f1cf532a6838812a993709ac4bd4957891635324aac91112ae) (q (ReplayFast.packedGroup 6 0x1a2455e892d1a8a2cbc17d81ef06e611dc121865904251efe01e874d0e46116c2268be509e2273c27889bd106915fe01e84f10afe2c1a3bac03d09e2232a3a6c74d0eea13e45a44775807a1d345d64773964a13e457b474d89fe00f48794723974200f438ec4f11745180627f902a8b471c7425e457f8656040c16984eb84ba032a246c303026e11ce53380832019107620e8cfc858300940fe4269a0fa03748f9813722dd06862f6920a81a3139c7ac84e4808741e40a6403d81a248fc021884d007a071c75983e310d6034491f804304d226e2021c103007a071c021853f212231a2021c1a1058200f40e385a51d66010c1f1886b137a207a021c03d0086071c75983e310d620c2160c03d038e3acc160442d901e13fc40942c187c621ac5cf427f808649220d0c03d0086034492440ff80a244ea068c103007a071c1cf87f71f5a14fc0688487091a382a068d0d90b2a0e7c8e74043838e172407f82d9129601940f1804d025500f60818043007a034491f81a1233226aa0d0c1030afe034401e923f1056068428e8ff5062609e64cb84ff133509a627f89de81a3040c021803d01a215fc2d181c704f209a481d87450e0e20a42d285c91fea0c343df874d08d611b4285814f22c909e623a862f04d314740d040d1807a0344133c5cf08c906860e385c920ae1f3427284e70b022052068c1030afe071c2e482d903420c3413c811f00ca3fdc16287cd1f5a3d5c28e815906c63fd40a88473173d00f601e923f10f2040c2bf80d1247e00f44eb8267058100f608180d1007a099e204861302b212720b6c259189500f60b685a50206034422d82c1007a1f2c4de88d6807b040c068845b02da0b041d6903b0e8a1c1c3a3826f0b4a040c0e384cb0a9a105c13f82d506ea03243ba85050ee60984134826709d610bc3919257007a18040728353087509fe20b903b0e8e16943ea87d10946205c4bd827f08590b060e384090c26127423a862f0a3a1f3483b9257029e27920b6c1030afe034422d816d11b616a44789053102d05b6081857f1722040c2bf80d1038e16a47f787450e0e1d345298b9e80870b4c12e8ceb1fc64a3402190d31975010e02182d3038e17248c8816d058206c22bfc3310afd21364dd84ff13cd20ae4e284ff13e520a658884ff15e11c3642b84ff1059168e57e84ff16590b0613b832b058103468f181a1065603442e7845e89731a941274279838e4a340f18241030e1c32068d191038e172416c806904f24a340f181872326068418680d1048221f438688ac81a3172407d82c5025603447ab41a185b2071c64441038b9e068425c8135089a040c25c84f109f6306a25cc5cf0342040c27f84b908a213ec2268b59105616942e789bd247e3bca25cc10309f613fc5b1923f020613ec4f581c703420e7c7d6914f0fee147408184fb034212e42d28c251052032456881eb0d62168c3358c2124de40da414c4fb109912e627d89bd109906862e790190342040c27d84ff09722d5422d84fb108648fc4ed8829137b032440b48299aa62fb240bc5d109d641143a384bb0af237da25cc8290972040c91f84fb13a512e625c810285ab105c06485a91fde1d1c13782d489733fbc3a3826f20821d142d484fb082e12e416a80c9102d0b5616a84ea9053068422d810309fe2bd225cd11d097247220d0c10309e213ec60d810309f613fc0d08b6285ab12ec21741a18342040c27d923f13d62f54568884d0b523d3a0d0c2d50b92071c16c8279232201a40d0410382062e842e789bd105223b44148103174248fc4f78aa510a603245638c370b4a3d3c56b4ac79aa6411c56b4aa585b2372a414c1031742173c41489bd889a04d2414c5cf1742040c2808451158e2d6441485a5247e26f47a78aa4958f040c2268ba0957f151c273479793e6215c7a78ada8e9b172420a85950b324874164838701ca10ea081c103119109e613c8796867b447464a8b2e82070cf40818ba10e9a2ff2081c10309ea2e8419e8bf90e9b17143a6433d82062e845d884f5185a39d427a8b2521fa3be2081cbb10a0217245d0923f067a038c22d874d1066040c4ef881f9e9e2b1a3a6c48122150cf65d0881f1cea2c1491f81c70b922ed487e903b0e9e1a243a686690e8a1c1c3a3826f0b4a14043cd899b157e03241ba841716ae0cf4275842f04c20c3418c803d0592039421c811508ee1e9a87ec31316ad207e5d0881f1ceb0b4c195871a903f14045d08e7515ee116c40f4e759cea215c5ab8313102539d62808ba10b9e116c5ac8b5706262a9216ac2d51ce9372e0e385c901fe252c068806502551c36386833883434a340f181a104bd2d5e81d874f0d123fd42a8833882db09c40b68b57016a0b12686c32d1a1a055c6e550d9838e452273ac1c70656322607d82be859f06941674b5f96be140460b4b57a32648aa57ac4fb169d107e20f90fc940b0ba451a47fd8fba2d421a3c2ff068d1f7607388b68d1706cc28e91bc81cf2d1c073868b0ffa28145508a9b15ea1f6c81d8747133e0c742d589b71e9e324486c872b030e1f740f482f495eb2a6c2d588291e9e1f6c4de4a0581c62ab454d882d140a09ac3ed89c50cbe03245ab8b5d0506285c355812d1ce91ff6073868b01c61ff45034a05861a09745c147fd947e2a6c2d287fd0fb62612366c14d08fa42aa073ca2f01c6) (ReplayFast.packedGroup 6 0x30cc53b8adb03de448c3fb4347868e1714218877509961d34891803d124a1e343f7842d12522c12216ca95085a1e6c3cc8cdd210a466c3ab478d944a20043c7878d14e228446a2892d23363fd23a6c03d0b9e1f742808b6914e625a456b8fed205a1b021a3c5c5007a173c3ee84ff0a020d1c53b8c3312da2b6c61b81ef0e9a13ac3fbd28716590d1e01e85cf0b8a1f7428084ff09960d1c3a68451182d1d368918332868f0d1c3a6803d0b9e1f7427f84510fa51fbe593892915a91f4e5908929159d1d3601e85cf0fba13fc2288a68868f00f42e787dd0a0213fc1a39035182d17162e2882b176a00f427f90868b8b1fbc2e2830d007a1dd481d8747133e1f4c81d87450d5e3fd428e87470b8e1d3489881b309ca127c57290410856426a3f7c5c5007a173c3fb87ef0ff91fde01e83328fdf14043ba87ef13de2a6c43f47ef8eea0c343f689fd078d1fb6174803d04ba2a6c448879f2076061c3a2913303bd1dd601e85cf09fe1f722e2c03d0b9e17143fe468f807a173c3ee45c58d1e10c4265803d09fe40ec3ba87451fe217143f689d113161e1c3c289ab19ba42148cd900a8b8b00f4218874d0b4a098c822903b0e8a1abc3a39041007a24947fa80c90b891dd601e84ff0a0216943ba87d593de29cc0cd88528eeb00f481d8747133e1dd43e9c9d1131609e648286c104f11dd601e874d04c6185412e85a5208a0e5c6a8474da0761d1c82088010192426a347c03d0b9e1ff4218833189fe0424265803d20761d1c3a29041133e1abc1e384eb124a3fd410985c5066209e22e2c79f2262098c84d8d7b19fe1a3c0bc91fc84272844512898b04262452275c2e909d50f1e28084ff007a173c5b48a7312d21b0456b4331925226aa0cdc2631a29040e56f84f91551038627c84f5126d00f60708373007903fe1848db081f341c40a6403d81fe173c23180e106e600f4070810305b21dd41e381a903361f4c2e2851518221d3407c833105850f1e08180e1007a0f1c3e947758b9e03fc22f43c785b217147c0859706624a92081c0e106e6038401e83c7033606a425585c50b3e040c58d8774878f038401e85c5038e362430e868d01fe378c8a685ed08420f1c71e917c8d3b0124026814c884312ac6c4835b222103fe07f844d0d3a10843e9c80f174d0ace0f382b303c11a766d580e0884303fc870803c81ff038407f83738c120dca07fc0e101fe173c2338957172503fe01e859f01c2176425584210d1a071c30e8eb30d3a1af42f6914d06fa38f412f80fe8ea31d4427a91248ea3270427c89f4859f04b492a40e181c200f43ea82cf059a09c40d38bd710521d4491c85ed10fa229c05b8d5711750b3e3ea80e109ea204c4fc82cf135a43f44ce42cf81c213d43ea881313d239d444040e181c20b3c084803d11e20b3491681a70f2220a42f6900704be24f40f342cf902600f43ea87f709ea0b3c3f782cd04e2069c3d087d2859f00f416787d510261fdc27a89ce91e31f5407089d2859f0b340d382cf25161d440668adc8fab252c47884f50faa204c5f28f4f1569252e47884f51026252c4cd845b1069266e4788813101d252e27a8501169523c63fb87d501c22fb446bcf4f156d1fde40988d70fed236e2f688a691af235c07088db08b620e246dc4f901c22d3a46bc0e11771207e30b8ffa902703843b8803c8fab00f4070877110261f5440f844d10f922ee1668271034e1e8446248ad861a1c6a43ec50109ea00f45bb89bf245a2be487e8aa69053069c919481f807a038440987d50ee2207c27c844d138223041668271034e1e8240fc9f5059a09c40d387a111e5205612b8f6e8fab1f5428084f5102600f40708771089a2d2a3eac813007a1f540708771102a13e42268b4e902b310c42c80c90b4a411c56f481381c200f43b887f7101f13d45d147f781c22e9a3eac45508a2038401e87710faa13d42808b608fab306c27c8b4e8ee3151c88c46bd8352066c013469d9bc643fc0d480268cb332d490c84c48ac714643b84101857e053c69e40e1807a145432c80e115ce102460881010a47184c8fb41018a2a229c2e49147038e075c08042c5860e3122070c03d0cb2184c070856318b6152a070c03d0cb2173c0b98c5b0a2a203c30980e10d790ac6158876081c300f40d485150d3a072c0ec81d70faa0b146df80e10fee04ac2988522858b165c2c48add0203040416247d5820a1f52407c03d0a2a196462d861323ee00f428a84c90cb2173c0b98c5b0cae011434e80e1180a400c755880f05b21192407c7f70256369429147f78b9e03ec23247d58a2a301424a8c59074a400c58e47bf80d20b640f34659807a196428a88a70046231c3d5d1f317251dd658b8b928e9b34c456e84c08e47177404983848d3b0b3413881a7200e130c14c84ad1ca5196601e85cf02e622ec081803d0b9e05cc27c88e68aff1854186834122123fd2291c7c709f21f4a13fc25d1fcd040e2e7827f08bd00f608187230c2600f41b9c5c50662122429142fb84b2145c1849050842740ec3a786890e8e267c1898c91241e2cba01ec74d04262ed4081872302da00f2121c483093900f601e903b0e8e1cb45d68943175e14bc252851103de2aca109c1030e461d340b6803d09e21dd4226857f0f7e0b3413887a1030e2ef481d87470e9e1eac5c48945176e2ad438c869d133e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c5b98b7115f22d841e3832516ed084e184851904250b3e0fb80e1059e0c242e7878d0d1d0b3e0fb80e10f8a1a3a0fbc0e1040e035401e84ff0a0213e43d682cf185229ec61d87b90b3e1464923858f183623cc184881f064a2cc40fb8c42859f038406a85cf059e0c243c6860189f213fc06a8bac859f1f143864213845601f432b4103917e13d446040e1842600f42e787dd0c02035407089d10ea226fc47f8985132e07bc25283310a2a09ac4d38c550a3a131c6848c05063a04b44e2862b1371038610987750e9a03543c285ab020603843b99105085613d457284a516f1038606a87850b560c0c3c784f501c20b3c5bc478f96e20b3c49a474d842600f43a68a2e8207040c27a8aa68f0b00f451b84f514751dd610988b68ee72dc449a8aa706622be2109c21309f203544e7421389f2140430080d50eea1e142d58213020625c461d833116620c0c16742138f0a173c109877302e605c43cf80c5030e45147c085890912212c7d3477389f213fc06a8965184e2b4c19887728f1b387c0b9478589f2035401e8a488eeb13e428080d511e603543c684f909fe00f43c2877511d51e3627c803d112518063008b468e9b1e7c0c3803d0b9e1f747c0849f15ca10ac0b8460189f2035430089e909f2140406a8c1b007a035427c8a6b02e21e7c0c38f81093e1d323c2c5ab0f3e17443a3874f10da228c458899f0d123bc23bac51521fe09740b8879f0ff6061c174876f8392077a386c4f909fe23aa330c4810cc11b366a98a86859f411c2e880c50e8e051c4cf82ce8cc30544781465f834e25e22bfc14d1952051a275cdff1bca3a6c1dd8ea0868f24ac59386c11529084e12e85ab0ba21d143578b83061a44c40d9879f220a061c06281e120e217d206ac0d50c3a084c1a3803d15de24cc5a68a2f06622a821a3c34701aa069c2758347042603548a68de30afe2d1a275c8b7042713ac1098501007a2efc4a38a4d16160cc455b457f8afe007c16e871b1ede172e10e815124810f1e18b91a71b2e31d21a3c3c7136e0d1c1e385cb0b561e7c2e887470e9e267c344893315de3bc455045cb807a28ba1e3c3470cbe1404109803d078e172c6a985d10e8e1d3c4cf8689149a1e7c58589471de22ada2e5cc21164629b44b1833115a10d1e27589b70cc213ac1a380d5007a172c0c3879f145d172e2ec85c10b95198627588b68b97167c2e5914c8cbf084c28089d28b971b742bfc37d1ca6012c2fa44eb8a020d1c305821309d642dc5cd44eb84262e9a1a3c21309d600f41a38b4d16a628bc2908ff5063a2a82275c2130a020f1e01e8347950e17443a38a4d178a251c5df899f0d822ada180c6ab0d5e408a109c0d51bfa173c34681730a2a4484602921f1189035606a80e309fe14045d8868d01ab035401e85cf04261ff45b484ff0a0230dc5ed8a730f6e1ed41a3820706022ca40fbc31719ba07dc3ab430194e60c0412b8c170c2e32144f7865f140a214a1a3c03d0426035452d803d0b9e1ff428084ff186e17443a3899f078d099e18b8ff284271dd45da80d504261dd413385c50a2e081c2a6803d14b609642e887451fe22c1466e900b0a3a15943098c150f661ec40fb42678afe18548bc8c85068d089620b866084271dd45a480d504ce03543ba8213044a172c08485cf09d609e422f44eb8b4a00f449284ea8b9700f4534889104f316848b4830701a625e42c986cc844b448c109c0d50b9e11943ba8225007a084c13c85a5965a30cc4b68adb066307bc9434279807a035452d8225066617443a286af0e8e267c3ba8213124a0cc47fa8757082e147423a85a504f227422d2d13115ca06cc24f84e5240e162c2358b9489d722846bb88ae8427084c53b422581aa173c1128464868f00f45ee882b0e1a197c53b42258eea13ac1868a9b10fe1fb43b740d581aa038c28084ff044a23b460b90ed17f9096e17f8c00844b0354303853f234a08945c940d584b60d1c2e580d50b4a067c3ba8b6f0a0230dc28b87848b4b00f42e787fd0eea096c1a3803d0a021e34539819f1fda1d1435785a483ef14d40fb45a5807a29cc2d284cb15ae09ac18e8ff5055214740d987cd203624a4594478d81aa096c1a385cb0a2e067c3c2c259241208ac6b9909503c103561a385cb04b61e140cf82e3053a0a5406a8fb10f0f151c3d44785868e172c3c2825a83ef3fb43a7868919ba0fec84281f7234d1e162d0819f05c6482475f829484b7096c3c2882b0e1a1e1c01e819b14ed1e1e01e84ff147e066e2d5819a8f0b169412d8347007a173c3ba87850ffa14043ea47858f0e096428b854d0afe1e144d58cdd0a3a1594309884c8f0b40ec3a786890e8a1abc7f887472082081c2188b052016461c3c24787807a16944c588011e9e28422bfc51719d615fc914425b84b620ac5da803d09fe2df451f84a30b56205c3a6c42b15c9096e0848347040e10c401e85cf0eea096c2e2903b0e8e1d143a790411fe21abc344874d0ffa14043c38b288e9b1dd41a385c520761d3c34487450d5e3fc43a390410212081c218854d0e9a1e1e805878599ba0fec84291a7014608cc12786a5217a1e343c3878520c91e3681891fd23f51d361a3877504b62c122e2c03d148d096e2e582e904ae096c51a8b5e84b7145c675825b085b18542bf834a868f00f42e283470eea2dbc2808c3712da) (ReplayFast.packedGroup 6 0x10bc1688415082e3abc57f8b8b233e2e42066c22501aa11342d585d10e8e09bc27a842f082e2e2205cc0d50d2e41540d380cd0b3e089427a88cb095610b46f185df0bda0a6c06d88a9017602e405b85c10efa227449488d2835706743728d310355089636680d508b60892066c1a70d2e0b8c14c8295019a236a16acc3709e2310a112c6cd044a023c1e8841d173508962fd808f007a1c8c16a880710ba214c42182250fe50b56391808f0bf61a7401e898f14e60b5452b469d8e46023c34e4723811e0f442fd871d0e821c8c41c4741811e00f45264723811e173c7f687450d5e2e345858e43202d1c7618382dd1ede1c6c29e8257003e020c367c151029117ee04785fb174d1b360478ba68bf7023c2fd803d0d9a023c41c808f007a1a7446b898e8d3b066c4e945fb87a2035434b90f7034e0c1c14d80cf12be0dbc06285fb089a03522fdc03d011e1b342e8874704de17ea34bc59704e609d469891668d1f02dc06f46018d3a1cea2fdc42f082e2e322d3c3cf216516960aa83488ab32f6c2788be0835f06bc3a0450590f20354463803d111e116c0b880c90f9110b60d4874087a3023c4674347879e4532198c03d14e613c453d424d8912427a0b6c5211859039e46784fb1191023e073816d101a023c12685050612145c01e8259033e1804904856d0ace17ec0f486070a3a44bc2e887470e9e267c3968689068e1a3c19884f122fe30fa198cadb21762cb20b6c0d5011e0934073803d04b2067c9048fe507aa0782047c03d01ce023c406868d066609342d085050612145c06a825902da067c75b86012412159c11590951d7e081414d8021027a0cc41e5c39f152d0cc628e810702b611d43178baa811f093407385050612035428b8259033e482419890950796139c04785590d9d093607385050612035401e85cf085a096428b861d03464094754824d1fca20341e881e0885b039c2d291ab085a152c1979228885b169406a80e70a0a145c0b6868d04b233ac2168baa8b4b039c2e7803d01aa145c282830904b21694126818702da272c01e871d0d2e19f43a785d10b56169c5374697a23a35a4508424d849a3f9411145a58a0a169420e86968b4b00f4073868d14b6173c06a851704b2141418485a5030e05b434b8137028e03142e8874720820a1c4e5469781aa039c0b68b928c030c2403e88bc8b4b425c126450581aa039c0b688c6868f1a5c7fa4331a12e07820fbc6250a09040e48f8a2681cf07dc06a80e70c0e10246d340e781ce14542d288c681cf07dc07380d50eae10241a3803d02062acc1688a47160a0cc45d74103807a13c40814347891242ca0fbc3470a2a039c06a81f70812148a2fdc1a71d5907de1a381f70a2a169606a88a700461eaa1a3c0e7068e07dc06a86010bf61a3c01e85a509e225d461f8b3506622b8a2fdc613081242cc12e83970bf6159a300cbab068f07dc1a380d50812180430980e70d2e1d32300d0b304ba11d49008b82868f00f4073912f0e461a5c300903b1fea1d1c3a2899f0d5e1dcc1a387d3099e14bc8d68ad48ee7039c38e472381ce448c3914601807a1802391c7750e460c743b94775807a29123b9cba309e22b3a3abc0e7174613c45d04723807a44bc81d8ff50e8a29145d189cb0d5e42d234bc03d124a13c448f41f781aa039c463840903ee145429141f791a6231c0fb80d5081200f44548697111d07de89181f68d1f00f453b84f114fd180653584f114d116962d28a768917097440540e78d1a039c06a803d0c02167c28a8dfd228e0ddc0c383e30916102483b8ae703b2072c3918c49060e1d5c528879f13ad180607380d5007a122c22d844d14b618043ed868f0ba21d143578a510ea21dcc41e8b911c862aea3b9ca2d16262a7c70b88228ea32944587830f15751a3e01e80d501ce122c30087db0812113452d86130ba21d1c4cf874d12161a3c34b831314111a3e1678a1c8c030354073848b08121134309845b0d1e180401e8a5b0ba21d3c34487472082173c17783330f2e08043b98fa90eea0ce424e81571e7643bc3a8820903de49ca3bacb3b12611dce01e8ac320d60b544eb460181aa039c245868f0c011d5e309851d20b218ba300c0d50812184c300874da0b21d5a300c03d0812113422d852d124a090c580869723b20c4c16a89808487102430982428a7b195c0d281990a79122e01e80e70e9a2eac5c9903b0e8e267c300875708ea04dc24591ee8c032eac300890a8ea327440c6879f223a28523a6c0e70e1b12345c9468f881242cc12e81591705195e18387a1053a035c7d84601941e0b3c511453d860e41e47d88296885b0c0c21640e781ce035401e888f118e102434688a90d2e234a1e3c3fb0a790b3e54686c11611039e89181f7228e061c07341f7807a223c2d582d1119223348cb887881cf00f4447879f10f103862e387e481ab035407080e7169613d45a740e781aa038428084f9177103861e381f701c200f42e782cf01cd0f1e45b81f781c207dc30082cf8a2a069c7568f810b2e43da109c3050a2e48240cf82591fca08ac0f081df05c635ca0fbc4f901aa232a081cbb71492251458383311569038606a803d0b9e03840fb82cf0ffa1e142cf85190346040c18482130482095c1e384f516f22bec5b183251702418c88743c781aa00f42e787fd0a32040c18487850b56)) (q (ReplayFast.packedGroup 6 0xa740cc81a5004e165c2cc81a7118e1194225837b0ddd112e14b858d0b323694418847f10d60d8c22546ef829e111c50b86ee8e1b0b54463860f0dca113c21b8869012622dc19980cd1a221f4434ac4f31069195e796850191123f2217fc50109fe214a16ec3a90ddd0b5600c88d0819b040c279892481773dac2aa8f76812702ec066845b0125059661c8521186103e616a84f509f630b2066c0bb012601a406688c681770b7417f8b1505fe0b7407c85a10176314449182970b26185c8b940bb8cae067c16e80f90b4202ec7b781d903f6059206dc8c9119e13bc46540bb8cae069407c80db017602dc17f82dd0d2a185c0ac83488caf1c340a8815905ba168407c901b0b26195c39c473b8792127239cc5990d291c3616e82ff200203e234ac46d1189195e7b7825702cb1c6c0b2881e8b9705540ac844a873710441eb42e783de14bc26340f981f2067c38688c682db147c0b6416582a234f207cc2dd1a4a163468f84630126059416e8d2501f2168417f829d0b2616342cb8273116616641cd83d306da10741f2416585ba0bfc14e80f90126019c39c40f985ba079c16e922b05fe024c14e8d25118e195c06b85cb04ae163468f8599073a118c07c844b02a61a5207cc14f0d29024e07c809302ca0bfc16e8451025732ec0358041053903e616e88c701260bfc09580d31d6e03e2095c53d003e01ac049c73b05ba0bfc0958f6f05ce164c14a81cb1b9e024a173c73b02ca04ac16e871b1ede185c17f85a105ce0b82095c73b05ba05943ba80d301fa04aa3bac2dd02ca119c2de8d1e8e9b29a45678c1512c2346c60c473ba246231c0b286170c03103c243849c8b9734940f1827303910b9e2af848721650b7e709840a82cb0bfc16f82dd02ca0b9c3a6416585ba0b7c0b2845f1ede0764896846485c3056485642df82ca1dd417082df0b963dbc17f829d0c0217d22e5c16501ae1dd416f82e10e363dbc17f85cb0e761b3a2e5c2e10e363dbc3d085930b962fda16fc1650eea184416f84608eeb059422f861708ca0b7e06982de876f0edc73d477390c613f442a47578b160db23a7c74f099e13447e9474f9f2e13347cf47238e9e39fc2668e80876f3e5c1db8f9a82cb448c0b242df85be0bfc39183488e9f133c719474d9a3e163465d829485cf0b7c17f8d1f024a1634173416582ca23323a2c1c903c5059600c81648e83146c7094165866a0592391c15502551c7627b84fd18251c2e38583c107763a2a377c3e506d9096e6e187231bae3a3a0d7c59706d905960b2846523061c7412d86ef05c236cc0d7854116ea3d0c3e3888d01d622e238ec6ef05c236cc0d782ff230621a468f858d052a0a5c0d280db00460dfc1d387410e8a1c7427e84f717b11c76075871c8e8b3cf41d88f3e8e8313f427b884e8e3b13f444846ef84b623646d982e1035e1f5c44a80eb230623ec2a08d2711e5096e170825a82cb059422e88d082cb234416f8c630e3a150460f861105be042417f8d1f0b1a2dfc14b8125069e3dcc7488967013a3bac37781648e4736dc1d78e8a8e3b0b7c2b4470b9d1e0efc7e646e58b760b9428646cd81c62712354c31d205d1a7618388c68d2f176c76d4693820e3692317c333242518ae28c84c30b2e16aa2fdd0dd10ed17460e491628b8b145480345aba1ee3ab2162c5a10589169e37281ac8a0b00f4401426f8bc209ba0b8c58d02e112a63088a0c894f008c8f9406d80de01b2216c5e1007e01040a6442780a632921e8c0990e150dde2db86a8868f09045f842fd81464ada167c0a324e109be2f38bf2844b10dc8dd41af886e041c13a8b3e83570db42c584e8833707140c241718b32198431540e18a8e4a0206ac1c50a8e46f2066c0d3018d02e61248b2e811f49ec1eb401981aa02e422d803d01aa02e40478019089a261c3ff8a4101924834504408f807a006411284f5149200f406a8019011e02e40d784ab034e1a5c07091671bc6223c1b785ed05360314067834714b617443a3826f085e105c52040b9807a0064522408f844a13ec2e28019811e02e411284fb019a0062063c30305d21a4a00cc5ab13ce1ec43d98c150f3e05c42e880390856031c3a38ae5133e12a425380190bfe42743408193159e04c492a40cd81aa116c047822509f602e44198225017213ec0cd89cc811f023c05c822509f62e82047c225017213ec0478baf09f61c745828b9501ce03345da40e7826e4432047c08f0172039a066c52119b902e605c80d5035603344e5861d118e10b42d585d102e21e7c3a380c5030e267c6f185ed029604b45d2894124aa2ac205cc0d50356187425581a70d2e459c6f183770bda0a6c05c9079038a08040c240e18d2e069c6f185ed0536177c21684ab0b3e03840e2841e8357089427a8ba3019b035422d80cd01aa06ac30e85ab044a066c1688831106e0f4441e879f0ba214840c3874719ba18bc8a6899f059e11d42d340cd81aa033428281ab089a10b430e85ab13a217443a38745133e1c1c17e43d18b8244aa17ec9c912021fac4e380eb082e10e423a91c5114e037c2f6814b133204b413582fc8357035422d80cd044a13d44e7819b1069033605c80d5034e1a5c183829b019e43dc4af8d3106de03140d590550b3e03340e280e10b5617443a3826f07a10d1e4af83770b3e0d1c7578c67084d0f461b785ab044a) (ReplayFast.packedGroup 6 0x3e2c74b8f49230a3dda06ac06905ca04d403482e301aa35cc13c83071e82053206ac37b00d20b8c172809301aa0ccc3fe80191e5a1df40d782fe81ab09e403482e305ca024c2d0828b01ae00641998f2d064e2f2423280d5083d0a665958a75052f0c5c61c427980d2098617282d4835f3c5474981111ee905960b28c3481b71c3443140d3950203ac5f340cd90be218c290886480d301a4069845d035d01a606d827900d2069c7c08597053101a61308069060e033413c826d035e1164229810707a636943e74261819a0984852837b2282069c3a240cd80d20c1c13080db019a17b42f388c7081247da066c0db0b8a09e41308069060e024c066903d0b7a163414c83a90dde32ec19988b705270a4c74983b91fa90a4e1df83b11d2906963be84f911690336049806904c20c1c3fe80cd06663efc0d287fc84f301a4149826101b6024c18385ed17a6034c13c845915ce41dc3a281d30a3a0f34377833311a23fd48c68bbc84f301a41838bd3052609847a0874481b701a406d81af060e116446340db80d209e41308307034e036a13cc1af00d2179c13c9073053109e606981af04f201a413080d3035e0c1c22e8bd30e8909e6020845d00d509860698261035f01a418382d4834b1df427f88c8832b065418e8317151906565048313143904ae56c81ef12d5034e34e8068817b06bc55c406981a601a405e82430255052e211846c82570a742d0806901a6024c199812b033e02f420481952426312205ec069053a1684069812b034e067c13c841d017a06940c380930666137c232903d0106162c2c3858d0b120dec6248297018a112c16e83a90a7a0db40a48469209a155c7588d11104a052c34a884f10a214bc42b42dd80d20a74069812b034e09e420e84df08ca40f42c4858b05ba14f226fc069053a034c13c841d04c2119220ec069089a024c034844f0256069c3fe80191e5a0ccc1bd877d1f7d04ae14e80690b42034c13c82950b261634624903d0256119420485a10b2611f40cad04d02a634f2095c29d01a60a542c6903d003210745ce40d3853a14f4049801900d2034c22c8f2d0666065428040d380d2168426f88690c1e04ac2fc80d31246146a069c29d032a01a426f812b0b42183c2fc8869004a034c3d4819f0a3504ae26f806908ba01a426f88690256248c14b8593236d04ae03484df089e21a40498333032a0a74062812b0b4631f43d0818708960c9c8db45a380d2137c2cb8599089e21a40ca82dd86f60b7226fc1950a82024c00c83330cad112e492874b06e2168a1b3c60f0a19065614e853d053a112c0ca8c8100d209841b38093089631f414e87a104be0654034826119020a5c91c80bd00323cb43f8833309be073c75887748aff217c40c885510ca37a43f344df8a8e34443b9444b853a112c75b84d781a615fa225c29d0a7a0654034826101c20d9e1ce846486c300645ce42618c1e1b920cac29d0f0e14f2034c29d0a7a01a43cd8093066606543cb903d0b763f245d58ba30a5e2e920d7cb0d149e25246f78bc0832b024c3cc414b9fbe0ee474c4069804a01a40a58195035e0094034835b06ce459c049879b0666080c3a6814b099906be0cf83cd0e8906560a5806906ce0d6c8b38b47032a1c7460b419589fa13cc5dc414b80d20a743cd839d0742117c1d0839d06ce007c2dd84e508c23adc069912d0296073c26f4069804a065403481af04c2067c2e84261804600940ca80691a6206bc0498c71089506be034836100321e6c8348ba880d30a7403481af0f42024c63e879b04c2069c012820306661d34266cba7073713bc5d1426189621d5c2714195853a0984434819484c30dec034879b053a024c0d787a1034e1ce425890690f3d06be2cc81ae832b197c2334069812600641a88023004a1e6c199827d06d60d743cb886920d21eac1d68453073601a408383d504c2081c0cf84cd039216cc7e484d70ba606460c880070329174e34086872106193c64f85090a9e3f722d9c5b309ae12ec7ea86c71f4116ce7ed84bb1f191336492810309de2e9a130c35d0f2e1eac1cd907110d2146c14e85a11726176c2fc85d306d20984146814c84c3024c199879710d20094101835d07b21e6c1b590690f56114c2d0839b00d20f545c985db0a3617e42e9836904c216cc83883ad0ede1cbc7ed8fd51dda3f5c7da8f870a9e133410689708edf0ccc3a6c74d182d1cbe0128023020e0ccc3b7835103a612ec7c684d79efe3e2464784d68b67249408186430942105c2d986ad0e5e2eac8608ba48f571e6c1b5879720d221a41ae80930e711ea609587448e73102c1998b47019a1ce47ea83bb1fb91e7e27185c708bd1e6e2a38797207a16ec2a545a3924a040c32184170942168c21741ab896206aa3cccbab148a0c5c54946438c862b0a3cbc01917510f9600f8025162e0f92321c643063a4764547429d853a231c22e82d48f1f2b6461a8b2b1872471c6154785803222246228b3320ea29f23bec37117650a7614e88c708b20b523bacfb91f263f140078fc0817b02f408345018a82140207cc0f9113d1dce42f881910c61f9c64688648ea313bc431429d82560a7239cc3b507623f5a17fc2ff0ee51c3654280eb17d51bbe4548751062e223a225c25f10150a76463870d053a0a5c0d3858d0896183c81e86e501b5112e386829704ea))) (q (q (ReplayFast.packedGroup 6 0x95c30d40cf8c861d2c1c6810280d31454573404380d2033c17286e50b7618143ce8042819f1e5c0738069247a01a40218019019d034e3768e42819f170489b910d1739024e85281e080d304c4049806904e2066c183887501ae033c3c885bf01061b3c161814f0291033e098809300d2066c1839233033220a46a482710032168406a80cf089a2ea2067c0191752066c2d08019012604c4034879104e20c1c4148d4910ea48cc0cc80d501ae052c0b880cf0bbe2e7406981cf084602ec08040d381a645d42c58a5282e315ac1af8a531739052e049819b026201a443a8019060e48cc41485a10f22066406b8b9d0a3617e424b814a81ab11945ce80d51751024e8bb8131012631f400c81711751024e8bb87970b42066c18383250c1204c400c8093035e069c28d81e90db212142ab849c83d311942048c67173906be00c813103360c1c0b88294833f16fc1b3419b835e066c09882d500d2231c22e8459033d066e098819a835f0b5422788c683571df45b6419f8b7e14343078460825704ac618419b8ad20b52098c2e501cf00645d48261059a010c073813082e305c45ce414b826e052a0c8cd911b4506160018e2d021a3b120b2c01d039104c6172836081c3123c8f740db8b9a3c04733810d1e3d035638084b510d5034e67783d6819f118c6778522817b055c23640bb82a205642364093860e135a033ca7309ea29ba021c09300ce010c94280bb0425024e049806905ca010c03381a700323cb47c08597093e145494280bd11fa229444b886f04d623dc17388f4817b069c2d540678126019c03482e500323cb2033c0d301260ccc021806905ca006403385170d2e033c4704067803201a41728bc700d20b9400c8a4f008601a4049833301a609e41728019060e02f417180d504d6019c06d847508fe34040758b8e81b7413420484650ffa0dec4558d5902f60a4c73b814c81ab01a400c82e51571033e2d083070c260b142fc9212817b02f400c806905c60b9440c87e70eda20243b585b110be15fc36081ef0a6a14cc4cf86bf0da6091c706833a8183090488440bd812601a417280b380322c32021c06905c60b940498043034e00640598c4710c62cf45428c4d15d602f444490750eb61d8c4cf868911f21b041838ee312f902f65758a850b6212ac30e897d0d821b0c341869f0ec6390c8d691d30d162faa059c093008601a417280c1017a02ec05982988177069c18285190b4e42a40ce8379010208a2059c0191e5a02ec4a480b30492366c81740c1812601a41728043034e09e4060862b053103060498043034e01a417280bd04f218ac00c8f2d017602cc81787630d120ce412484f7127102f6021809300d20b9400c8f2d0c3a0a6405d894904920ce4369899f017902ee00c8b391456036c29085b1145102ce00c8a7d0f0a25cc18b905a8087024c03482e5008600644448f2d0166311c6208c35167a2a146268aeb094a16b46698ff30eb6267c64d8f21082a1bd460740b380d20b9402180f90086024c00c806905ca22241998f2d0a820b8c05d819f1f1a081c13e80c1016613bc00c885b14fa2b843c2875b0eba267c34f8c1d1e42390c0968be3142e2e72059c0191e5a1e3c6188c2b21422b6453a81910eb61294340899f19360be40ba80b3026103061728093018102ee00c8f2d1112059414c80c10176033c4b98c3d03de29f461e85b104cd033e2778ae081832ccc2778b2a817740bc3b1868909de2b644b580b91655019e03482e51739010e03482e500322f1c06a827900ce02ec2c6859704e609d48938305073a009c03e8042817702ec03482e514b2024c13c8067033e0c1406980cd00323cb414d80c101ae2f241b08bc1019e066c2118a52819b00645d940c18126035403482e504f2019c0cf830505362f2406980191e5a02ec1ce9079038a06140f480cd14a60302069c06905ca1e5a067c1e9212a463c7f940cd8b2a162c84a82f081832ffc52c8c0b1fe6148460740bb80ce0c140cf80d50b8e0e7c8a880c10536034c05d40c1873e038205dc0d500ce067c1cf8069157e074418f8d4c80cf024c00c80d500d20b94171816500ce0ccc796829904f2033c06682e505c6076c52c8327051e061c00c85a108c61d0405d851d0bee1d6c3ae87190d3e03041eb836f097a2af42bb8a811a1e2f9a060c289051e16841ce84d90182464a06dc019167228ac49786c1153902ee14781cd03ae076c148801905ca139c1ce9193028e053c09c80bb181d033e0348067039a03541cf8abe80cf024c03482e502ca006406a82e306663cb413c8067038a07440ea81ab019a033c2318307053609d408383270b421d0407083c5035e12ec05d80db1e61033e00c8f2d06660c9c18385a101ae033c5e49079086e118c1ce854709c6162c3a083d723fe146c2f78497051611ac60785550a9e3ef20d5c307073e034c070829a81a71e1c83c4067812601a4172829904f20c1c00c8f2d02ca035417180670536097c06280d7019e2f240f083cb00b60f4c1e680cd14b2139c28e82010bee0614069907907b206aa14cc01912fe2bb46268b41151247a494440d38eb61d7439686670a1e034c08a40cd819a15fc52c886480cf024c7d6839d04be3ec403381e082cb00640b28299186a25ac53a8c391656416c83a40bb81760a7405d85550b990a766c88e968517) (ReplayFast.packedGroup 6 0x1bc7c782370f464ad437f80150026431c34d81f50722081c4258d2c835b011c05a81ac82670bcc03781330652427491841ad84e2037a0d4c647201d03ee10c87f081cb0ffc89c40e1823e3cca05fcd2d0086486205ec157195d02ee05e8a450086272c05d80e11742431435590f901f62c0c05f80ba81c31e5c05d80fb160602f4522827b035a09245d382410c1a03847c0914501ca12b41b3837c81c3231c5c980bb01f62c0c05e8a4504f606b41248ba70a2a090430685650a3a43fc02189cb030e06a4433842301c22eaa13dc0fb16060c3c55841ad81f62c0c05e8a4501760ce4369899f017f2e946f78ab0817b03ec58180bb007a2ea486882db174e15a41248bab017a2e8405f8ba30a4e16b48898313156102f601e8ba921a22e9c5c984ef017a2e8a0cbc1ef0a420bdc26386830ade1d8c63a40fb9726231c05d8207091903568c183d90952150406a40bb817625044638b930bb61e5c7158ba7060618446d88ba123060e6a05dc7970176250205ec2db017902ee5c982f5174e02ec46384a7032e2d1c0d680fa832f02ec27b8ba28177010c46380bb1b1a129c463830902fb04dc8b840bb8b7602ec84a84b305e102ee05d8043118e05f40cb859924ee47c20cbc8c7017605f430e85bb0086176c2ce8ba517422e9c52289cb1756128c2d88263032e166c20a897b0eb6456458141978b2a12c48f8417d82fa09ec0cb90fa84f716ec2ce829d026e355a0bec04302fa129c13d417d8b2e16ec0be82f0853b2c5c184807d02a6052207dc4cd174102ee5d380bb118e2e8425385190c3a42a487f8ba31a6213dc5a340bb85b6231c25380bb1d060a741cd40bb85b6010c4638309026e02ec533917101f6108a1cbc4a31fe615cc26342f59282231c71585db17250ab62dd85c708c90a3e90985ee833716c41e5407986aa2b3431e807882ff103423e840e818716542cb80c281cb03941c2407f832205fc03f40e5879e451203fc07f0032010c07289c3225243a44ff81730086221a072c19b01ca010c14584f313990a2e02189b683370734021828b228a066a145c2db228207220cdc9cf136e13dc4e9407f8bb201fc2cf828b03220b6c2dc81c9003a00840be876103350a2e0c8817f808611644e5407f8be20064021807f023205fc4f689ef09ee1b3422c89e682ff05fc366845913d213bc4f5417f89fa13cc4fa4119851627c203fc0190086181c03f90cf13a901fe00c807f02fe072414781190bb2167422785b9209e447c846428f8086272a0c8c043031f00644ea417f808600640bf901513a905fe021801913aa17642ce85b90392413c21e848f2119046602189f105de116c14740e58086273a03fc01905a60bac17481d103aa0734021817f0322241c4c887f51fca0cd408c80e5031e043c717804720ba01fc1cb860b1406268c18e854108a5063e4838fe5055a3d747b38f6b041a3b5c82e813d031e3d4a156c90713223f941568f5b1ed2083c76a905d072e182c17a8a02855b241c10582091da63d7c82e813d1ea2063e17989a281cb039406d82ad021e043477d818f1dfd0ab607280db16ce042c73282091cc104664838991023211840e4890713ee16d40d9801d134609ac15686b90e5a01fc4ff86c513a101fe30a839700fd11867f28bf5029e05144434119920e3f942308bf5029e072400e900d0231118682e8b8313950bd618e89a283230bac02182d31fca073417a8d7d032105fe175804305a63f940e681c902fe241c0ce82f503230a2c230417f840e0b4c0e48155003a3f940e881cd02fe020c5fa417f85d20b4c0e4802102aa05fc00e82eb00861fd44fb81d103aa0734234819b1f0227fc27b89c301be036c1e78555032239ca234c04305d60ba43fa82d3132203ac4ee830d13ee16d40d98461051611a4154862d0ec6301c02190ae88d3010c00c899104d6268a230c2eb008600644f844539d32112e00c888888870064542441f863a131a20ec1ef0caa07aa1ecc2eb19d50f2e360831d14510f1e05480ee873b16242cb855b08850e5602c807307e2432a1bcc22f1be90db61ba909886d305340a480b7124d0d9e28a90ff228a0114910421f831a087a1afc33300f50d3e0c6873e865f404c1d1432d831a099438f432b89da10d41a2421f80862642024c04919ee42ac10f8498864f0fa431f4305814e0e5483242ffa146420c21a83f7252a3872031c5d9066601ec1ec8327019e018a17cc36907c50b9e0758f44852b00f46d982d3052a1cc214cc58b05310b96010801b03610b8e7cb83f71f390b860ac91d085bb183c86742cd84ba0cb406542c59a1a1dc205fc5bf0a1a179469c8de30bba12ac2ce81c71b1202fc1ad86bc8587149c61942bf8b92445a14ec5bf038e189c17841a18a96068214dc5e50bda0d3a14ac61711a20c0c1958348817b071c14a814f017a16fc14cc599222d0a560e382bf0be602ea147d0e713850a2e4ff84ef13ed0a261bd84ea838719c421740fb838603ec2f9404d809a06c2130d041133e098213cc0970e69099e12b826684eb161c8214273816a45c2133c30305d20d3a130c1eb1bd6440a114c1532159084e0a880d680cf00f403341e986e220920d7c32f12dd069e3048da6833700746c04199847e0f1a0b8c0a52011052e2f282e082630c0c2fc4101821a3c9a073c25d00d1035e181847281ab)) (q (ReplayFast.packedGroup 6 0x19ec33b91010306246473d819d1f2e0f34285419d8cee060c0ce801301023e5433d9101123239ec8638f9d1ec600540df811b017a0bfc01ac0351e6506760408f95075a0ebc2858f96809f3d8c6ac804e830710c40408f952106428c0df81831f2d04e670e84350cc61bac39b4081810203c60d38ee081030d74025838310960674078804b0102401409c80150ff1069e00a8f0d0026388c7b14183802a3c340098431088e47f479941818c1a34820bfc0151e1a004c711414388623ccc7678f97244a4772070c0151e1a44e432d90eb1c1d013e7cb8d831b0a013c0a18e7b07aa4894207840d1f3a03847708177807e020c23e81ec8287027409286370c4204fa092c01511163c32027c0151e1a3d540558125009e39ec04e813f80260582027cf55002a04fc02740e19ec600547868013012e058433d90bd029e038209fc0151e1a004c0558f631d4e049651e8678823710d40a78f3281c33ccc0548e1c817b10d4070402b935e00aa024c013009100ae7cd80131f2a00ac73d80af9232028431b8621009305847b1402b9f2a3e6c00983cd0a160e8c7cc801f00e60fa40358f63023e0294799805502c238340d386790cfe1b4432483dd080a14942a685471f3d009e48c81f9064d005605e80af002a1ca47ca4015817600540158e7b02363b8400980491f3612547ce80271f320fcc1aa813f024a1bc209fc3db1f310496880873c804f02ec05e80af002a142c2288026809302bc05e8015005639ec02483ed07d23e749288f988237005418f40bd802a00ac73d8f97017a3e6c1db83eb00923e5405080150026164477089e309b618ea05ec0af1f2e02ec00a802b1cf612547ce80bd1f2a049408d84511e6610d41dc8b42824b00547d940bd81763d8c24a8f9d002a00ac73d809d05c602bc7cb805900260ecc018805f0c6218dc880908305fe188439b8f331aca10c408d843702aa1d941b98f9321960c6441640af8176005422d80268093004c48c81f90c7d00ae0928026802b004c7b1802b1f2a01247cd80a502c219ec88089191cf60b2c00a8f9707d602f2024c02b1f2a3d8c0098eb11cf602740bb402b815e3b847b18143008e02ec09f81830056004c6c18d85013a058433d8621220201247be924b1f2201c610e8e128093212c6c18d85043608640248f911f1e0b8c038413f827e00ae0158e7a827f3d8c0098f9b014a058433d910119860f047cd40af82fe3e540c08e7b1ec602bc09f83ad0e520eda09fc095002644fc4f140af815e3d5409f817f1f2a02ec6c283cf09360dec68c840e83070f0c767844f1cbe1e3420740af9ec6060473d817f1f2a01d405d8013025a3a9c0a4867b0bce0c1c88090bd13c60eb40c180bb0026125465b8e531f3a046c1ad8f331f2e02bc70e4183893a3fa41db418182fe00ac7ca417f82fe026c04a8f9b1d6239ea0bfc17f1d620b2c5108f9b1f2e0eb41f581a882ff004c73d8f6302ef058433d9101211d045e0188055002602740af908f0c6205d434881591f260c440a98cad1ea9010605a8041022e05fa05fce7b00261bca05ec0a5002601e60b084db0cfd01be1318301206100ae092802a806f00dc92e8854806f13c43a84015875e0ef47cb82cb1cf5004e7b18109002639ec00a8f3302163c3401580411f2a010c3478f55015e01bc01b8ee080df0054799810902163c340098e7b00823ac47cd82cb1f2e010c3478f5507d6015403780151e6604240858f0d002639ec0158f951d623e6c1658f9706a60ebc05283eb03b23df472586df0df21002037c06f1f22077c2aa8305045a03ec7c74015829e004c73d8109002a00d601a801b00d60f347cb83d51f360fac05283ad00563e540d4804f9dc234a40f6403580563e547aa8f0d015601bc0ab8035075a0f541e68f9b1f2e0b8c052805903523b8401f804f020e0a540aa82991f2638a43d18f911f1e076410b90d71efa257c12f91ef097641345f7404f87be02ea01ac1571f3a3c340158f95007635cc03580431dc2051400f809700f23e640ab8f95006a041c14c83e6806b111c7cb83b10bf500ae1e9804521ea07648d84015802639ec08480b50086249a009c10900b604446578f0d016a02f47ce80150026111c3aa82bf0e22005c1d48f951f320f2474e8f9a8027016c05e81111e1a32bc084802b0026009e02180dc8027010c0aa8f9d016a027490c8f950062004c083914b23de41f48b68ee100f20f847cc401380b634b47ca8f931eaa0b8c7cb80531b063614218843f0892009c7708183002500ae02d814f195d005602d80bd1f3a04447868caf016a027408485990b1a0054770802b017e0a7c15d827704e23e4c90c8f95030200d47cb82e3009e04ce0a78f54809f02740968f931f3a014c02782051f1e08dc0994035816a360c6c2814f1eaa01e47cc836302ee3df410280351f1d060605a92191f2a00ac02d83ad1a5a111c28580791f3102fe00a8ee100b602f40888f0d195e02d404e810902aa053c21b875508623e5c17180bf009d05fe02180de809f3d547c980271f2a013c06f828d1efa00d475e8f8e804f0d4c0f98390802b016c05e81111e1a32bc05a809d00a604240238155029e3d540d684370eaa02041718f97086201bc7c98047002606040138351002a0e4486390cb0462338c7c840159b0636141d683b71a5a05fc42540139f2e) (q (ReplayFast.packedGroup 6 0x350476185150c260d842648dfd0982162428681d70aca152c768861306c2145426484c10b12143402180bf219e075c2b2851d093e061c0578069202a0c340a880c3018a00ac3f587df106e1074408402b889e036401582d1083a2aba015c987135224044e3802b1331036622789d114960a1c13186ab0d5e343c5e740bf8a2a02f626484c1095a1af2057c01908ba2e72054d2030985011605285150b3e02a426191450b1e165c2c480450ec102a605481d9039e076c0d1845d20e2206c22880a50a9a004c05781730d1a00645dd83a909a20ae47b88fbb0d4e3f02057c01911c102a605280690c2632ec8a2811d0939029681f80698a2a010c052907700d2039c12084890a96451c22c8187039607640eb815902ae0b8400c8f2d1a22116c43288210fea0cf440c40a5814a184c28a8495006a12248fb40a58c26125424485150ada096413f80430b3e05cc0ac830b051d02360e68420811345141c2811d03cd021e10f8a74810313447774079886a1f82038c14914ce022202fcd7306d1014602380b7027a0362027c1ef072d012622c80ba804b009400f81b0807f46e408c40358b7634e46f1850d1c6201441c54015894a14bc00a402b9c8634146f74027862e444a00ac1ef04d6107a009cf6300923e54013802b1e66017c3a48027007e069c7708f9700260edc08f8d728027013c7cc83572202431c01f8f9b014a005478680131e1200d48f58e7a80bf00fc7cd80a5002644f2015c03f1f36029400983ff002a3c3405480491f2a009c0158013227238742188d5d1f2d012601f802b1f36013c7cc83f300260eec03c4027807e3e6c0278f990026017c7cb80491f2a009c1e68e7a80bf0eb402f80491f29017e0278f9906ae00ac01f8f9b014a0fcc0098027080239ec37c8035218e3c22024c3ad007e3e6c052801307a602fc89e403f809e3e6400a8f0d002602047ca803b007e01241d683d5079239ec7cb809d00be44041ca404980e2013c7cc80811f2a0d5400a8f0d00560fcc0468ee1010e3e5c02486d107b5021e0278f9907e6005478680131b0636140438431088e37ec799408d86aa383c31e83da810f0e8c1b2801f0046022404381410275022637e8082810f384c2f784130c1a117a024c03f009e3e6401583f300e60164024908080e3013c7cc80811f2a0d5401580151e1a3d546b8867501e62b32024c0811f2a013c7cc802b07e600547868013012e02747708e7b0e2a3ccc05483b1027100fe0248e7b007e0f5421880351f2e0e8c00f80251b0636140438f5502fe05447708f93046208dc11f8f9121ae0d0c7cf80710111021e04380151e1a35c40ba8677027d00d60158015023610d405e8034809302047ca83bf0102021c00a8f0d1f2a00ec009805f0c6e1884024403f807e3ccc00a8f0d011a02ac099408d807e3ccc0278f9900560fcc0a7870f1ea900fe046804f1f3202047ca8355002a3c3401d8073002602a489c8725015e39ec0708ee1007e3e441168f8f01f6077a01fc03f03b23df40b58116815f05e431b81248103050c79980151e1a00ac0579139217a19ec0098081010e0582040c02b02863ccc05780151e1a02a404083ad009e3e641f980730026360c6c2866d1c42025c04e8f911dc239ec01f884b19ee087412c82de815f10c421a80ae828702049538e7b07723e5c2238ece815f3b3c7cb4081815e3d540a7802b002a3c340098f33028639ec016809d00be18c485182ff0101050e0578f55079e011408e817f1dc216440a0814316860f7c22b8c710f1a102a057c02b002a3c3400980ab18be35c473d866f023a42f408f8f331c3a020689c8f9708623b3a015cf9d00563e5c0578081076a3e6a097c6b505fa1a82040c0811f3902be00980151e1a3e740578e7b005a027402f863102ea428c0278f9900563e5c1f8805900e6057c79980a901de1a440a981591eaa3e4c18d812e82bf055c7ce411799be3e3a057c1a71dc2045c0578045002a04b49178590810302049114117822e02040b3840c822f013c7cc802b1f2e0fc41ab80811f2a059c08b86f702be0e4c02c80731f36029420190810a9a132c29585451f3d059e0278f9900563e5c1f88013092a3e6c03cc0a500f1057e040804f1f3200ac7cb83f10dc6431c37c8117092a3e6c0528400822f013c7cc8117081a3e6a08bc6d11ca9020604083ad009e3e640158f9707e2016403980151e1a004c1e783d31f3639ec052802d00be02fc318866f214605647c982fd256a054c0ab8f551e6602ac097815f0d7e03ba040c3ad009e3e640158f9707e201cc7ca808107aa39ec0ab81171e6502060158f951f2e0f5c04080af82a63d52040c04f1f323e6c05280151e1a00ec1ab83f100b201cc00980ab034e3b8405786a301023e447be815903823e4c36d87a30bfe3e3c0b380f1842e07fa057c0a50df618840b04081809e3e6435181d91f2100ae0278f9900e6005478680131fd23e5401d835501023e6c05283e900560eb41e68e7b123236ec318863b097605d43248f7d02a61a8c7aa8f91042a02ac0979061084e07c47c7402b81021104015844107460d9402780af0ad2485424940af8882117a040c441092a0f2420986730302117a027c0f1009e39ec83881ed030600540a987f8809f004c0278f9b010202bc7ca41839ec6013c7cd80a5002605840408f950026) (ReplayFast.packedGroup 6 0x229447b886f11de00ec251841c81f70974065810902aa2c541378da48113022424582cd01f5022612e8615026e022207dc25d03422c52044c119021204e465d81091ae633ac100811904ba1854044801901f6348c09584f3155607bc5bd413980322eea08cc25d0c2a153408490d118c63edc81e83d90b7a122c1008139075235cc490813b023203ac79c8f3f1e6e3b3402c813f071e0f4209fc20b00b224d41c483d0823304246b983a904022d0c08c895115822f7c6e981ef076a0ec47d7811d1f5504665a181090752080409f81190282152c7e94141821213cc268894f0026073c044413f9ae6374c268801302ca01aa09dcd730752080409f813b1222282c52a8dd303de134469181cf002504fe6b98a1314f2245c0f78cbb1a4504ee6b982010276243427989151976022209dcdd3071a28ba09ccc6321a2122c12e8615026f0f5414d856c8267113405d4125999a333c2f7411f83d640c4484411b8f820324438411992b214bc4a9411789de13cc5a741018086274a07dc93909e625aa033c06709f603ec19840678202019c0758bd8820313c427a806701f703ac2ac40f3806e010c064803e806f00dc42c901d109d039e7928e6d021a3c12072c04305dd038616b81fa8097460c8678332808b1f7c28b859d008a11f418484b7104a0dc41bd8ddf069a35cc83340458a2e183c13e83d921a20964606856d089e12dc1bd882506e21674022852d066603846f9804a81c30d3414983a909ba0cba04cc4ab013103668ac82630b621d6c820897b085640c2061c3ad034902fe0528a2e815f00bc7958378814b0294054c2dd0175029601e8b508137385c5a140998b761084262403b831a128c13281ef223a1c7c35886ab00760c8c33590f91fc2084428885130e56026411f83f521b500d624080350c122dac04d815108dd026e01a85c10bb6026c2c1859905f1026e01a84810c1243245b54035890200d488f9014806b319c04d845b081e010c633910d026e19842be80348137026c63384810b8610242a2409b8902182465090e30aa5025e04d81a8810f00f401f8bbb019200da040c705085d01ee00c87d880db021c48d4069889e02ea02ec02b0175011601a802b0812038c24a8c690089012e2ae840902ee01ac65d801d19e5011646484f311bd00d62048613090244342228151006a40542324035890244340a890390aae0c9422e803500323cbc185403584ba06ba015c02b048600ac28a8c052236120c235402b814a0d8401a836105ba184c28a836100963e0401580a500f601742cf80af200a02a404b837d06a201b422785cf008a01a425b854d008632dc05f80810a061c8484180c30772392472683991c75030e1c388270dd228dc07586c8810313441c680811dfa38fc0878826817f2d0c1dc8e3f09a22f3203dd0cf1c71017605283610056145402580a9015e113c802859f012e02fc41f80a506c200ac28a804b015202bc22790050b3e025c05f805d018a178403d8151028e235204bc09702aa01ea05fc06d008a01a4195806d06c202bc0528035017e0e34423805d814a0d840158515009602a4062837d008a167c02e40bf814a0d840158515009602a4062837d015e01142cf882700bb01746d24097a042113c083819f0b7e0ac2039c5fb0ff60e343e540358a2a184c01a406d8a2a0d840528613006a0d8416e8515009602a42cf80a506c2011422783a907fa01cc036802b2042025c2ea80432095025e0228361089e02bc63c8f711d1a041c0168e151e7d01ce01580af014a010c65b406d808a0d842278515014a0ea41fe804b015200ac2cf8f1306fa017602182dd0baa1b72025c02b06c2113c05780a52042012c16e8106809700ac1b0859f0b1e165c05285890ec2012c30984ad1ca612ac2278a1f097e12bc2e7804500d20174001806d00e6393471d8435179a134404b8e3e80e712dc2a6929280db391c7838ef7230a3c2a02ec069008a02bc1b0844f095e12ac01584bf014a287c2c4859f0b1e165c3b08029009601b42e784b700ba01cc05f8e6f0216396a05fc111020101ce25b8069014a011405783610b9e113c25784ab005612fc50f84ad1ca6167c2c785970b121d84014804b00da01742a6807302220ee493f818480e701b41f88613096e01a40528045015e0d842e7844f095e12ac01584bf143e167c2c785970b121d84014804b00ba01cc26880bf0216025c73140bf9ca2025e86781c880e70d8405286130b121434021802b0b3e163c2cb8761009612b472984ab095e02bc02285150ff617d47158a99040644dc0a8854b0aca07441ce81031cfa3a147358e35012e08d202ec83f104e0174039838d108d01ce71b8e6f1cf21ccc103820d03fe3a1a02ec54d0186017489f888a80bb030c05f807300ba4a4c7934073a5263dea02ec07307e610d47b0805d0c6218e48518625078e140c14f8dad03923d9205fcedd017e3b62061c87b013a025476e80bf886a3b12036c361089e029430985890a1a010c015859f0b1e165c3b0804b005240842568e530956287c80285cf015e011403484b70a9a02fc02588e3089e053c0aa8107153201b480a82b70a963e8c3fd8f191c923c5c78d8053033102fe471854d017e030c1dc8af324fa1422061cf791c2a3d2a05fc8e31ce23a947248e9f1cba042c21a80e4805714541b084c10b12))))) (q (q (q (ReplayFast.packedGroup 6 0x178c2ce85e90b4231bc04d81c9003a008406f812500f6029467a810d0157006441d40a58bd646ea04dc1d103a631bc082859d007a20ec67a808d821e34ea01cc043040a02ec30780d90b3a023422e844f104a2d0c01c881f060604c402f80e1044a0d140758a30807300e445f8211011b023454582050176085c41280ab136e032404680a5040a02ec3078793017e433c503408d8182081405280bb0c1e0354189844f1686117441290cf011a2d2404d8b4f014a16bc4db826506ea1ae43ad8d0f18ea28e204dc0bb040a117441280a5089e2d0c2d78313136e183c06c809b031a038c12c890d0ef2032405f40e38176081422e8825014a113c5a185af136e099430780d90aca14742fb83750eb5035610280bb08ba081405d860f219e20944db8265014a17c43a58a1b01760814227836d1685030601c8b4a817f0c5c1318283208201a63698069067502964db80a5040a02ec30780bf0b76460c227915d1686209404680e3147e461c13186ab0d5e0862046c2050b7602ec307850d089e03646f1808d1a7102fe05d803916ee00d45ad409b867a03047344069862e1ae4369875b2046343c19c900b20ea08f40518477038500ee21981a48073081401c803b1f6e081430880d90b3a05cc09888c2807700e401d806916ba01a406c82050bb6026c83d83091185026e5b28069840a1764071860501fe22da01dc0a5008600e401d806912762d9401c8043138a2bf4102809b1692017422e8b4f089e20941248b430e964554556409b840a431435581650d5e113c412874b01362ab2055c44f168501a605d803502e500ee1028a3f121a26140718d8d00ba20945a78a071472129428f80c9083900e601d80390086082a01dc0390076010c4cb403b807200ec06c806900ba2d3c354875b0ec6010c4cf868911fe059c0d190bb061221da034c31d04d600e401d85ad040a2d2408b80691686010c0b288ff104a3034075851d05564734669406980d2081201cc03b040a02fc06a803900ba2d240b28825043e128418e85ad1c2e1ae43169041133e326c3b18d690e56106c6698189047214bc0dd4039817e035418e8263007616b45a785270d5204ac3ad875d2082267c396869f1ad207ac395877b05520aac01c80ab02d606dc81381bb0cde129469a819906b2326a06ac03b126602fc44d822d169e149c14f85f109962a8c18480d9040a41ec2a080d50e960942116c4cb040a167455182fb113500ee01d80be84370924548420b930a081416e89ba8077086c1058b49022e128402185ad040a0594412803b134e431413186b10d56186432e8429069d086e1058b490086081418b8165104a086c83a875b0eba410434f90c50176113c04d89968437010c102820b169213bc5a7860d062e16b406c851d099e159412083390da61b54820869f218a46b44cb420b8b5a01745a7852704160924013420b80ba2d3c10d862d0ec61aa41058a8a843708140b3820b042e209410d821f80d22d0a10dc263053e17c410cc74b1a1d085e0b282048417081406c86111a8209d418188b682cf081402180d9134e18446a08275060621da06cc28b04162bbc0b385ed0bca177c06c8b491b62081488a8b4f169a24cc12490e5017d059e5a98217040a17942e78219006a059a10cc205219e28ca10bc5ed0bbe03645a485e51b6224cc10280d9169217b42ef9115169e09245508ea31699036625b908b04162bbc06c8933031a2d348198aa0842b03ac10a40d9840a03642f290ce81b317b410285df18da2d3c25b820b145e422c5a68aef0946036210ad159239a47ea108d1830409082e2f6820b04222d3c102918305d615a45ba85411a8216f45178165168617b42f288250b4a417a108d1610409082e6d9820580322d420ffc0bb006a16e41b041439a46050c64b8ee483f33ff4026800283eb1c6c05d41f382124864349401180223a2201dc2eb007507c60ea809883df16dc07586af0e0e343c8af843883db098c8188f350d5611d43578e411e05077e7788d68825f02ec01a8b9c81f703ec09741c381f638320e0c0fb1b8d06fe07d8742836303ec83041af81f646220b8c0fb02e106b607d907e835303ec3d341a781f6454a0d2c0fb1c41068607d8d6c833b03ec329419981f6180a0c2c0fb0c8905fe07d906482eb0dc44db40d180d205d486880d102fe4052068c173075a05d40c280d1075216e40ba84b7030a05cc1d6903d03ba02ec24a828881a306040e8853f18d24244068418582e613cc0ba8b9718d214fc2b38183892a02ea0bfc1750d1a05fc0c1817300860564866851d09e6278458c8ac91806256c5308265217d03462dc853f01a1060e05d81750b3a176423e88c482ff17c47db8b9e82eb05d45cd4177882e070a0bac4fd02e5059e0b38b9c82e70d840b3c0491689059622e80ba82c310fc8b5415f82be08341078da082bf356c1058d5e8287348c1a3820d1f0505062f185eb06961c0a09fd17101b904ee16382910e2d04de2bc8542825716c4808411991f223dc29088fc81f703ec01e878b02321d1c7f680fa8233010c4cf87831fd61e5207dc7af0176010c3c1845d0ed203243ca8b1f1fd5032e06e808980f6049201dc25d0c2a00ec14d85648077097430a851d053615b404480fb021204746fe8ceb0402046412e83d51d6235cc00c80cb0bea054449f88870eee) (ReplayFast.packedGroup 6 0xf04041c0c11c0d01ee12c800d000a00e42cf859d129213fc4a1402580b60362006c0050072009c2cf85810afa1684103800d004a076487881cb22220e9c06c400d840e0014013800d00f6032c06a83a3003e03840418c4e81c3001401380d50746007c7678039077e020c65840d58196001401c80d51096036606c8e1918f503661d883b918ed035665983b9189d032e0ee9071195501ee065807b018707746f3407b8196003403d8207000a00e40618c8307723842065c00d00f6081c002803920e24a5c061c005004e03dc041407b800a167c65c807b06f632c203dc00500eb0eec01c400d801a081c03a807a81830efc05bc3bb1905025e2cf800506f616740ee80671bb9025601c859f1c220eec932407b800a00e42cf85810afa167404a807b1c020efc63d81d309d2030a04ac005004e0b041d14075800a00e41dc807481130dec7034075800a00e41d8838700ea167c2c0857d0bd6168403d8c771ad6074c51084e91b16053426890d480f70014931400d800a167c1bd800d000a167c2ce8067803206aa006cd6b041a36a2002c3ad004e178c2ce85a100da02240e881d703ba023400280dd00f633146638cc118a600bc04e810f00c20354318815508c64224668823b11ba055c39d8cd6800b01b404481dd011a07441d680270bc616742d0800518ba019c0a78c571e9a02dc09e84632432313c0068c7707ae320c24e80971ac20fa463f4067811207740e8800518ca075c630806d011a009c2cf85810afa16142f1859d0b42160c8ed907d0182315c231800d093a019c27483c502b231dc1648c730976294c1518a5e80cf16741d58c7b09a204e2006cc650b3e16042be859d079210240338c7a800b01b4044808d03ae07441d680270b3e16042be85eb0b3a16840658d2b1a5e03640608ce108c600348b88149004200140508d4f079210246a3806789d213440338bba800b00bc0b4859d109218c484480051a7e0d04072829f0bfa03c4699400d804e167423180c119c2168483e802f02d20eb42f180b7027a486464c8d431d6a025425d861f0c6218cc6a5908921d600340028077093a34fc10384090682097a06cc5eb1982051c086814f19c1032e036808d0bd6043c08880cb028e053c65e40cb80da0224046810f013a075c0e883ad0b420304672802f109218cc31b90eb0c42032c05b813d01be324c00e8077040e3b2c0fe8cec819733a404e85eb0b3a16848b881490042058c19a80e5053e17f40788cec818317ac2d0814f04e502262ce806d011202ac032cc6f1a7617ac2f185e90b420194088814f024a02d409f408d8b3a02aa044c59d0b42009c2cf85810afa074c0ec80131ac60f346f084d109d22eec5c480890a0a1fac604884e8113167c2f5859d17762e2401e80c1044a0f4c67a8ddd01d612ec537406d88b602ea032c08d19e9009e044806d00ca032c0e581d11ac631bc01780d9004e0e7c20740278196009c0e8857d0bd6178c2c185cb0691036663784cb086204146f38039055e0e7c6f040cb8b0202248a1803900ca01b401380cb05d211442098104819702242c0859d2286119c044806d0b02450c2f1860080cb009c03680890b0215f40e981dd228613a40328f41018235cc2fa40658072167c228806508261b846f383bb1bb903062f585e30b3a17a42d080ca80db0974013c0d901fa006404480d901c2096434681171ac6153426584310482167c2ce85a100da03044f88b2b0a06038c61c87211bb216c4851908902aa009c6bd8cf51a7644e403741178112038412c85810b3e16840e581d9004a450c8de90f10072157438540c1822e03042ce883b026600e42cf85eb0bc617a42d080c906e204941c08ddc822f16742d089d4820b379c1e08c6e81c302242f1859d01c205540ac8e27073e04148568466820b022407085e302b20554713839f00720e840a8859f0bd617a422884130256045c6f381250776041208bc59f0bd6167406291e1022d04ae2cf85eb0b3a1e2408bc8e921262392082c37f1bb9038607080d901fb030438140e18112178c070849116d5038606c80e081c7167c2ce8297165503866ec859f124a02ec226803906f60dc46ee40d9820a02242c085850bc616740e390b9229e495c0ac91bd08ce158424e40d58b3a168403d8cbc8113022406a408d811a31ba06ac59f0b3a04cc09a409b813614bc28f8c36814b309c0b68c2881370b0c6174089813617ac2f1859d0bd216840ee80d501fa0104052808881ab02ec2438e2707be0f3400f83a481370974060809b0b3a00645dd883b01aa061c0f1870301b231940828ce9021e34ba06cc25d0182026c2ce8019177620ec06a818703c61c0c082859d00322eec267809b0182097441d80d5030e078c3818dab04b2178c2f480e101b2322a070c09b0b0a15f412e80c10b3a00645dd883b01aa061c0f18703059209642a680e11a1606e40ac8d031a0e0f0475c8ce10c76192435d40e18182167400c883b021e355404d825d0182167400c8bbb107603540c381e30e0636ac12c85e30bd203660dc91f681ab096406a870303ae31840828ce5021e34aa06ac59f0bd6178c2f485a103c631bc00982e509a232d46f0929f0249009e2cf859d165629d40138c388183114405d409b83a6074404d8455007231bc1df83c1077237746f390031bc1026e0e881d30bd6)) (q (ReplayFast.packedGroup 6 0xf3c63b873702aa1bac6398231033a028c62e4029800e167c204803906f60362013c12118dd00360038009800a49b2003c027007201b4003800d008e00bc00485550b3a353c08880aa8013001c0068047005e00242ce85a1007e15546ca8d4f19b232d405a8d0312ee0a84152810f107641143f54007800a00240f2859d0b42274c002800d008e49ac013802f0012167c2f585e3005208bc01b833505a60ba41a5825308860c3435282632202441c4248061000e00b40189267050a16d435586af055633246958cc11a8641f494e4037805e00340048027008e00a4117859d006e1c0c14f80af00a201dc032803d167901de2cf85a11a5600f492c8cc120fa04ec103809f253a350a032c29f045e014c01c817112ee0cdc01e859d184611345f58c0f082e00d42a18c4c80a30a7c2ce8d4f12ee340c15a803d1bf20cdc59e4029800a49ac6ca8d2f00a201940168029024e331a032c0610c6218e431d90a32162192435a86bb1b0e366403282d90e26367411983ef035101962ce85a113a61c0c14f82b519d2043c15e80f5107603bc2d480b12089014669780050bd6178c174834b0052018431d86490d7605646cc40298b3e1684014802d0062331c6c5826d01bd011e6378051008e049c6294051804e0034641800918ca015c017822f00a2011c6298065190e31bc002859f03c204ec1038c5d059e0564639406582e23172023c051006e011a028c02f001a15546414037804e00da023c01924b1009e2cf83ad004e497c00680b7004f00341e08027010500fe0048064805f00340028dcd18d60f04002800d1b9a31ac0048d7f24d600bc01bc06d007100be046802f0c6643ac3188053000a00dc665810d19e205546de823b037e055c6e84037821200142cf85a120fa00dc653900f0ad6370201bc1090b4200148b680b5012100be002859f0b42022c6e0802f00c232fc0168109199641f42b5402f800a022c6e080278b3e009a004c009001a00142cf859d0b4200bc6e6803f003200dc0658047031a082461a8daf04923f941698b2a808f0014006805124d600242cf859d005e04d41d680370196212431c90b1039a37342f585e90142088c7f282b31bf2089c6a74037801a379c017c051001201dc044802f040e3fe42cf859d010e04d4053806d0b3e16742d0803701e6331402380df1a5602d40878ce4814f00642d0859f0b3a00fc0c68c350aaa029c16c82b7018600da053c0190b3a167c2d0803f031a30d42aa81350392008403680050b3e16742d080f322da332a017c08900ee001400485eb0bd200bc1698fe5014d00be0448077000a0144004859f0b3a03047f282b305b20adc00c8037018615540178b3d1ace0cdc69540c3800a0246678810f1a6d00be75c863b0c9200bc1e085552316024420340c180ee001400485eb0bd2029e11180a18b3e167400c8898811301dc00281e680ef00140e68db9003215542ce8bc280a301440e68c6e80a3002400c859d0b3e0014635800d1906155461a87bb0b4200fc05385eb0bd2318402891a3031a08ac11192691fca31fc15983e918e608c40bf400980ee001400481cd1b7101de03b8005001231ac0068dcd0782132c6af8eb90c7218940704077800a0024635800d1b9a0f0401c80a1099617ac2f4854f1baa13846e283d7011207346af8eb9005e18cc4c690eb1b9249a4653822b1ff2021c03b4089800a36e4004c4cb001a030c00485510aaa3894270800d1c220ee401c83d7000a49ac065802f131a448470d40098186132c0068089075a030411980d5039a0384002926b09961c8432790830c7601844248009019635e40de84e11add035606082330996030c0068089075a379c0718ded0e42193c27090830c76378495880090379030626580c3001a02241d681c5038e16844e9800524d6167c06080cb01aa079c07186990c9e1a9431d824f25623ad4103802d03f1038e1d684cb01c103561d6800524d6167406a80e18032141a06ac6990c9e1a9431d82531d760cd408480e4819735d40e68de6818300bc90b918b0c7206340fb40898b3e00e406083c10111030e006859f018600e4060925e8187132c00c83ad001a320c2aa80050b3e17ac2ce85e90b42141c61a8721210631bc0e68c6100a2468c1e2822b18f649a46c98c7e801b0034207405198c212ec63b400d80a2151c02881830afa16740618545001a00140f381c71f4a01b40724087800a057c6538c9d0412328a028c1830792030c00680050b3e16042be85eb0bc616742f485a109c614a407c81e7019608ac1118fe50f7e0acc04382b719b601440ad40cb801a0f24061857d0b02138c0c185e30a5200142cf859d00323fe444c88891baa35e41048db481870034032409786f6382204ac59d0242175a032c00503c1009e1d6837a801b00342ce859f20310036207800d0792009a02dccd709a2331a013c5810afa455a006c40f0822116c032808c800b009c002803900b6003404a8d5d012e31dc2b080c0812b032c00680050b3e16042be859d09d204d42ae8095001a00142cf859d026a157402d8039076a030c641400d80b600340e981d118dd003606a8005004e0ea406a800d000a00e42cf859d026a363c12c8bbb09fe259206ac5810afa1394065c00500b6167c2ce81d300f700641bd81ab18ed016e2cf800506f6016c01c807b081e) (ReplayFast.packedGroup 6 0x17c2a3801503a209740208617018e054c04a82d4818f127480f840e80bf093400ac01500820b540ff91370129009602082d4802b0104021813904ae097400a809b089612940748025083a023a029c1e910650106020845905d6010c063830300be3dbc38d81fb0296014a063c44f08b2460c1758043002a0374028c0511e2246d478980c3214a3912028c0c107523c4a020c44f08b2460c1758043002a00ac4ca80dd06f60ea478880c11e2500560218051018e117402080510086031c22e80d90236185c1758cf90f7a00d494891830ff6005444140d988ba113c14a40c780a20b52044c1371a010106020881080a3185c06c849d00a20224226840e81130314181814702a2031403885f520e2031c1818147029e185c855884b0e360d2c17581d1015611940448589098a033406f80e1021639b425d8e6081c3393c25d8e5881bf0314088810d01ce12ec78e40898c2e036424e83c9015601447d28547203e04e43918111021a022479440d9818a0c0c0a9814680a30314181814702a60314181814700e217d4826817b01b23ffc02840d9818a0c0c0a381511705035e1bb875c81ab1194307804f88ca0ab42864025804a013a01cc3af0071034e1da803881a30ecc01c40cb878200e2061c3b9007103061d88038817f0e3401c40af89fa00e2004c471001102962128008812f176c004409580e2035a049c5d906bd01861b58060811b471c057404f814a026c4e98095011a066c049804f017e04e404b91350cd61d7c669830d05a607d416a404f812a026c04680bb13a602fc04b82c505a6033402788ad05a902fe10d83130ae6065a034c31700d102de01a80ba816b16dc06940b1831a03a2057c61d0271006600c812e814f00645e140a5803227ea050c01912a9027e00c8b8e813700645e04097803226ca04ac0191345024e00c8990812300645e3408f80322ae2046c0191405022e27980388113006405d825d01120ba408c8303006d022612e80bb0032010c00481190606294c212817c804b0064501802513a5021e236800881074714004407b81360292014c0a3046600a203bc2130e3501c6038804304ae20541818b8305d64784134836080e3185c133403788b61c6c0ac8151006e01c485940658d6e343a01ac0350011000e001832e80c3000c1f2405b80060bea02cc00308f9014e001833e80a3000c2af4047800617ba020c0c910e500fe2db8ce6806f000c30b8131001100a61fd81c2801300a40048b00805302ec462836105d6205430880d70606458401482288063096c01c402980920d82004c04300122722012c52113a10026004816506c1003627b8038801300945218361017620c40188029001a0c5c064918700de410402b86d3089e02fc19c8249001100c605d8029031a20c41b084590aea00e2017c263062e18a2014c0bb001a00bc01b89130efe20c40148360805f00bc018803785ba0d82018c36108b22e541b088c5061200342f88335006218bc6364031807200c401b84fd14c900de5cd800d10622e1410a8b988063113c1b0402f86c2231405d860f005e03fc2c79246805f0d8405d8831004a00343bf89130053032405f844f129900361b088c5173e17643028025005e00a400680ff12250036018836110622e7c1319187082e0032018c029005e2e7c05d85d906c223142278edf129900a61b08831173e00a42278b8506c2009452185b90192105c0f64029804a2974014802f00ba2e6c1248ea3158900be1b08b9f01a22e52014c361173e03445fd802906c22e7c30285d9118a03fc4ae4029804a298c0148361173e034441885b90176113c0648bcb214e07b2014c83100ba2e6c1248acb061e0ce43699041230d009e05181ae804b02a41b0400f86e200e2006c1ef0d5500265e5805d17a1001e3288635033a068402b82a6800b028c0bf40038006001c00285e30bd20f542b683d3079a0024094800d0b3e16042be859d011e03ca006c0bb00120034003800307aa009402085e3001e1272012c0070012075400180190b0215f42ce83d5079a0f4c047805b1775003609480068007002400381290032002400380050bd616742d081db1ae6017c3ec800d03aa024c2f480050bd608ac2cf859d198a332c66a80030976083c4b5400f8012001c002857d0b0a05647648140801b001c2d0812301b9002605d80070b3e00346f3800900720eec1da8ddd24c23782004c0051b7200346f38009000e167c2ce8555079a0f4c6f08ddd001e004c0e78d630976006461a400d800e0f5420780098b3e1674004840900720dec6ee80190ef9001e0038025005e0032012c0250072498c06c4025804a16740068441092a117a012c0310b3e0dec0148031006e00e40138007077e009201ec09d03610096012803d07e63564701403d9a86009404a8cfb021e00146e0803900a615342cf859d0b0603ec6f8815108da34743208cd5024e20ec27f8844804b009401c40378062009c01c859f077e025a018c00d005e001a014c00d000e00a4017c409017500a6013859f06f600e41df8ddc804f321c0138c57001a001c2ce802919de042401783ad07920f3c63d8c77086a0fdc39b86e702f247f494c8c52805f16742cf807a8053009c006859f0b3a389c1e4807a804f321c0028c6b001a001c2ce802719de10c42238c7b00b20fdc0148467075a))) (q (q (ReplayFast.packedGroup 6 0x18b434f904112f61d8c36a8d69206202b480583390316091c0d381ad0c46106423c40238002098c29780232046002c56a4023862e098c29b85390b5a134c01186c3133e40a434f86d323f60cec12a8024804716b429c85370002015c269802b012a008c4089237005a08246cf40238b5a14e429b800100ae134c01583170a5e008c8058ad5005b11d413190491de204b4369897b082a021a015c26305021b5c8c087270d56091c014c619086606ba012c31704c61b0c341899f20521ab43b186d3206202b4805833b00760ce2005c6b90d3e41044cf86d503bd000629785270a3a000400280d9021a02a2002c05d0179000613185270a7216b418b800500aa000400580850ef61b5c34f81930daa1a1425c8338800b149c18b82630a6e14e400284cf2045001634f86d50676001419c402384c61d6c3ae876320821a7c344828323be47ea004c0a70011008604c8008803f0094004401d80fe002200dc1d50011005e07a80088027164c0098092802b005403a80c11fb900567eb80d31fa9004e03080ec802300bc8c086d710ce1c9c02a80288013002409280ba8013005c03680150266041c0ab808d00260024008808311cd004600980b7002e023400a806d026605540838021001207240918010802f0254009800900ba0054021812101e6345c083802b04b2202a009c013026601c420580150026111c099801b002d004e04a801301ee02ea009c015020e008c0108155086e046400d80b101e207242a483ab00261d3c0818fc91d123c3c7e08f6d07f208f401681110079006e08280150092345a00ac0bb003a01c404683a901f2010c00a801b00e2023400f8031006601cc746802d1c2a3dc2019c043002a14c2018c01f0036005403880f9011a010c79f853100e5007e07c8043002a006c3fd808d0062004c26880f9011a007c79f40319ae6010c7f281cf03a6050c11087bc803f35cc77480331ee2042c13c401b808603e400a80dd00e2023402840158072007c00e80f9011a01c400d80150062014401a80ff006d00e601a809a806f3a2479d8e051ed900c607c8043011a32da00ac01b003e005424a80710086020c0f9401f803a01c4046801b00c603e407b8043007202c42c4801f006e00c46d2917b009a1d1201bc4c5098242ac2f6921a8063023407c80531f96030c745401f811a01c401c8031092a03e408b810f003e00dc0294039811a0ea201bc08d006a150403d86ca803f01c407c8ddb1e7a3f2c7e784351712210427788428037023407c90a50035007603880f9011a035200dc0f9011a01c401a80f7013601e40ec806b009e006c00f83a7012200740478039006e033c7e5401d81f20234035801f00e203dc02783a7085a007451081d903a600d404d8d7300860da4023834301f61d3c0818f851dce3b1c7d4820d0fc501e601a809b01f202346b980710086049c24a8eb106d201ac65d8309003a007c1d1807901fa080c0a1407980e203e479d92051d8e3f1c03c8fc0824f03e40468f41024d00e67df80391f81049e07c808d1ae603dc24e81530289005603880f9011a03dc0278014820b01c405d409f813e264c06340cf801e041201bc037019d024e01b809280130604004404b80960022022c0450011018e01b8062824b067c0044123806e1e62090d03d0011046e01b819482333b4400441179c560022087cedf001104366068008820b00dc4924103806e040a07fc0370a5903f601b890a81f700dc0dc40f988ba002207bc60f001103d62ea800881e716f400440f18b760022077c60d001103a601b8b0e81cf00dc59340e5806e2872071c03715fd038601b89a881bf00dc58240d9806e2ca2066c0371039032e01b89b0818f00dc4da40bd806e2cda059c037130502c62868008815300dc495407d806e1e92023c309029a011c03e821c8093012400440a78012076c0f84099801207440eb8098814b002422c80ae813f00dc8e591c0804b002416d82ed029e055c012409b806e0cca047c0090092023a04ac1650011023e0048165011d01ee007807a8123002405e84c50bca1d4a047c0090176183c047849d0ce63f4404890a50129024600480bb011e183c24e86731fa203047e6408f8012113c06a408d88b2002203bc0a9001101c6227800880cf09941318a18808305d44e640378176002422e8040802b02548da8014805700841728744802f025400ace8d012a0052008c4cb0a9a463400b83c50eb20f347e18fbf00223f1200ac0cb1fa1002616a8009060602ec03880370029006620b85af0c31002616a80190122010c04d80b300ce00ac00480cd031e023c074830901760c4c130875b18ea16bc04f844d015d002601580b300ce063c04780e9011a3b040968519014a01dc837800880cf02cc0158191011e0c4c1328197013500ae05380bb0086063c033808f0056033416a809700b203a4196809a80cf02cc0c882d500ce02ae05d809700b1019e05880e900ba033405b80910176003c03380ab0192430c358866b018e090419e808e818f46a404d851d22b6023a058c36f030e451405880cc80cf00ac22d8066811b02cc34187630119029628c8595014a158c60240958186034c747407787c60022038c2e90029017e2908c7520da143a012c161010d005601280151706084c020807105a9005600a8257008201dc16a401584ba) (ReplayFast.packedGroup 5 0x2dc00080430fd601dc06680bb00e220f441987ff105e1d9c13185b1082e01a44bd84a3106d001e0008838800b0c5c818806f0d5641047f886af0da641d48058339067600141fd82330146070400390df0a750006021800901920002004c009016e003403b80270165003600480b7053e027a004c0bb011a006414f80b7000202ec07b8071001203ac0068a010052022407884750041003600480bb00e2006405b80010056007c06380eb053e025c4d2809b04d6019400b8555001a3d22015c019001203ac05d807101ee0a7c05b8001011211d400b8021812e007c24e800d8212026c0118f231e8e04440608e57023a3d12004c0bb00e2000406289db001a007c5c480e3015e2764004861d0042036c1248902805328044fa89db000a02fc07580d719a5006603b89868003000403b8043130e02ec038804300ee000405b801913a2027c4eb804300ee26244e38097082e03ac2a1847710f2274c0708781021e31d487289cd0eba092c122805f0c960dda013d1cb13ad00660008101009200640218001015e273200cc043000202dc4eb8001003201dc01389d1130e468448040278002038200cc0bb00e2000408480b7008628044ed80cb1342105c1898077131e026c075919504d602d400f8475110a127c77a80830cb1000603b80190002039200cc0bb00ee00ac014801900022824013890e805700ac0148001012e043c03b80a5148d00ae0008077111d00a600080771499009e3e180b8803302dc000807714a1000605b82630002006403e810501c603ac2db841706ea199435c870902260454687803f087210ec04e823b07ee0674326847a803300643559186803316c400082630d5e1c1c05d807101c600640758d0f007e105c1ba8439064205bc21d866508ee13540898115013a0612012d0310d6619a4075811302ba098c35586af1a1e0c5401f85b70e0e19f40b7857b1e6a10ec1fb84d50309000681886b30ce21aac3578263016e02ec0388001085e15c420b877b172240c482086d30d563fc4037900b20ea0c5c1fd823d0672009c19d4001817601c481886ab1fe219f41318429002e0234012802900de16c483a81b30af61474000849f09ca2e22014c0bb00e202dc5c840258d6619a4355870701d616dc21d80d10229008e0218002800b000429780771495000600080430a5e2742000c0010092022a000c005000214bc07340058002149c2978004800314bc2938023012a009413186ab20521abc0009022804b01748c3885c800316b429c85370002015c26981b5004a47ec18b86d50eba0cec19c900b048e098c015903100521aaa015c10b0385009618b82630d72)) (q (ReplayFast.packedGroup 3 0x153400180c9111e00144694009809202ec06f837b001e02dc0388008801b430c08f400981c601dc04d8095003e03a406680e502360b9a001c0bb00020174024804106f601c403b80b7013e026c6f98017000600747d080231faa13444e7400381c202543f5800100ba012402080b700ee026c1bd809f1eea05742658071002e37cc00482011f6a00340018014801b005c6f98077004612547ea8fd901860fdc749823500363e82004c077000202dc077887900b60164078804b0025001e02e8001812a000405b883d00ee00040068007001220dc3ef91a10ffd002600480bb0002491c2c7810f0f91003600080cc8013) (q (ReplayFast.packedGroup 2 0x3c2a68071001a063400280c9102200441968804800b00140408d13082e2952006c077012a003c2a680450192003400286b302ee0282005c00f016e000c00480bb01f201c403b800b0fd224744ac80c9082e0092005c067031a1c7c574886115062fa4187800b1a1d004e04a80011192002403b87c9016e) (ReplayFast.packedGroup 1 0x248043000e02ec00080f900e2002400192a110662e1c20b802500ee291a000c001002602ac004800b0002000c05d8077012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32241 : (runProg 6 (evenMask 217) (s32241,get4 s32241 0) p32241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h80 h84 h93 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s32241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4807,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5416,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5827 u45 45),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3260,Z6602,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4947 u14 14),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5504 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2430,Z6008,Z2430,Z2430⟩,⟨Z3488,Z6817,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z5197 u38 38) u102 102),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u126 Z1541 126),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2683 52),Z6212,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3712,(R Z7071 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z854 65),(R Z5313 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),Z5706,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2951 121),Z6408,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4269 u38 38) u102 102),(R Z7502 u28 28),(R (R Z4269 u38 38) u102 102),(R (R Z4269 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4836,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R Z5435 u45 45),Z1123,Z1123⟩,⟨(R u121 Z2125 121),(R (R Z5847 u48 48) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,Z6672,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4973 u14 14) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1355,Z1355⟩,⟨(R u57 Z2509 57),Z6052,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6864,Z3545,Z3545⟩⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1571,(R Z5632 u48 48),Z1571,Z1571⟩,⟨Z2827,Z6268,Z2827,Z2827⟩,⟨Z3793,(R (R Z7192 u28 28) u80 80),Z3793,Z3793⟩⟩,⟨⟨(R u84 Z902 84),(R Z5337 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1805,(R (R (R Z5732 u38 38) u48 48) u102 102),Z1805,Z1805⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6450,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4437 u45 45),Z7597,(R Z4437 u45 45),(R Z4437 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4870,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R (R Z5455 u38 38) u102 102),Z1182,Z1182⟩,⟨(R u108 Z2220 108),Z5866,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3375,Z6736,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R Z4999 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5554 u93 93),Z1389,Z1389⟩,⟨(R Z2607 u116 116),(R Z6110 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3591,Z6898,Z3591,Z3591⟩⟩,⟨⟨Z686,(R (R (R Z5261 u38 38) u48 48) u102 102),Z686,Z686⟩,⟨Z1637,Z5652,Z1637,Z1637⟩,⟨(R (R Z2872 u103 103) u117 117),(R Z6316 u80 80),(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,⟨Z3841,(R Z7254 u28 28),Z3841,Z3841⟩⟩,⟨⟨Z943,Z5360,Z943,Z943⟩,⟨(R u52 Z1837 52),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z3055 121),Z6502,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4736 u14 14),(R Z7734 u28 28),(R Z4736 u14 14),(R Z4736 u14 14)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4900 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1235,(R Z5483 u45 45),Z1235,Z1235⟩,⟨(R u108 (R Z2290 u106 106) 108),Z5974,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3428,(R Z6779 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z5034 u14 14) u45 45),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1433,(R Z5579 u93 93),Z1433,Z1433⟩,⟨Z2658,(R Z6174 u80 80),Z2658,Z2658⟩,⟨Z3642,(R Z6961 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5292 u48 48),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u65 Z1695 65),(R Z5688 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2924,Z6360,Z2924,Z2924⟩,⟨Z3885,(R Z7404 u80 80),Z3885,Z3885⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5392 u45 45),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5808,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u126 Z3199 126),(R Z6542 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4775,Z7798,Z4775,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4811,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1077,Z1077⟩,⟨Z2073,(R (R Z5832 u45 45) u117 117),Z2073,Z2073⟩,⟨(R u126 Z3293 126),Z6618,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4951 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1316,Z5508,Z1316,Z1316⟩,⟨(R u79 Z2437 79),Z6020,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3498,(R Z6839 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z546,(R Z5208 u93 93),Z546,Z546⟩,⟨(R u126 Z1546 126),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6224,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3718,(R Z7077 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z873,Z5318,Z873,Z873⟩,⟨Z1770,(R (R Z5720 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u121 Z2955 121),Z6416,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4319,Z7532,Z4319,Z4319⟩⟩⟩,⟨⟨⟨Z35,Z4843,Z35,Z35⟩,⟨Z1127,(R Z5439 u117 117),Z1127,Z1127⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5854,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3333,Z6708,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4980 u14 14) u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5529 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2525 57),Z6060,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3550,Z6885,Z3550,Z3550⟩⟩,⟨⟨(R u108 Z592 108),(R Z5239 u45 45),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1579 u15 15),Z5640,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2831,Z6292,Z2831,Z2831⟩,⟨Z3800,(R Z7201 u80 80),Z3800,Z3800⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5341 u38 38) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R (R Z5736 u38 38) u48 48) u102 102),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u57 Z3021 57),Z6462,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4491,(R Z7643 u28 28),Z4491,Z4491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4879 u45 45) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,(R (R Z5459 u38 38) u102 102),Z1197,Z1197⟩,⟨(R u108 Z2225 108),(R Z5870 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3382,Z6742,Z3382,Z3382⟩⟩,⟨⟨(R u42 Z456 42),(R (R (R Z5006 u14 14) u38 38) u102 102),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1393,(R (R Z5561 u45 45) u93 93),Z1393,Z1393⟩,⟨(R Z2612 u116 116),Z6120,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3608,Z6905,Z3608,Z3608⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5266 u38 38) u102 102),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1655 u80 80),(R (R Z5657 u38 38) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z6324 u80 80),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3860,Z7260,Z3860,Z3860⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5365 u38 38) u45 45) u102 102),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 Z1849 108),(R (R Z5789 u45 45) u48 48),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z3059 121),Z6510,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4740 u14 14) u38 38) u102 102),(R Z7740 u28 28),(R (R (R Z4740 u14 14) u38 38) u102 102),(R (R (R Z4740 u14 14) u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u57 Z1245 57),(R Z5488 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,Z5984,Z2336,Z2336⟩,⟨Z3437,(R (R Z6783 u28 28) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z497,(R (R Z5040 u14 14) u48 48),Z497,Z497⟩,⟨(R u84 Z1437 84),(R (R Z5583 u93 93) u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2663 u116 116),Z6182,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3649,(R Z6994 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),Z5300,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5694 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2928,Z6368,Z2928,Z2928⟩,⟨(R (R Z4007 u38 38) u102 102),(R Z7425 u80 80),(R (R Z4007 u38 38) u102 102),(R (R Z4007 u38 38) u102 102)⟩⟩,⟨⟨Z1023,(R Z5398 u48 48),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5813 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R Z6552 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4815 u38 38) u93 93) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5425 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z5836 u45 45),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3303 126),Z6634,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4960 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1328,(R (R Z5513 u45 45) u93 93),Z1328,Z1328⟩,⟨(R u79 Z2446 79),Z6032,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3505,(R Z6847 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z557,Z5213,Z557,Z557⟩,⟨Z1555,Z5619,Z1555,Z1555⟩,⟨(R (R Z2741 u54 54) u61 61),Z6240,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3754,(R Z7129 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z886 u20 20),Z5325,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1787,(R (R Z5724 u38 38) u102 102),Z1787,Z1787⟩,⟨(R u121 Z2959 121),Z6424,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4371 u93 93),(R Z7578 u28 28),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R Z5446 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R Z5858 u117 117),Z2189,Z2189⟩,⟨Z3351,Z6719,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z401 1),(R Z4986 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1370,(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),Z1370,Z1370⟩,⟨(R u121 Z2547 121),Z6070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6889,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),Z5246,(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u79 Z1598 79),Z5644,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2837,(R Z6300 u80 80),Z2837,Z2837⟩,⟨Z3806,Z7206,Z3806,Z3806⟩⟩,⟨⟨Z915,Z5349,Z915,Z915⟩,⟨(R u52 Z1821 52),(R (R Z5740 u38 38) u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z3031 57),Z6476,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4649 u48 48),(R Z7649 u28 28),(R Z4649 u48 48),(R Z4649 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4890 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1206,(R (R Z5463 u38 38) u102 102),Z1206,Z1206⟩,⟨(R u108 Z2275 108),Z5956,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3388,Z6751,Z3388,Z3388⟩⟩,⟨⟨Z477,(R (R (R Z5010 u14 14) u38 38) u102 102),Z477,Z477⟩,⟨Z1424,(R (R Z5569 u48 48) u93 93),Z1424,Z1424⟩,⟨(R u52 Z2623 52),Z6134,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3614,Z6926,Z3614,Z3614⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5280,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1659,(R (R Z5661 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u52 Z2885 52),(R Z6332 u80 80),(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨Z3866,(R Z7293 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z1001 84),(R (R (R Z5369 u38 38) u102 102) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1857,(R Z5793 u45 45),Z1857,Z1857⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6522,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R Z4745 u14 14),(R Z7749 u28 28),(R Z4745 u14 14),(R Z4745 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4937 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5495 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2346 u110 110),(R Z5992 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3446,(R Z6787 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z515 u15 15),(R Z5046 u14 14),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1458,Z5589,Z1458,Z1458⟩,⟨(R u52 Z2668 52),Z6190,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3665,Z7042,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z827 1),Z5304,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u42 Z1726 42),(R Z5698 u117 117),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u57 Z2940 57),Z6376,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4059 u14 14),(R (R Z7446 u28 28) u80 80),(R Z4059 u14 14),(R Z4059 u14 14)⟩⟩,⟨⟨Z1034,Z5406,Z1034,Z1034⟩,⟨(R u7 Z1990 7),(R (R Z5818 u45 45) u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3211,Z6570,Z3211,Z3211⟩,(R Z4795 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4824 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z5430 u93 93),Z1108,Z1108⟩,⟨(R u57 Z2097 57),(R Z5842 u48 48),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3317,Z6652,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4966 u14 14) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1338,(R (R Z5517 u93 93) u117 117),Z1338,Z1338⟩,⟨Z2488,(R Z6042 u80 80),Z2488,Z2488⟩,⟨Z3522,Z6855,Z3522,Z3522⟩⟩,⟨⟨Z575,(R Z5218 u117 117),Z575,Z575⟩,⟨Z1562,(R Z5627 u45 45),Z1562,Z1562⟩,⟨(R u126 Z2816 126),(R Z6256 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3776,Z7160,Z3776,Z3776⟩⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5329 u38 38) u93 93) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1791,(R (R (R (R Z5728 u38 38) u45 45) u102 102) u117 117),Z1791,Z1791⟩,⟨(R u121 Z2963 121),Z6438,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4397 u93 93),(R Z7591 u28 28),(R Z4397 u93 93),(R Z4397 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4856 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),(R Z5450 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2212 u44 44),Z5862,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3357,Z6725,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R Z4993 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1377,Z1377⟩,⟨(R u52 Z2564 52),Z6082,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3574,Z6893,Z3574,Z3574⟩⟩,⟨⟨Z632,Z5256,Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5648 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2843,(R Z6308 u80 80),Z2843,Z2843⟩,⟨Z3830,(R Z7238 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R Z938 u20 20),(R Z5355 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1828 52),(R (R Z5744 u38 38) u102 102),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z3045 121),(R Z6494 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4697,(R Z7688 u28 28),Z4697,Z4697⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1221 84),Z5479,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2285 108),Z5964,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3422,Z6756,Z3422,Z3422⟩⟩,⟨⟨Z487,(R Z5026 u14 14),Z487,Z487⟩,⟨(R u84 Z1428 84),(R Z5575 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2651,Z6150,Z2651,Z2651⟩,⟨Z3620,(R Z6939 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5284,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u1 Z1677 1),(R (R Z5680 u45 45) u48 48),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2912,Z6352,Z2912,Z2912⟩,⟨Z3881,(R Z7361 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u84 Z1008 84),Z5384,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,Z5802,Z1871,Z1871⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6534 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4749 u14 14),Z7773,(R Z4749 u14 14),(R Z4749 u14 14)⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z4941 u14 14) u38 38) u102 102),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u121 Z1277 121),(R Z5499 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),Z6000,(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3470,Z6799,Z3470,Z3470⟩⟩,⟨⟨Z522,(R Z5054 u14 14),Z522,Z522⟩,⟨(R (R Z1470 u30 30) u61 61),Z5593,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u52 Z2674 52),Z6200,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3691,Z7048,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z847 65),(R Z5308 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z5702 u117 117),Z1754,Z1754⟩,⟨(R u57 Z2947 57),Z6398,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4205,(R Z7468 u80 80),Z4205,Z4205⟩⟩,⟨⟨Z1047,Z5411,Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z5823 u45 45),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6582,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4799 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4808,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5417,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z2053 u38 38),(R (R Z5828 u45 45) u117 117),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3261,Z6606,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4948 u14 14) u117 117),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5505 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u79 Z2431 79),Z6010,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3489,Z6818,Z3489,Z3489⟩⟩,⟨⟨Z535,Z5199,Z535,Z535⟩,⟨(R u126 Z1542 126),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6214,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,⟨Z3713,(R (R Z7072 u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z856 65),Z5314,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5707,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u121 Z2952 121),(R Z6410 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4271 u38 38) u102 102),(R Z7512 u28 28),(R (R Z4271 u38 38) u102 102),(R (R Z4271 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R Z5436 u48 48),Z1124,Z1124⟩,⟨(R u121 Z2126 121),(R Z5850 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z6680,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4974 u14 14) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R (R Z5525 u48 48) u93 93),Z1358,Z1358⟩,⟨(R u57 Z2512 57),Z6054,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z6868,Z3546,Z3546⟩⟩,⟨⟨Z586,(R (R Z5231 u93 93) u117 117),Z586,Z586⟩,⟨(R Z1574 u15 15),(R Z5635 u48 48),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2828,Z6272,Z2828,Z2828⟩,⟨Z3794,(R Z7193 u80 80),Z3794,Z3794⟩⟩,⟨⟨(R u84 Z903 84),(R Z5338 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R (R Z5733 u38 38) u48 48) u102 102),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z3018,Z6452,Z3018,Z3018⟩,⟨Z4457,Z7612,Z4457,Z4457⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1184,Z1184⟩,⟨(R u108 Z2221 108),Z5867,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3376,Z6737,Z3376,Z3376⟩⟩,⟨⟨Z436,(R Z5001 u14 14),Z436,Z436⟩,⟨Z1390,(R Z5558 u93 93),Z1390,Z1390⟩,⟨(R Z2608 u116 116),(R Z6112 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3593,Z6900,Z3593,Z3593⟩⟩,⟨⟨Z695,(R (R Z5262 u38 38) u102 102),Z695,Z695⟩,⟨Z1641,(R (R Z5654 u38 38) u102 102),Z1641,Z1641⟩,⟨(R (R Z2873 u87 87) u117 117),(R Z6318 u80 80),(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨Z3854,(R Z7256 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u84 Z945 84),Z5361,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1845,(R (R Z5750 u38 38) u102 102),Z1845,Z1845⟩,⟨(R u121 Z3056 121),Z6504,(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨(R (R Z4737 u14 14) u93 93),(R Z7735 u28 28),(R (R Z4737 u14 14) u93 93),(R (R Z4737 u14 14) u93 93)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4901,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1239 57),(R (R Z5484 u45 45) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5976,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3430,(R Z6780 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z5035 u14 14) u45 45),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u84 Z1434 84),(R Z5580 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2660 u116 116),(R Z6176 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3644,(R Z6972 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R Z5295 u48 48),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨(R u65 Z1698 65),(R Z5690 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2925 u116 116),(R Z6362 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨Z3886,(R (R Z7413 u28 28) u80 80),Z3886,Z3886⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5393 u45 45) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z5809,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 Z3200 126),(R Z6544 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨Z4779,Z7822,Z4779,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4812,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,(R Z5422 u93 93),Z1079,Z1079⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z5833 u45 45) u117 117),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 Z3294 126),Z6620,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4952 u14 14) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1317,(R Z5509 u93 93),Z1317,Z1317⟩,⟨Z2439,Z6026,Z2439,Z2439⟩,⟨Z3500,(R Z6840 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z547,Z5209,Z547,Z547⟩,⟨(R Z1547 u93 93),(R (R Z5605 u38 38) u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2735,Z6230,Z2735,Z2735⟩,⟨Z3719,Z7088,Z3719,Z3719⟩⟩,⟨⟨Z881,Z5321,Z881,Z881⟩,⟨Z1771,(R (R (R Z5721 u38 38) u102 102) u117 117),Z1771,Z1771⟩,⟨(R u121 Z2956 121),Z6418,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4327 u38 38) u102 102),Z7534,(R (R Z4327 u38 38) u102 102),(R (R Z4327 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4846,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z5441,Z1128,Z1128⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5855,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3337,Z6713,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4983 u14 14) u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5530 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),(R Z6062 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z6886 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z593 u80 80),Z5241,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u79 Z1585 79),Z5641,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2832,(R Z6294 u80 80),Z2832,Z2832⟩,⟨Z3801,Z7203,Z3801,Z3801⟩⟩,⟨⟨Z908,Z5346,Z908,Z908⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R (R Z5737 u38 38) u48 48) u102 102),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z3022 57),Z6468,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4533 u38 38) u102 102),(R Z7644 u28 28),(R (R Z4533 u38 38) u102 102),(R (R Z4533 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4882 u45 45),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1202,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1202,Z1202⟩,⟨Z2241,(R Z5871 u117 117),Z2241,Z2241⟩,⟨Z3384,Z6743,Z3384,Z3384⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5007 u14 14) u38 38) u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1421,(R (R (R Z5562 u45 45) u93 93) u117 117),Z1421,Z1421⟩,⟨Z2613,Z6126,Z2613,Z2613⟩,⟨Z3609,Z6906,Z3609,Z3609⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5267 u38 38) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1656 u80 80),(R (R Z5658 u38 38) u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R Z6326 u80 80),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3861,Z7272,Z3861,Z3861⟩⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5366 u38 38) u48 48) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1851,(R Z5790 u45 45),Z1851,Z1851⟩,⟨(R u121 Z3060 121),Z6512,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4742 u14 14),(R Z7741 u28 28),(R Z4742 u14 14),(R Z4742 u14 14)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z4929 u14 14) u45 45),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u57 Z1248 57),(R Z5489 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u110 110),Z5986,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3441,(R Z6784 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z503,(R Z5042 u14 14),Z503,Z503⟩,⟨(R u84 Z1438 84),(R Z5584 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2664 u116 116),Z6184,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3651,(R Z7000 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),Z5301,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5695,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2929 u116 116),Z6370,(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨Z4041,(R Z7435 u80 80),Z4041,Z4041⟩⟩,⟨⟨Z1025,(R Z5400 u48 48),Z1025,Z1025⟩,⟨(R u7 Z1984 7),Z5814,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),(R Z6560 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4788 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4820 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5426 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5838 u48 48),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3304 126),Z6636,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4961 u14 14),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1331,(R (R Z5514 u48 48) u93 93),Z1331,Z1331⟩,⟨(R Z2448 u103 103),Z6034,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3517,Z6848,Z3517,Z3517⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5214 u45 45),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1557,Z5624,Z1557,Z1557⟩,⟨(R (R Z2744 u54 54) u61 61),Z6244,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3756,(R Z7130 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z887 u20 20),Z5326,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),Z1788,Z1788⟩,⟨(R u121 Z2960 121),Z6428,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4373 u93 93),(R Z7588 u28 28),(R Z4373 u93 93),(R Z4373 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4853 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z5447 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,(R Z5859 u117 117),Z2202,Z2202⟩,⟨Z3352,Z6720,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z405 1),(R Z4989 u14 14),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1372,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1372,Z1372⟩,⟨(R u121 Z2548 121),Z6074,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z6890,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u45 45),(R (R Z5247 u38 38) u102 102),(R (R (R Z623 u14 14) u15 15) u45 45),(R (R (R Z623 u14 14) u15 15) u45 45)⟩,⟨(R (R Z1601 u87 87) u93 93),Z5645,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2839,(R Z6302 u80 80),Z2839,Z2839⟩,⟨Z3823,(R Z7217 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z917,Z5350,Z917,Z917⟩,⟨Z1822,(R (R Z5741 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u57 Z3032 57),Z6484,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4651 u48 48),(R Z7651 u28 28),(R Z4651 u48 48),(R Z4651 u48 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4891,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1207 u20 20),(R Z5473 u45 45),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2276 108),Z5958,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3390,Z6753,Z3390,Z3390⟩⟩,⟨⟨Z478,(R (R (R Z5011 u14 14) u38 38) u102 102),Z478,Z478⟩,⟨(R u84 Z1425 84),(R Z5572 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2626,Z6136,Z2626,Z2626⟩,⟨Z3615,(R Z6932 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5281 u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u1 Z1663 1),(R (R Z5662 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2888,(R Z6340 u80 80),Z2888,Z2888⟩,⟨Z3868,(R Z7296 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z5370 u38 38) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1859 108),(R Z5795 u45 45),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u108 Z3103 108),Z6524,(R u108 Z3103 108),(R u108 Z3103 108)⟩,⟨(R Z4746 u14 14),(R Z7753 u28 28),(R Z4746 u14 14),(R Z4746 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4938 u14 14) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),Z5496,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,Z5994,Z2347,Z2347⟩,⟨Z3447,(R Z6788 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z516 u15 15),(R Z5048 u14 14),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1461,(R Z5590 u45 45),Z1461,Z1461⟩,⟨(R u52 Z2669 52),Z6192,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3670,(R Z7043 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),Z5305,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1732 42),Z5699,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u57 Z2941 57),Z6380,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4097 u14 14),(R (R Z7452 u28 28) u80 80),(R Z4097 u14 14),(R Z4097 u14 14)⟩⟩,⟨⟨Z1038,Z5407,Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R (R (R Z5819 u45 45) u48 48) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,Z6572,Z3231,Z3231⟩,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4825 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z5431,Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z5844 u48 48),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z6654,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4967 u14 14) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1339,(R Z5518 u93 93),Z1339,Z1339⟩,⟨(R u108 Z2497 108),(R Z6044 u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3524,Z6856,Z3524,Z3524⟩⟩,⟨⟨(R u108 Z576 108),Z5220,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1564,(R (R Z5628 u45 45) u117 117),Z1564,Z1564⟩,⟨(R (R Z2821 u102 102) u117 117),Z6260,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3780,Z7162,Z3780,Z3780⟩⟩,⟨⟨(R u84 Z894 84),(R Z5334 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1793,(R (R (R Z5729 u38 38) u45 45) u102 102),Z1793,Z1793⟩,⟨(R u121 Z2964 121),Z6440,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4399 u93 93),(R Z7592 u28 28),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4857 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),Z5451,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u44 44),(R Z5863 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3359,Z6731,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4995 u14 14) u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R (R (R Z5541 u38 38) u93 93) u102 102),Z1379,Z1379⟩,⟨(R u52 Z2576 52),Z6100,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3575,Z6894,Z3575,Z3575⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5257,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5649 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2848,(R (R Z6310 u28 28) u80 80),Z2848,Z2848⟩,⟨Z3833,(R Z7248 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z940 u20 20),(R Z5356 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1830 52),(R (R Z5745 u38 38) u102 102),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z3046 121),(R Z6496 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4721,(R Z7690 u28 28),Z4721,Z4721⟩⟩⟩,⟨⟨⟨Z141,Z4896,Z141,Z141⟩,⟨Z1223,Z5480,Z1223,Z1223⟩,⟨(R u108 Z2286 108),Z5968,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3424,Z6757,Z3424,Z3424⟩⟩,⟨⟨(R Z488 u106 106),(R Z5028 u14 14),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u84 Z1429 84),(R Z5576 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2655,Z6158,Z2655,Z2655⟩,⟨Z3632,(R Z6940 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5287 u45 45),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u65 Z1689 65),(R Z5682 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2913,Z6354,Z2913,Z2913⟩,⟨Z3882,(R Z7399 u80 80),Z3882,Z3882⟩⟩,⟨⟨(R u84 Z1010 84),Z5387,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1893 u38 38) u45 45),Z5804,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4750 u14 14),Z7775,(R Z4750 u14 14),(R Z4750 u14 14)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4944 u14 14) u45 45),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1282 u93 93),Z5500,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),Z6002,(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,⟨Z3471,(R Z6808 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u79 Z525 79),(R Z5055 u14 14),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5595,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u52 Z2677 52),Z6202,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3692,(R Z7068 u80 80),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z849 65),(R Z5309 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5703 u117 117),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6400,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4209 u38 38) u102 102),(R Z7471 u80 80),(R (R Z4209 u38 38) u102 102),(R (R Z4209 u38 38) u102 102)⟩⟩,⟨⟨Z1049,(R Z5413 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R (R Z5824 u45 45) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3257,Z6584,Z3257,Z3257⟩,Z4800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4809 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5418 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5829 u45 45),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u126 Z3291 126),Z6608,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4949 u14 14),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5506,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2433,Z6012,Z2433,Z2433⟩,⟨Z3491,Z6820,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z538 79),Z5202,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u126 Z1544 126),(R (R Z5602 u38 38) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6216,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3715,(R Z7074 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z859,Z5315,Z859,Z859⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5717 u38 38) u45 45) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u121 Z2953 121),(R Z6412 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4289,(R Z7522 u28 28),Z4289,Z4289⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4838 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,Z5437,Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R Z5851 u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z6686,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4977 u14 14) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,(R Z5526 u93 93),Z1361,Z1361⟩,⟨(R u57 Z2518 57),Z6056,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6871,Z3547,Z3547⟩⟩,⟨⟨(R u108 Z587 108),(R Z5234 u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1577 u15 15),Z5638,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2829,Z6276,Z2829,Z2829⟩,⟨Z3795,(R Z7194 u80 80),Z3795,Z3795⟩⟩,⟨⟨(R u84 Z904 84),(R Z5339 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R (R (R Z5734 u38 38) u48 48) u102 102) u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z3019 57),(R Z6456 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4465,Z7622,Z4465,Z4465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4877 u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1191,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1191,Z1191⟩,⟨(R u108 Z2222 108),Z5868,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3378,(R Z6738 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z440,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z440,Z440⟩,⟨Z1391,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1391,Z1391⟩,⟨(R Z2610 u116 116),Z6114,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3594,(R Z6902 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5263 u38 38) u102 102),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1653 u80 80),(R (R (R Z5655 u38 38) u45 45) u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z6320 u80 80),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z3858,Z7257,Z3858,Z3858⟩⟩,⟨⟨(R u84 Z947 84),Z5362,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z1846 108),(R (R Z5751 u38 38) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z3057 121),Z6506,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4738 u14 14),(R Z7736 u28 28),(R Z4738 u14 14),(R Z4738 u14 14)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4903,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1242 57),(R Z5485 u45 45),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R Z2292 u106 106) 108),Z5978,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3433,(R Z6781 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z493,(R (R Z5036 u14 14) u48 48),Z493,Z493⟩,⟨(R u84 Z1435 84),(R (R Z5581 u93 93) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2661 u116 116),Z6178,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3645,(R Z6982 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z5298,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R u65 Z1700 65),(R Z5692 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2926 u116 116),(R Z6364 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨Z4003,(R Z7416 u80 80),Z4003,Z4003⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5396 u45 45),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5810,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 Z3201 126),(R Z6548 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4813 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R (R Z5423 u45 45) u93 93),Z1082,Z1082⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5834 u45 45) u117 117),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3301 126),Z6628,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4954 u14 14),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1322,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1322,Z1322⟩,⟨(R u79 Z2440 79),Z6028,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3501,(R Z6841 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z548,Z5210,Z548,Z548⟩,⟨Z1553,(R (R Z5606 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2738,Z6232,Z2738,Z2738⟩,⟨Z3722,(R Z7097 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z882,(R Z5323 u117 117),Z882,Z882⟩,⟨Z1773,(R (R Z5722 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u121 Z2957 121),Z6420,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4345,Z7538,Z4345,Z4345⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),Z5442,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z5856,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3339,(R Z6716 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4984 u14 14) u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),(R Z5531 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),(R Z6064 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6887,Z3564,Z3564⟩⟩,⟨⟨Z599,(R Z5243 u117 117),Z599,Z599⟩,⟨Z1586,Z5642,Z1586,Z1586⟩,⟨Z2833,(R Z6296 u80 80),Z2833,Z2833⟩,⟨Z3803,Z7204,Z3803,Z3803⟩⟩,⟨⟨Z909,Z5347,Z909,Z909⟩,⟨Z1818,(R (R Z5738 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u57 Z3029 57),Z6472,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4535 u38 38) u102 102),(R Z7645 u28 28),(R (R Z4535 u38 38) u102 102),(R (R Z4535 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4886 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1203 u20 20),(R (R Z5461 u38 38) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2273 108),Z5872,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3385,Z6745,Z3385,Z3385⟩⟩,⟨⟨Z469,(R (R (R (R Z5008 u14 14) u38 38) u102 102) u117 117),Z469,Z469⟩,⟨(R u84 Z1422 84),(R (R Z5565 u45 45) u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u52 Z2619 52),(R Z6130 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3610,(R Z6907 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5277 u45 45),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1657 u80 80),(R (R (R Z5659 u38 38) u102 102) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2878,(R Z6328 u80 80),Z2878,Z2878⟩,⟨Z3863,Z7275,Z3863,Z3863⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z5367 u38 38) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1853 108),(R Z5791 u45 45),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3069,Z6514,Z3069,Z3069⟩,⟨(R (R Z4743 u14 14) u45 45),(R Z7743 u28 28),(R (R Z4743 u14 14) u45 45),(R (R Z4743 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4932 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1253 57),(R Z5491 u48 48),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2344 u110 110),Z5988,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3443,(R Z6785 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z509,(R Z5044 u14 14),Z509,Z509⟩,⟨(R u84 Z1440 84),(R Z5586 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2665,Z6186,Z2665,Z2665⟩,⟨Z3661,Z7001,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),Z5302,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5696,Z1706,Z1706⟩,⟨(R Z2930 u116 116),Z6372,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨Z4043,(R (R Z7444 u28 28) u80 80),Z4043,Z4043⟩⟩,⟨⟨Z1027,Z5403,Z1027,Z1027⟩,⟨(R u7 Z1986 7),Z5815,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),(R Z6566 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4822 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R (R Z5427 u93 93) u117 117),Z1103,Z1103⟩,⟨Z2083,(R (R Z5839 u48 48) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3305 126),Z6644,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4963 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1336,(R Z5515 u93 93),Z1336,Z1336⟩,⟨(R u108 Z2485 108),Z6036,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,Z6849,Z3519,Z3519⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5216,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1558,(R (R Z5625 u45 45) u48 48),Z1558,Z1558⟩,⟨(R u126 Z2809 126),Z6248,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3757,Z7137,Z3757,Z3757⟩⟩,⟨⟨(R Z890 u20 20),(R Z5327 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1789,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1789,Z1789⟩,⟨(R u121 Z2961 121),Z6430,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7589 u28 28),(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4854 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),Z5448,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z5860,Z2207,Z2207⟩,⟨Z3353,Z6722,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R Z4990 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1373,Z1373⟩,⟨(R Z2556 u117 117),Z6076,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,(R Z6891 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z5253,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1606,Z5646,Z1606,Z1606⟩,⟨Z2840,(R Z6304 u80 80),Z2840,Z2840⟩,⟨Z3824,Z7227,Z3824,Z3824⟩⟩,⟨⟨Z932,Z5351,Z932,Z932⟩,⟨(R u52 Z1824 52),(R (R Z5742 u38 38) u102 102),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z3033 57),Z6490,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4681,Z7652,Z4681,Z4681⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4892,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1208 u20 20),(R Z5477 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2277 108),Z5960,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3412,(R Z6754 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z480,(R (R Z5021 u14 14) u45 45),Z480,Z480⟩,⟨Z1426,(R (R Z5573 u93 93) u117 117),Z1426,Z1426⟩,⟨Z2629,Z6138,Z2629,Z2629⟩,⟨Z3616,(R Z6934 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5282,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1666 1),Z5677,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2897 52),(R Z6346 u80 80),(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨Z3875,(R Z7322 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z5371 u38 38) u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 Z1862 108),(R Z5799 u48 48),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u108 Z3107 108),Z6530,(R u108 Z3107 108),(R u108 Z3107 108)⟩,⟨(R (R Z4747 u14 14) u117 117),Z7769,(R (R Z4747 u14 14) u117 117),(R (R Z4747 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨Z247,(R Z4939 u14 14),Z247,Z247⟩,⟨(R u121 Z1271 121),Z5497,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z5996,Z2401,Z2401⟩,⟨Z3449,Z6794,Z3449,Z3449⟩⟩,⟨⟨(R Z518 u15 15),(R Z5049 u14 14),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1464,(R Z5591 u48 48),Z1464,Z1464⟩,⟨(R u52 Z2671 52),(R Z6194 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3689,Z7044,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),Z5306,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u38 38),Z5700,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2945 57),Z6382,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4099 u14 14),(R Z7453 u80 80),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩,⟨⟨Z1044,Z5409,Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R (R Z5820 u45 45) u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6576,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4827 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,(R (R Z5432 u38 38) u102 102),Z1118,Z1118⟩,⟨(R u121 Z2121 121),(R Z5845 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,Z6656,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1340,(R Z5519 u93 93),Z1340,Z1340⟩,⟨(R (R Z2504 u80 80) u110 110),Z6046,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3528,Z6858,Z3528,Z3528⟩⟩,⟨⟨Z580,Z5221,Z580,Z580⟩,⟨Z1566,(R Z5629 u45 45),Z1566,Z1566⟩,⟨Z2825,Z6262,Z2825,Z2825⟩,⟨Z3782,(R Z7188 u80 80),Z3782,Z3782⟩⟩,⟨⟨Z897,(R Z5335 u93 93),Z897,Z897⟩,⟨Z1794,(R (R (R Z5730 u38 38) u45 45) u102 102),Z1794,Z1794⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6446,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4405 u93 93) u117 117),(R Z7594 u28 28),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4858 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),Z5452,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2216 108),(R Z5864 u117 117),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3372,Z6734,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R Z4996 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z5552 u48 48) u93 93),Z1384,Z1384⟩,⟨(R (R Z2585 u54 54) u58 58),Z6102,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3579,Z6895,Z3579,Z3579⟩⟩,⟨⟨Z683,(R (R Z5259 u38 38) u102 102),Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5650,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2850,(R (R Z6312 u28 28) u80 80),Z2850,Z2850⟩,⟨Z3835,(R Z7249 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R Z941 u20 20),Z5357,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,(R (R Z5746 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u121 Z3047 121),Z6498,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4734 u14 14),Z7704,(R Z4734 u14 14),(R Z4734 u14 14)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4898 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1226 84),(R (R Z5481 u45 45) u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2287 108),(R Z5970 u80 80),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3425,Z6758,Z3425,Z3425⟩⟩,⟨⟨(R Z489 u106 106),(R (R (R Z5029 u14 14) u45 45) u48 48),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u84 Z1431 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2656,Z6166,Z2656,Z2656⟩,⟨Z3633,(R Z6943 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z775,(R (R Z5288 u45 45) u117 117),Z775,Z775⟩,⟨(R u65 Z1692 65),(R Z5686 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2914,Z6356,Z2914,Z2914⟩,⟨Z3883,(R Z7400 u80 80),Z3883,Z3883⟩⟩,⟨⟨(R u84 Z1013 84),Z5388,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1894 u38 38),Z5806,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z3195 126),(R Z6538 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4772,Z7777,Z4772,Z4772⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4945 u14 14) u48 48),Z290,Z290⟩,⟨Z1288,Z5501,Z1288,Z1288⟩,⟨(R (R Z2427 u15 15) u45 45),Z6004,(R (R Z2427 u15 15) u45 45),(R (R Z2427 u15 15) u45 45)⟩,⟨Z3472,Z6809,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z526 79),(R Z5056 u14 14),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5597,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u52 Z2678 52),Z6204,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3696,(R Z7069 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z851 65),Z5310,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5704 u117 117),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u121 Z2949 121),Z6404,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4211 u38 38) u102 102),(R Z7491 u28 28),(R (R Z4211 u38 38) u102 102),(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5414 u117 117),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2030,(R Z5825 u45 45),Z2030,Z2030⟩,⟨Z3258,Z6592,Z3258,Z3258⟩,Z4801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4810,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z5419 u93 93),Z1076,Z1076⟩,⟨(R Z2055 u48 48),(R Z5831 u45 45),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3292 126),Z6610,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4950 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5507,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u79 Z2434 79),Z6018,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3496,Z6822,Z3496,Z3496⟩⟩,⟨⟨(R Z543 u67 67),Z5206,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u126 Z1545 126),(R (R Z5603 u38 38) u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6222,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3716,(R Z7075 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z864,(R (R Z5316 u38 38) u102 102),Z864,Z864⟩,⟨Z1765,(R (R Z5719 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u121 Z2954 121),Z6414,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4291,Z7531,Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4841 u45 45),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1126,Z5438,Z1126,Z1126⟩,⟨(R Z2131 u106 106),(R Z5853 u117 117),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3326,Z6688,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4978 u14 14) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),(R Z5527 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2524 57),Z6058,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3548,Z6884,Z3548,Z3548⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z5236 u38 38) u102 102),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1578 u15 15),(R Z5639 u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2830,Z6284,Z2830,Z2830⟩,⟨Z3799,(R Z7195 u80 80),Z3799,Z3799⟩⟩,⟨⟨(R u84 Z905 84),Z5340,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1815 u67 67),(R (R (R Z5735 u38 38) u48 48) u102 102),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z3020 57),Z6460,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4467,(R Z7633 u28 28),Z4467,Z4467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4878 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1196,(R (R Z5458 u38 38) u102 102),Z1196,Z1196⟩,⟨(R u108 Z2224 108),(R Z5869 u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3380,Z6741,Z3380,Z3380⟩⟩,⟨⟨(R u42 Z450 42),(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1392,(R (R Z5560 u45 45) u93 93),Z1392,Z1392⟩,⟨Z2611,Z6118,Z2611,Z2611⟩,⟨Z3596,Z6903,Z3596,Z3596⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5265 u38 38) u102 102),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1654,(R (R (R Z5656 u38 38) u48 48) u102 102),Z1654,Z1654⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),(R Z6322 u80 80),(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,⟨Z3859,Z7258,Z3859,Z3859⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5364 u38 38) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1848,(R (R Z5752 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u121 Z3058 121),Z6508,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4739 u14 14),(R Z7738 u28 28),(R Z4739 u14 14),(R Z4739 u14 14)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4921 u14 14),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u57 Z1244 57),(R Z5487 u45 45),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R Z2294 u106 106) 108),Z5980,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3434,(R Z6782 u80 80),Z3434,Z3434⟩⟩,⟨⟨Z496,(R (R Z5037 u14 14) u48 48),Z496,Z496⟩,⟨Z1436,(R (R Z5582 u93 93) u117 117),Z1436,Z1436⟩,⟨(R Z2662 u116 116),Z6180,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3647,(R Z6992 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z811,(R Z5299 u117 117),Z811,Z811⟩,⟨(R u65 Z1701 65),Z5693,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2927 u116 116),Z6366,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R (R Z4005 u38 38) u102 102),(R Z7423 u80 80),(R (R Z4005 u38 38) u102 102),(R (R Z4005 u38 38) u102 102)⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5397 u48 48),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5812 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3203 126),(R Z6550 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4814 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R Z5424 u48 48) u93 93),Z1088,Z1088⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5835 u45 45),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3302 126),Z6632,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R Z4955 u14 14) u38 38) u102 102),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1325,(R Z5512 u93 93),Z1325,Z1325⟩,⟨(R u79 Z2443 79),Z6030,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3503,(R Z6843 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z551,(R (R Z5211 u38 38) u102 102),Z551,Z551⟩,⟨Z1554,(R (R Z5607 u38 38) u102 102),Z1554,Z1554⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6236 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3752,(R Z7128 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R Z885 u20 20),Z5324,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1782,(R (R Z5723 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u121 Z2958 121),Z6422,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4347,(R Z7568 u28 28),Z4347,Z4347⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4850 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R (R Z5443 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),(R Z5857 u117 117),(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨Z3341,Z6717,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z4985 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2542 121),Z6068,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z6888,Z3566,Z3566⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5245,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u79 Z1589 79),(R Z5643 u117 117),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2836,(R Z6298 u80 80),Z2836,Z2836⟩,⟨Z3805,(R Z7205 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z910,(R Z5348 u117 117),Z910,Z910⟩,⟨Z1819,(R (R (R Z5739 u38 38) u102 102) u117 117),Z1819,Z1819⟩,⟨(R u57 Z3030 57),Z6474,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4547 u38 38) u102 102),(R Z7647 u28 28),(R (R Z4547 u38 38) u102 102),(R (R Z4547 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4889,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1205 u20 20),(R (R Z5462 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2274 108),Z5954,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3386,Z6750,Z3386,Z3386⟩⟩,⟨⟨Z472,(R (R (R Z5009 u14 14) u38 38) u102 102),Z472,Z472⟩,⟨Z1423,(R (R Z5566 u48 48) u93 93),Z1423,Z1423⟩,⟨(R u52 Z2620 52),(R Z6132 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3613,Z6920,Z3613,Z3613⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5279,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1658 u80 80),(R (R Z5660 u38 38) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2884 52),(R Z6330 u80 80),(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨Z3864,Z7280,Z3864,Z3864⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z5368 u38 38) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1855 108),(R (R Z5792 u45 45) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z3071,Z6516,Z3071,Z3071⟩,⟨(R (R Z4744 u14 14) u48 48),(R Z7745 u28 28),(R (R Z4744 u14 14) u48 48),(R (R Z4744 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4935 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1254 57),Z5494,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2345 u110 110),(R Z5990 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3445,(R Z6786 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z514 u15 15),(R Z5045 u14 14),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1443,(R (R Z5587 u38 38) u102 102),Z1443,Z1443⟩,⟨(R u52 Z2667 52),Z6188,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3663,Z7040,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R Z5303 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,Z5697,Z1712,Z1712⟩,⟨(R u57 Z2939 57),Z6374,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4057 u14 14),(R (R Z7445 u28 28) u80 80),(R Z4057 u14 14),(R Z4057 u14 14)⟩⟩,⟨⟨Z1032,Z5405,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z5817 u45 45) u48 48),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6568 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4823 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R Z5429 u93 93),Z1105,Z1105⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5840 u48 48),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3306 126),Z6650,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4964 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1337,(R Z5516 u93 93),Z1337,Z1337⟩,⟨(R u108 Z2486 108),Z6040,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3521,Z6851,Z3521,Z3521⟩⟩,⟨⟨Z574,Z5217,Z574,Z574⟩,⟨Z1560,(R Z5626 u45 45),Z1560,Z1560⟩,⟨(R u126 Z2813 126),Z6252,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3763,Z7139,Z3763,Z3763⟩⟩,⟨⟨(R u84 Z891 84),(R Z5328 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1790,(R (R (R Z5727 u38 38) u45 45) u102 102),Z1790,Z1790⟩,⟨(R u121 Z2962 121),Z6432,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4389 u45 45) u93 93),(R Z7590 u28 28),(R (R Z4389 u45 45) u93 93),(R (R Z4389 u45 45) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4855 u38 38) u102 102) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),Z5449,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u44 44),Z5861,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3355,Z6724,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1375,Z1375⟩,⟨Z2560,Z6080,Z2560,Z2560⟩,⟨Z3572,Z6892,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z629 79),Z5255,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1614,(R Z5647 u117 117),Z1614,Z1614⟩,⟨Z2842,(R Z6306 u80 80),Z2842,Z2842⟩,⟨Z3825,(R Z7228 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z935,(R (R Z5352 u38 38) u102 102),Z935,Z935⟩,⟨Z1825,(R (R (R Z5743 u38 38) u102 102) u117 117),Z1825,Z1825⟩,⟨(R u57 Z3034 57),Z6492,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4683,Z7659,Z4683,Z4683⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4893,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1219 84),Z5478,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2278 108),Z5962,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3413,Z6755,Z3413,Z3413⟩⟩,⟨⟨Z483,(R Z5023 u14 14),Z483,Z483⟩,⟨Z1427,(R Z5574 u93 93),Z1427,Z1427⟩,⟨Z2632,Z6142,Z2632,Z2632⟩,⟨Z3619,(R Z6935 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5283,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u1 Z1672 1),Z5679,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2907,(R Z6348 u80 80),Z2907,Z2907⟩,⟨Z3880,(R Z7359 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u84 Z1007 84),(R (R Z5372 u38 38) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1867 u116 116),(R Z5801 u48 48),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z3119 u116 116),Z6532,(R Z3119 u116 116),(R Z3119 u116 116)⟩,⟨(R Z4748 u14 14),Z7771,(R Z4748 u14 14),(R Z4748 u14 14)⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4940 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1276 121),Z5498,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2418,Z5998,Z2418,Z2418⟩,⟨Z3469,Z6795,Z3469,Z3469⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z5052 u14 14) u117 117),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5592,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u52 Z2672 52),(R Z6196 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3690,Z7046,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z845 65),(R Z5307 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z5701,Z1741,Z1741⟩,⟨(R u57 Z2946 57),Z6392,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4113 u14 14),(R Z7456 u80 80),(R Z4113 u14 14),(R Z4113 u14 14)⟩⟩,⟨⟨Z1046,Z5410,Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R (R Z5822 u45 45) u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6580,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4798⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,Z5434,Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R Z5846 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z6664,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5520 u93 93),Z1341,Z1341⟩,⟨Z2507,Z6048,Z2507,Z2507⟩,⟨Z3531,Z6863,Z3531,Z3531⟩⟩,⟨⟨(R u108 Z581 108),(R Z5222 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1568,(R Z5631 u45 45),Z1568,Z1568⟩,⟨Z2826,Z6264,Z2826,Z2826⟩,⟨Z3783,(R Z7191 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5336 u93 93) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1799,(R (R (R Z5731 u38 38) u45 45) u102 102),Z1799,Z1799⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6448,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4407 u93 93) u117 117),(R Z7596 u28 28),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4868 u45 45),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z5453,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2219 108),(R Z5865 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3373,Z6735,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z4997 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z5553 u93 93),Z1388,Z1388⟩,⟨Z2596,Z6104,Z2596,Z2596⟩,⟨Z3589,Z6896,Z3589,Z3589⟩⟩,⟨⟨Z684,(R (R (R Z5260 u38 38) u45 45) u102 102),Z684,Z684⟩,⟨Z1634,Z5651,Z1634,Z1634⟩,⟨Z2856,(R Z6314 u80 80),Z2856,Z2856⟩,⟨Z3837,(R Z7250 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R Z942 u20 20),Z5358,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 Z1834 52),(R (R (R Z5747 u38 38) u102 102) u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z3048 121),Z6500,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4735 u14 14),(R Z7733 u28 28),(R Z4735 u14 14),(R Z4735 u14 14)⟩⟩⟩,⟨⟨⟨Z163,(R Z4899 u117 117),Z163,Z163⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5482 u45 45),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5972 u80 80),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3427,Z6759,Z3427,Z3427⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5031 u14 14) u45 45),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1432,(R Z5578 u93 93),Z1432,Z1432⟩,⟨Z2657,Z6172,Z2657,Z2657⟩,⟨Z3635,(R Z6949 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z5291 u45 45),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),(R Z5687 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2920,Z6358,Z2920,Z2920⟩,⟨Z3884,(R Z7402 u80 80),Z3884,Z3884⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5391 u45 45),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1897 u45 45),(R Z5807 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z3197 126),(R Z6540 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4773 u38 38) u102 102),Z7781,(R (R Z4773 u38 38) u102 102),(R (R Z4773 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4946 u14 14),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1296,Z5502,Z1296,Z1296⟩,⟨Z2428,Z6006,Z2428,Z2428⟩,⟨Z3475,Z6811,Z3475,Z3475⟩⟩,⟨⟨Z529,Z5196,Z529,Z529⟩,⟨(R u126 Z1539 126),(R (R Z5599 u38 38) u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2680 52),Z6208,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3708,(R Z7070 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),Z5312,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u102 102),Z5705,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2950 121),Z6406,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4221 u45 45),Z7492,(R Z4221 u45 45),(R Z4221 u45 45)⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5415,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2036,(R Z5826 u45 45),Z2036,Z2036⟩,⟨Z3259,Z6600,Z3259,Z3259⟩,(R (R Z4802 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32241 ok32241)
