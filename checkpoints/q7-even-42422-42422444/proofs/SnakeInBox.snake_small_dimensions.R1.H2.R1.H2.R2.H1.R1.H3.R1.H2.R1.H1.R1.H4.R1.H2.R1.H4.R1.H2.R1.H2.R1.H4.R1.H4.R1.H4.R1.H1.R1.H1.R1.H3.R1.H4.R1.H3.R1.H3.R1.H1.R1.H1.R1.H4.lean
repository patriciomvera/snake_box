import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s30514 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963870384875814966) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 9150593961442522431532) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1130485979237498892) (lf 118211393151171) (lf 118211393151171)) (node (lf 2023543) (lf 8191264187117543702566) (lf 2023543) (lf 2023543))) (node (node (lf 1155211) (lf 136348770959466) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 981884780365168694) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080987069697294480) (lf 1130500274633703462) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3260685)) (node (node (lf 1286291) (lf 125354526933016) (lf 1286291) (lf 1286291)) (node (lf 16174686383) (lf 1117010363385823290) (lf 16174686383) (lf 16174686383)) (node (lf 6510338081) (lf 91268592222216) (lf 6510338081) (lf 6510338081)) (lf 3408193)) (node (node (lf 10537361549) (lf 8412724189696705167388) (lf 10537361549) (lf 10537361549)) (node (lf 12685058205) (lf 981902373625217110) (lf 12685058205) (lf 12685058205)) (node (lf 132506789388489) (lf 1044939577221431318) (lf 132506789388489) (lf 132506789388489)) (lf 109960223064075))) (node (node (node (lf 1138823) (lf 123154631229498) (lf 1138823) (lf 1138823)) (node (lf 12148056227) (lf 8412535051706494795828) (lf 12148056227) (lf 12148056227)) (node (lf 1908937) (lf 1130493676490096662) (lf 1908937) (lf 1908937)) (node (lf 25233924214) (lf 130853695766576) (lf 25233924214) (lf 25233924214))) (node (node (lf 385041) (lf 6715389545532692463640) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 8265042165009354391606) (lf 103915460059301) (lf 103915460059301)) (node (lf 1108007568553853078) (lf 138004279935018) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162395)) (node (node (lf 84023517438318590189256710) (lf 6715425576528734748700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 868410) (lf 3557187619) (lf 3557187619)) (node (lf 15369789603) (lf 7453376393276635529224) (lf 15369789603) (lf 15369789603)) (lf 3244363)) (node (node (lf 6375596055) (lf 136349911810076) (lf 6375596055) (lf 6375596055)) (node (lf 105565935550638) (lf 9150593986731289870426) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906676909) (lf 111061009776666) (lf 15906676909) (lf 15906676909)) (lf 10201653272))) (node (node (node (lf 4630618117) (lf 963880280480464968) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 8412580087702768582708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663117) (lf 1130500273828397082) (lf 1663117) (lf 1663117)) (node (lf 17249018081) (lf 130855172161606) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433759) (lf 7084369463003828371480) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 119858981978166) (lf 4228259887) (lf 4228259887)) (node (lf 16711753881) (lf 1130512370872401982) (lf 16711753881) (lf 16711753881)) (lf 3326247)) (node (node (lf 1261025489527685128) (lf 8412535038512355262492) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 20669964324) (lf 117660629778496) (lf 20669964324) (lf 20669964324)) (node (lf 61029808136231) (lf 9395798028) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)) (node (node (lf 53328528793625) (lf 8412535047308448284716) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197630113) (lf 9150666047623862812768) (lf 141300197630113) (lf 141300197630113)) (node (lf 1080995317645164718) (lf 108862389141536) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 85769020735495))) (node (node (node (lf 1630343) (lf 119853881704455) (lf 1630343) (lf 1630343)) (node (lf 15637815461) (lf 8412724202890844700724) (lf 15637815461) (lf 15637815461)) (node (lf 16040714443) (lf 1130512368859136032) (lf 16040714443) (lf 16040714443)) (node (lf 3326211) (lf 8191264204709729747014) (lf 3326211) (lf 3326211))) (node (node (lf 11879456905) (lf 864774698452910104) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 131953610063926) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 138004683096174) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 85232590831888008332066826) (lf 8412580074508629049372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 1116998268758081600) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076870068535266394310) (lf 90170020102166) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539313)) (node (node (lf 106113677893777) (lf 864785693569187884) (lf 106113677893777) (lf 106113677893777)) (node (lf 124258371551427) (lf 136355548954736) (lf 124258371551427) (lf 124258371551427)) (node (lf 17248952553) (lf 122056797306916) (lf 17248952553) (lf 17248952553)) (lf 819754091852234763)))) (node (node (node (node (lf 548871) (lf 1026920777309929483) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1130494775330652172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798679) (lf 111062083518506) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 16644137080) (lf 1155085) (lf 1155085)) (node (lf 95669055742090) (lf 100062672142390) (lf 95669055742090) (lf 95669055742090)) (node (lf 12470404365078690807826) (lf 1130512369261789222) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3211535)) (node (node (lf 12147957893) (lf 136349643374616) (lf 12147957893) (lf 12147957893)) (node (lf 16174686381) (lf 1080983764853276730) (lf 16174686381) (lf 16174686381)) (node (lf 15101321377) (lf 8781415865796572561416) (lf 15101321377) (lf 15101321377)) (lf 3547567)) (node (node (lf 103914654638221) (lf 9150593952646429409308) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244535) (lf 8486529212276024311894) (lf 35738356244535) (lf 35738356244535)) (node (lf 16712081641) (lf 8191264178321450680342) (lf 16712081641) (lf 16712081641)) (lf 810731504870522904))) (node (node (node (lf 1204363) (lf 1105978) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 864790088797077556) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 16845553686) (lf 1663051) (lf 1663051)) (node (lf 16712130793) (lf 111063425695806) (lf 16712130793) (lf 16712130793))) (node (node (lf 81605370723245044590002182) (lf 9150359763266782461976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 109963377180726) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761433) (lf 1130512369932877872) (lf 1761433) (lf 1761433)) (lf 3293467)) (node (node (lf 100615985488019) (lf 8264952078723155656732) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405331) (lf 7896107289032050409536) (lf 3691405331) (lf 3691405331)) (node (lf 1876069) (lf 7305586270103599759372) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 12819112095) (lf 7379508371979579588652) (lf 12819112095) (lf 12819112095)) (node (lf 105015575691422) (lf 1035947768177016922) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129856929871) (lf 8191210137324945391642) (lf 62129856929871) (lf 62129856929871)) (lf 819740903148535836))) (node (node (node (lf 11074084997) (lf 13422878792) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 105565196386356) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 1130512368456482842) (lf 5302214727) (lf 5302214727)) (node (lf 17248821441) (lf 15571075166) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187857) (lf 819738702179123224) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8855446061760190873654) (lf 7449468971) (lf 7449468971)) (node (lf 6107586587) (lf 1130534361105285182) (lf 6107586587) (lf 6107586587)) (lf 3260715)) (node (node (lf 1253527) (lf 100066027552796) (lf 1253527) (lf 1253527)) (node (lf 103366241173668) (lf 119859653066816) (lf 103366241173668) (lf 103366241173668)) (node (lf 128108608643271) (lf 15570403340) (lf 128108608643271) (lf 128108608643271)) (lf 3359083)) (node (node (lf 53330676293661) (lf 100067101294636) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 126459138850916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1974385) (lf 130852622024736) (lf 1974385) (lf 1974385)) (lf 1080949681804935196))) (node (node (node (lf 40133852274697) (lf 14630838362) (lf 40133852274697) (lf 40133852274697)) (node (lf 127555161342116) (lf 123157382692916) (lf 127555161342116) (lf 127555161342116)) (node (lf 1695945) (lf 1130534359092019232) (lf 1695945) (lf 1695945)) (lf 3514795)) (node (node (lf 1450129) (lf 8265042148516679974936) (lf 1450129) (lf 1450129)) (node (lf 35737416622125) (lf 1026926274868150330) (lf 35737416622125) (lf 35737416622125)) (node (lf 12913153249393756454942) (lf 6493884492663606050824) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359031)) (node (node (lf 120407060603027) (lf 9150449837458353291292) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974220161174) (lf 136352327729216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076870068535266164902) (lf 8191120063133374562326) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619)) (node (node (lf 8264866511433774596240) (lf 900814490588217388) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1459221259681832964) (lf 1130491476527284232) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 974947) (lf 93469628776486) (lf 974947) (lf 974947)) (lf 1008905281637974068)))) (node (node (node (node (lf 548883) (lf 1116992772206690358) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1116987273641803820) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1130507969470382092) (lf 1646665) (lf 1646665)) (node (lf 16712130775) (lf 8781505956480817807402) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887652990688889487364) (lf 7084252369413516525592) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 7379562420672666271798) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104419007622332438) (lf 1130534359494672422) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326223)) (node (node (lf 1482909) (lf 7379472334386467536924) (lf 1482909) (lf 1482909)) (node (lf 12953460881) (lf 15033172026) (lf 12953460881) (lf 12953460881)) (node (lf 1859683) (lf 108860778528776) (lf 1859683) (lf 1859683)) (lf 3293509)) (node (node (lf 2214846491) (lf 125354795368476) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 9150621006130030886998) (lf 35738356211743) (lf 35738356211743)) (node (lf 61030076604459) (lf 7453205266386399789082) (lf 61030076604459) (lf 61030076604459)) (lf 963853892469833752))) (node (node (node (lf 1597587) (lf 900825487919087680) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 1026919677798334516) (lf 15369412773) (lf 15369412773)) (node (lf 12175328513094792527882) (lf 1130514567211335702) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105595) (lf 13288128580) (lf 2105595) (lf 2105595))) (node (node (lf 1433745) (lf 7084360455804573614104) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 8486466144289054965814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843401) (lf 1130534360165761072) (lf 1843401) (lf 1843401)) (lf 3277089)) (node (node (lf 7895918115861830975622) (lf 9150395794262824747036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 8486403099391829803072) (lf 12148170899) (lf 12148170899)) (node (lf 128108474425509) (lf 87970325725196) (lf 128108474425509) (lf 128108474425509)) (lf 3277151)) (node (node (lf 14966579355) (lf 8855247897879028072492) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028256) (lf 14630600794) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076833871) (lf 1044926383752790048) (lf 61030076833871) (lf 61030076833871)) (lf 864776899422322716))) (node (node (node (lf 1105927) (lf 1008923973604081750) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 109963242962996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1130534358689366042) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 127556100063294) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 1026904284635545624) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 8855464076158700388406) (lf 11879702699) (lf 11879702699)) (node (lf 137453853434058) (lf 1130525565549002822) (lf 137453853434058) (lf 137453853434058)) (lf 3457325)) (node (node (lf 1319065) (lf 1026906483658801180) (lf 1319065) (lf 1319065)) (node (lf 65424633159703) (lf 9150593972437638709312) (lf 65424633159703) (lf 65424633159703)) (node (lf 135805324288199) (lf 1044943974596919308) (lf 135805324288199) (lf 135805324288199)) (lf 3244399)) (node (node (lf 87045020344130017658339344) (lf 94565114003500) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 9150666049822886068324) (lf 4765294659) (lf 4765294659)) (node (lf 24696987696) (lf 1044943975939096608) (lf 24696987696) (lf 24696987696)) (lf 819749699509993516))) (node (node (node (lf 9740205143287027277830) (lf 1117015862219309152) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127555161325704) (lf 8855473082258443518004) (lf 127555161325704) (lf 127555161325704)) (node (lf 1843401) (lf 16845668388) (lf 1843401) (lf 1843401)) (lf 3211529)) (node (node (lf 1237139) (lf 109961363914776) (lf 1237139) (lf 1237139)) (node (lf 62125695672337) (lf 1008916274136809530) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610245099679) (lf 7305586267904576503816) (lf 122610245099679) (lf 122610245099679)) (lf 3440955)) (node (node (lf 981871590588432522) (lf 8412679153700431380508) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576050203) (lf 9150593976835685220424) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608659657) (lf 10066886678) (lf 128108608659657) (lf 128108608659657)) (lf 3449251)) (node (node (lf 8265006124671490523280) (lf 963864885371519020) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 56630687948871) (lf 1130500272620437512) (lf 56630687948871) (lf 56630687948871)) (node (lf 1666396739890462770) (lf 104464745218086) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12080701492)))) (node (node (node (node (lf 1138821) (lf 109960223064122) (lf 1138821) (lf 1138821)) (node (lf 55528357404677) (lf 819754092120686644) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490512009) (lf 138004279689228) (lf 13490512009) (lf 13490512009)) (node (lf 16577650871) (lf 108863462883376) (lf 16577650871) (lf 16577650871))) (node (node (lf 11611021453) (lf 702645111867277336) (lf 11611021453) (lf 11611021453)) (node (lf 1351106279510458404) (lf 8486367065097252634678) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16577650887) (lf 138000118349866) (lf 16577650887) (lf 16577650887)) (lf 3293463)) (node (node (lf 47830433718291) (lf 774704904928591900) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855301943827497320592) (lf 126450951569466) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7181492323) (lf 130851011411976) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 2080595991) (lf 1116978477548781596) (lf 2080595991) (lf 2080595991)) (node (lf 11732412989545260630046) (lf 136353804124246) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16175177957) (lf 7453250302382673575962) (lf 16175177957) (lf 16175177957)) (lf 1035911486239457304))) (node (node (node (lf 872488965) (lf 1116998270033264704) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 12080070708) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1130491477735243802) (lf 14698537163) (lf 14698537163)) (node (lf 2105533) (lf 15972810820) (lf 2105533) (lf 2105533))) (node (node (lf 1695883) (lf 8486313005409049673752) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488437388) (lf 117659958689846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646745) (lf 16846143582) (lf 1646745) (lf 1646745)) (lf 3211559)) (node (node (lf 1253401) (lf 7379517370382741323804) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 8265105220901695832128) (lf 1482805) (lf 1482805)) (node (lf 129757741858980) (lf 91268860657676) (lf 129757741858980) (lf 129757741858980)) (lf 3490145)) (node (node (lf 8191210140627843104918) (lf 7084369473998944649260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 125359358771296) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503516619794991923246) (lf 7453277327278972731424) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008892087766876188))) (node (node (node (lf 581639) (lf 14362435670) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 8855401024664405458996) (lf 11879637129) (lf 11879637129)) (node (lf 1827023) (lf 1130500274231050272) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 8191264200311683235902) (lf 3260675) (lf 3260675))) (node (node (lf 10805715085) (lf 7379562404179991855128) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 9150620988537844842550) (lf 11745452199) (lf 11745452199)) (node (lf 794715) (lf 138004280197194) (lf 794715) (lf 794715)) (lf 3260721)) (node (node (lf 50031738724379) (lf 7379562406379015110684) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 8855464081656258527296) (lf 105015642841255) (lf 105015642841255)) (node (lf 127008828350631) (lf 7010456384819777716246) (lf 127008828350631) (lf 127008828350631)) (lf 3375473)) (node (node (lf 106113677910173) (lf 7379562415175108132908) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644359235) (lf 136354877866086) (lf 6644359235) (lf 6644359235)) (node (lf 16175194289) (lf 7453232293481722200100) (lf 16175194289) (lf 16175194289)) (lf 1008900883859898412))) (node (node (node (lf 106507) (lf 15301640203) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 131953475846196) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843345) (lf 1130514568150859812) (lf 1843345) (lf 1843345)) (lf 3326217)) (node (node (lf 12013723795) (lf 8486511163792654336024) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 981902372551442490) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008928926708908190) (lf 7453205256490795139080) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277119)) (node (node (lf 1946378253) (lf 981870487788011548) (lf 1946378253) (lf 1946378253)) (node (lf 12953559221) (lf 126457259802696) (lf 12953559221) (lf 12953559221)) (node (lf 136904835915977) (lf 15570485270) (lf 136904835915977) (lf 136904835915977)) (lf 3187075)) (node (node (lf 2886000675) (lf 8855419034664868462636) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1130514566271811592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056419) (lf 122056931524646) (lf 2056419) (lf 2056419)) (lf 100059450884107))))) (node (node (node (node (node (lf 286725) (lf 981884783653765174) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 123156845821996) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 1130488178260787212) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121147495) (lf 96768432144426) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 868363) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 1008906378532044854) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 16845684774) (lf 6107619411) (lf 6107619411)) (lf 3293453)) (node (node (lf 1482899) (lf 126454038577176) (lf 1482899) (lf 1482899)) (node (lf 132504104607919) (lf 14362001466) (lf 132504104607919) (lf 132504104607919)) (node (lf 193520556818464) (lf 7453232278088559411208) (lf 193520556818464) (lf 193520556818464)) (lf 3440961)) (node (node (lf 12684861595) (lf 8486511165991677591580) (lf 12684861595) (lf 12684861595)) (node (lf 12684992669) (lf 119861129461846) (lf 12684992669) (lf 12684992669)) (node (lf 16175145189) (lf 909809593067536406) (lf 16175145189) (lf 16175145189)) (lf 117656804573195))) (node (node (node (lf 1204359) (lf 125353654517818) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 8486322028001467220020) (lf 15369281699) (lf 15369281699)) (node (lf 1646729) (lf 1130494776001740822) (lf 1646729) (lf 1646729)) (node (lf 25233924214) (lf 7453340386469849055280) (lf 25233924214) (lf 25233924214))) (node (node (lf 647185) (lf 7379472332187444281368) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 8486403093894271664182) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843415) (lf 1130534359763107882) (lf 1843415) (lf 1843415)) (lf 3195163)) (node (node (lf 84023517546408279848181766) (lf 7084360458003596869660) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187603) (lf 1117024657037197370) (lf 3557187603) (lf 3557187603)) (node (lf 15504007363) (lf 8191264170624869285896) (lf 15504007363) (lf 15504007363)) (lf 3260747)) (node (node (lf 6375858207) (lf 6715425585324827770924) (lf 6375858207) (lf 6375858207)) (node (lf 105565935550622) (lf 123159932829786) (lf 105565935550622) (lf 105565935550622)) (node (lf 1941677) (lf 122056126218266) (lf 1941677) (lf 1941677)) (lf 10201686040))) (node (node (node (lf 4630814725) (lf 1008916276754251848) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 8486367063997741006900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1941645) (lf 16845586458) (lf 1941645) (lf 1941645)) (node (lf 17249018049) (lf 122059347443786) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695903) (lf 8264961083723387158552) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 8412724203990356328502) (lf 7449485359) (lf 7449485359)) (node (lf 1117015867253129368) (lf 1130514569895690302) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3162411)) (node (node (lf 153933775577096) (lf 8486322014807327686684) (lf 153933775577096) (lf 153933775577096)) (node (lf 12685058227) (lf 8265123235300205346880) (lf 12685058227) (lf 12685058227)) (node (lf 13208400242012121219142) (lf 108861046964236) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359079)) (node (node (lf 18143888220177) (lf 8486322023603420708908) (lf 18143888220177) (lf 18143888220177)) (node (lf 869299194305052832) (lf 131956428636256) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131957436039342) (lf 111061412429856) (lf 131957436039342) (lf 131957436039342)) (lf 85769020735499))) (node (node (node (lf 1122313) (lf 119856096428122) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 8486511179185817124916) (lf 15637717129) (lf 15637717129)) (node (lf 14966972615) (lf 1130514567882424352) (lf 14966972615) (lf 14966972615)) (node (lf 3350935) (lf 8781560015069509140550) (lf 3350935) (lf 3350935))) (node (node (lf 1187977) (lf 8855301930079440338968) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 136351656640566) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034775) (lf 5903588682303826657288) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 85232590957989897477251082) (lf 8486367050803601473564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802505322647) (lf 12885770304) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076870068535266394278) (lf 7453223278585886048278) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359091)) (node (node (lf 123708011454621) (lf 8855301941074556616748) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530236715075) (lf 1130480481410842632) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175145137) (lf 15570599972) (lf 16175145137) (lf 16175145137)) (lf 864790088797028359)))) (node (node (node (node (lf 286731) (lf 100064887128118) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1130496974353940492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798647) (lf 122057199960106) (lf 7986798647) (lf 7986798647))) (node (node (lf 24740152582149) (lf 6346382606463792283672) (lf 24740152582149) (lf 24740152582149)) (node (lf 94569476931722) (lf 1080963973643714614) (lf 94569476931722) (lf 94569476931722)) (node (lf 1761367) (lf 1130514568285077542) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 1253509) (lf 6641602571436743295004) (lf 1253509) (lf 1253509)) (node (lf 106114751766673) (lf 14630469690) (lf 106114751766673) (lf 106114751766673)) (node (lf 2105569) (lf 96766150443016) (lf 2105569) (lf 2105569)) (lf 3178821)) (node (node (lf 12684861581) (lf 123155772080156) (lf 12684861581) (lf 12684861581)) (node (lf 35738356244527) (lf 125358687682646) (lf 35738356244527) (lf 35738356244527)) (node (lf 16175145161) (lf 8781559988681230073878) (lf 16175145161) (lf 16175145161)) (lf 83571943882776))) (node (node (node (lf 1335435) (lf 475147) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 963869282075623476) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 1130507970141470742) (lf 58829979639883) (lf 58829979639883)) (node (lf 17249018089) (lf 122058542137406) (lf 17249018089) (lf 17249018089))) (node (node (lf 1187979) (lf 94568200896536) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 8043744286519220420662) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101255881) (lf 1130514568956166192) (lf 15101255881) (lf 15101255881)) (lf 3178785)) (node (node (lf 118209782145171) (lf 8412526031313100505116) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 8043681241621995257920) (lf 3959840787) (lf 3959840787)) (node (lf 55531981545509) (lf 7453160222693544607756) (lf 55531981545509) (lf 55531981545509)) (lf 3490135)) (node (node (lf 14966595743) (lf 7896017206044386557996) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 126458467762266) (lf 1581121) (lf 1581121)) (node (lf 62129856929839) (lf 1044943975536443418) (lf 62129856929839) (lf 62129856929839)) (lf 819740897712504843))) (node (node (node (lf 1155205) (lf 13422911560) (lf 1155205) (lf 1155205)) (node (lf 12282355879) (lf 8265042163909842763828) (lf 12282355879) (lf 12282355879)) (node (lf 6375989323) (lf 1130514567479771162) (lf 6375989323) (lf 6375989323)) (node (lf 1157561459784024256) (lf 130856782774366) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1140957193) (lf 8855256894083166552088) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (node (lf 6107521051) (lf 138003608223812) (lf 6107521051) (lf 6107521051)) (lf 3309867)) (node (node (lf 88520954929289) (lf 900805692213379100) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 8412724209487914467392) (lf 1499191) (lf 1499191)) (node (lf 128108608643239) (lf 130851279847436) (lf 128108608643239) (lf 128108608643239)) (lf 3391851)) (node (node (lf 35736342700049) (lf 864785690750566444) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231053472) (lf 1080989262411546724) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 24696987758) (lf 7453340377673756033056) (lf 24696987758) (lf 24696987758)) (lf 1116978478823964700))) (node (node (node (lf 9739988966106397196292) (lf 14630871130) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044931881714614408) (lf 8486529193584326639668) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1843407) (lf 1130494776941264932) (lf 1843407) (lf 1843407)) (lf 3547567)) (node (node (lf 1204243) (lf 8486403077401597247512) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 105560230330426) (lf 62126769446959) (lf 62126769446959)) (node (lf 12913148743045081579550) (lf 76974940848136) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522871)) (node (node (lf 711654513434574986) (lf 105563585773596) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1107986125593821334) (lf 963880278534307912) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076870067985174806694) (lf 8781415873493153955862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 8265006124671624773784) (lf 109962706092076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630279) (lf 1130493675550572552) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 7453250308979743342630) (lf 974899) (lf 974899)) (lf 1008905281906409524)))) (node (node (node (node (lf 548899) (lf 12214919222) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 11543593004) (lf 55528357404707) (lf 55528357404707)) (node (lf 40136939708425) (lf 1130512367516958732) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130743) (lf 8781541985277836836906) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887652997286160605194) (lf 7379400274593406222360) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 26941055131661) (lf 7896071254737473241142) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248573974) (lf 1130500274902138922) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162391)) (node (node (lf 1482885) (lf 7895981168451274506268) (lf 1482885) (lf 1482885)) (node (lf 16174817457) (lf 1080989262411497530) (lf 16174817457) (lf 16174817457)) (node (lf 6913040483) (lf 111059801817096) (lf 6913040483) (lf 6913040483)) (lf 3342661)) (node (node (lf 2214846487) (lf 1035913683316555804) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 126458199326806) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1630363545429098570) (lf 91269800181786) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 981868290979348504))) (node (node (node (lf 1597603) (lf 963875882433953856) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 1035926877187293236) (lf 15369281669) (lf 15369281669)) (node (lf 12175328519692063694858) (lf 1130525562327777302) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056429) (lf 13556596804) (lf 2056429) (lf 2056429))) (node (node (lf 1695889) (lf 7896017195049270280216) (lf 1695889) (lf 1695889)) (node (lf 8707655931444491223180) (lf 963870382929657910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2040033) (lf 16845881406) (lf 2040033) (lf 2040033)) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 98966515908636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 900825485704495168) (lf 12282388643) (lf 12282388643)) (node (lf 129757943210210) (lf 7453205258689818394636) (lf 129757943210210) (lf 129757943210210)) (lf 3318163)) (node (node (lf 12819095703) (lf 9150395803058917769260) (lf 12819095703) (lf 12819095703)) (node (lf 175926222913568) (lf 131956025983066) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076833839) (lf 6494019613846566944800) (lf 61030076833839) (lf 61030076833839)) (lf 900805696441352220))) (node (node (node (lf 73735) (lf 1080981567373705302) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 8265105214304626065460) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 1130493677161185312) (lf 7449862223) (lf 7449862223)) (node (lf 3219847) (lf 7453376422963449479230) (lf 3219847) (lf 3219847))) (node (node (lf 3288473609) (lf 1035911484024504344) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (node (lf 137453853434010) (lf 138004280164422) (lf 137453853434010) (lf 137453853434010)) (lf 3178801)) (node (node (lf 1253513) (lf 1080949679992553500) (lf 1253513) (lf 1253513)) (node (lf 11437512784544503578662) (lf 123158187999296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135805324288167) (lf 8191264172823892541452) (lf 135805324288167) (lf 135805324288167)) (lf 3285391)) (node (node (lf 87046200935750735069642768) (lf 1080958476085575724) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 131956697071716) (lf 5033730115) (lf 5033730115)) (node (lf 16175194345) (lf 8191264183819008819232) (lf 16175194345) (lf 16175194345)) (lf 94567328596012))) (node (node (node (lf 9731907717) (lf 15033491552) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 1974473) (lf 1130507971080994852) (lf 1974473) (lf 1974473)) (lf 3227913)) (node (node (lf 1269907) (lf 117657945423896) (lf 1269907) (lf 1269907)) (node (lf 62126769446929) (lf 109958276907066) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008928926708973774) (lf 7453160220494521352200) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3473723)) (node (node (lf 1286173) (lf 963856089278496796) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 123158724870216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15638257893) (lf 108861718052886) (lf 15638257893) (lf 15638257893)) (lf 3473785)) (node (node (lf 1335331) (lf 117659287601196) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 16845438984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056439) (lf 11140628518) (lf 2056439) (lf 2056439)) (lf 12080021515)))) (node (node (node (node (lf 1204357) (lf 117653516009479) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 7084369478396991160372) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638012103) (lf 1130534357749841932) (lf 15638012103) (lf 15638012103)) (node (lf 1117028512710705334) (lf 111062486171696) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 11610988677) (lf 9150287705672744402968) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510458380) (lf 864791191127326774) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430036119) (lf 1130512369530224682) (lf 14430036119) (lf 14430036119)) (lf 3408153)) (node (node (lf 47830836387863) (lf 8855211860285916020764) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 15435874362) (lf 1466419) (lf 1466419)) (node (lf 7181459523) (lf 8191210127429340741640) (lf 7181459523) (lf 7181459523)) (lf 3342663)) (node (node (lf 4228112411) (lf 10469851164) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 8412724223781565628506) (lf 106115691372719) (lf 106115691372719)) (node (lf 1974509) (lf 7453277323980437848090) (lf 1974509) (lf 1974509)) (lf 1080947482781679640))) (node (node (node (lf 2483101701) (lf 12885426183) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 7379562419573154644020) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504387) (lf 1130493676758532122) (lf 14698504387) (lf 14698504387)) (node (lf 1941693) (lf 111063962566726) (lf 1941693) (lf 1941693))) (node (node (lf 1302663) (lf 8855247886883911794712) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 8412697182392592056374) (lf 1433647) (lf 1433647)) (node (lf 2039961) (lf 2056424) (lf 2039961) (lf 2039961)) (lf 3227943)) (node (node (lf 18143619768329) (lf 7896026204447548293148) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856932) (lf 8412679173491640680512) (lf 169328347856932) (lf 169328347856932)) (node (lf 129757943210148) (lf 7453232280287582666764) (lf 129757943210148) (lf 129757943210148)) (lf 3514795)) (node (node (lf 1318945) (lf 7379517379178834346028) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 126458870415456) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507192058031) (lf 8781442900588476366880) (lf 132507192058031) (lf 132507192058031)) (lf 1026906486276390940))) (node (node (node (lf 1122439) (lf 1008926172627337306) (lf 1122439) (lf 1122439)) (node (lf 15637815463) (lf 117659824472116) (lf 15637815463) (lf 15637815463)) (node (lf 1958095) (lf 16845635616) (lf 1958095) (lf 1958095)) (node (lf 3285391) (lf 1071984267414585406) (lf 3285391) (lf 3285391))) (node (node (lf 11879456909) (lf 8265006119719660945432) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (node (lf 745501) (lf 1130534361910591562) (lf 745501) (lf 745501)) (lf 3309873)) (node (node (lf 50031738740763) (lf 7896071240443822080028) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 9150611986836148224064) (lf 105015642841239) (lf 105015642841239)) (node (lf 135805726941351) (lf 8191048005539336503318) (lf 135805726941351) (lf 135805726941351)) (lf 3408241)) (node (node (lf 123705863954589) (lf 8043645201829859950636) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 1117024657037197418) (lf 13624729795) (lf 13624729795)) (node (lf 16175177961) (lf 93469494558756) (lf 16175177961) (lf 16175177961)) (lf 1116987274916986924))) (node (node (node (lf 221195) (lf 15301959780) (lf 221195) (lf 221195)) (node (lf 58827831861283) (lf 136351522422836) (lf 58827831861283) (lf 58827831861283)) (node (lf 1974417) (lf 1130525563267301412) (lf 1974417) (lf 1974417)) (lf 3178765)) (node (node (lf 12013756563) (lf 1008889886529028120) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1008923970718318650) (lf 11879702701) (lf 11879702701)) (node (lf 1008928926440472734) (lf 1044923083607244808) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309887)) (node (node (lf 2214830093) (lf 8855419025868775440412) (lf 2214830093) (lf 2214830093)) (node (lf 12953559213) (lf 13422641224) (lf 12953559213) (lf 12953559213)) (node (lf 16712016103) (lf 130851950936086) (lf 16712016103) (lf 16712016103)) (lf 3219847)) (node (node (lf 3422871587) (lf 119858310889516) (lf 3422871587) (lf 3422871587)) (node (lf 113812943986883) (lf 1130525561388253192) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056371) (lf 15570616358) (lf 2056371) (lf 2056371)) (lf 100064886734902))))) (node (node (node (node (node (lf 548869) (lf 1008906378532012039) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1026915280154820652) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1130491476795719692) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121147479) (lf 7453277332776530870314) (lf 8121147479) (lf 8121147479))) (node (node (lf 1400971) (lf 1117024658312331376) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 1026920777309962294) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151171) (lf 1130507971215212582) (lf 5839151171) (lf 5839151171)) (lf 3326221)) (node (node (lf 12147990681) (lf 10201415704) (lf 12147990681) (lf 12147990681)) (node (lf 12953460909) (lf 1008926169741606970) (lf 12953460909) (lf 12953460909)) (node (lf 1843423) (lf 6494019600652427411464) (lf 1843423) (lf 1843423)) (lf 3473729)) (node (node (lf 10805813389) (lf 1008892085552283676) (lf 10805813389) (lf 10805813389)) (node (lf 864795044384964764) (lf 8412724221582542372950) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16712016101) (lf 7453376400973216923670) (lf 16712016101) (lf 16712016101)) (lf 123154362793995))) (node (node (node (lf 1335431) (lf 131950724382778) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 8855256909476329340980) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012041) (lf 1130496975025029142) (lf 15638012041) (lf 15638012041)) (node (lf 3080313) (lf 12751241278) (lf 3080313) (lf 3080313))) (node (node (lf 385035) (lf 8412490000317058220056) (lf 385035) (lf 385035)) (node (lf 103915460059277) (lf 900819988146356278) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761481) (lf 16845766704) (lf 1761481) (lf 1761481)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 7379508363183486566428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 16107044922) (lf 3959873587) (lf 3959873587)) (node (lf 15504007331) (lf 8781559980984648679432) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 10805829787) (lf 810742494819418156) (lf 10805829787) (lf 10805829787)) (node (lf 105565935485086) (lf 9150612001129799385178) (lf 105565935485086) (lf 105565935485086)) (node (lf 1957999) (lf 15570518042) (lf 1957999) (lf 1957999)) (lf 774704907143184412))) (node (node (node (lf 9463472261) (lf 1035937874786959432) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 8855301945472603127860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15839346828) (lf 1130507970409906202) (lf 15839346828) (lf 15839346828)) (node (lf 17248952545) (lf 15570911306) (lf 17248952545) (lf 17248952545))) (node (node (lf 1695919) (lf 8412535036313332006936) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 8486511180285328752694) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1130525565012131902) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 10805780631) (lf 819740901202378780) (lf 10805780631) (lf 10805780631)) (node (lf 12148170917) (lf 981890278997311552) (lf 12148170917) (lf 12148170917)) (node (lf 13208400242012121219110) (lf 111060070252556) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408231)) (node (node (lf 35736342732825) (lf 819749697295401004) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151792) (lf 136354475212896) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1080995317645164718) (lf 122056528871456) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 85771235967004))) (node (node (node (lf 13745036271621) (lf 1117012563684425818) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637815433) (lf 8855446060660679245876) (lf 15637815433) (lf 15637815433)) (node (lf 16040714439) (lf 1130525562998865952) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 1071984267951456326) (lf 3449251) (lf 3449251))) (node (node (lf 11879587985) (lf 9150449835259330035736) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 900825483422728250) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332690034767) (lf 6051162634893771505672) (lf 53332690034767) (lf 53332690034767)) (lf 3506485)) (node (node (lf 85232590957989897410068490) (lf 864776897476165660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855784546461073558) (lf 9150666030031676768320) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8781695141208057757862) (lf 91269531746326) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391859)) (node (node (lf 123708011454609) (lf 105564659515436) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530236715013) (lf 1130485978969063432) (lf 55530236715013) (lf 55530236715013)) (node (lf 17248952497) (lf 909817289648930852) (lf 17248952497) (lf 17248952497)) (lf 900818890580885556)))) (node (node (node (node (lf 548875) (lf 1080963973643681803) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 1035922479409578028) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 1130500272888872972) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7986667575) (lf 15570649130) (lf 7986667575) (lf 7986667575))) (node (node (lf 80999653353768227677749252) (lf 6641530511643681980440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95668988559498) (lf 1116992771199549494) (lf 95668988559498) (lf 95668988559498)) (node (lf 52232641372183) (lf 1130525563401519142) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 1482905) (lf 6715389547731715719196) (lf 1482905) (lf 1482905)) (node (lf 132504104607917) (lf 1026943867054456890) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843361) (lf 104462731952136) (lf 1843361) (lf 1843361)) (lf 3195205)) (node (node (lf 846764701413228684) (lf 1026906484061798428) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356244511) (lf 1035945569153761366) (lf 35738356244511) (lf 35738356244511)) (node (lf 16712016073) (lf 6272613645666841002010) (lf 16712016073) (lf 16712016073)) (lf 900803497418096664))) (node (node (node (lf 1597579) (lf 1138746) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 981883680853540916) (lf 15369347237) (lf 15369347237)) (node (lf 58829979607107) (lf 137998776172566) (lf 58829979607107) (lf 58829979607107)) (node (lf 140754200477928) (lf 15570812990) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1187975) (lf 6715425574329711493144) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 8265105215404137693238) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950551) (lf 1130525564072607792) (lf 16711950551) (lf 16711950551)) (lf 3211553)) (node (node (lf 118209782210711) (lf 8486313007608072929308) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 8265042170506912530496) (lf 12282405043) (lf 12282405043)) (node (lf 195719848542276) (lf 6272586616372495335436) (lf 195719848542276) (lf 195719848542276)) (lf 3178845)) (node (node (lf 10671579287) (lf 8264952087519248678956) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 1080983764853407834) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856897103) (lf 91270202834976) (lf 62129856897103) (lf 62129856897103)) (lf 819740903416971292))) (node (node (node (lf 11074117765) (lf 981902375839809622) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 8486403092794760036404) (lf 15503581351) (lf 15503581351)) (node (lf 7449731147) (lf 1130525562596212762) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 15973810286) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 100065759117336) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 8486529194683838267446) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 138004682096708) (lf 52232909840411) (lf 52232909840411)) (lf 3391789)) (node (node (lf 10268893321) (lf 981870486714007580) (lf 10268893321) (lf 10268893321)) (node (lf 30239992635415) (lf 8486511185782886891584) (lf 30239992635415) (lf 30239992635415)) (node (lf 131407277777095) (lf 7453340366678639755276) (lf 131407277777095) (lf 131407277777095)) (lf 3441003)) (node (node (lf 53328528744465) (lf 963864884029112364) (lf 53328528744465) (lf 53328528744465)) (node (lf 1153027620096835744) (lf 1117018059967381604) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 202317723713584) (lf 127554086797344) (lf 202317723713584) (lf 202317723713584)) (lf 10470121500))) (node (node (node (lf 79791760533807327459983364) (lf 1035951068658057312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127554490237064) (lf 9150611980239078457396) (lf 127554490237064) (lf 127554490237064)) (node (lf 1974479) (lf 1130496975964553252) (lf 1974479) (lf 1974479)) (lf 3383707)) (node (node (lf 1812127763) (lf 900803495471939608) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 1116998268757737530) (lf 35737416605713) (lf 35737416605713)) (node (lf 123710025195727) (lf 7453115184498247565320) (lf 123710025195727) (lf 123710025195727)) (lf 3359035)) (node (node (lf 981871590655615114) (lf 9150485866255372320796) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1107989974220062870) (lf 117661166649416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 132506789404901) (lf 7453277321781414592534) (lf 132506789404901) (lf 132506789404901)) (lf 3408249)) (node (node (lf 8265006124671624773776) (lf 8412679162496524402732) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630151028807) (lf 1130494775062216712) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 96768163708966) (lf 811059) (lf 811059)) (lf 1116991672963498036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 131952938975276) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646791) (lf 1130514566540247052) (lf 1646791) (lf 1646791)) (node (lf 16577781975) (lf 1071984266072408106) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293082253) (lf 8412417942723020161048) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 8265006136212335362102) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967038151) (lf 16845717546) (lf 14967038151) (lf 14967038151)) (lf 3227927)) (node (node (lf 810733705035399300) (lf 8043555121041219354652) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16174686353) (lf 1117018059967332410) (lf 16174686353) (lf 16174686353)) (node (lf 7181475939) (lf 122054918258696) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935505438) (lf 14362165334) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1630363545429098538) (lf 7453232287984164061210) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1008889888475185176))) (node (node (node (lf 7158066364012550996100) (lf 1080969471201902599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 1080962874132086836) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 138004279771158) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 14898937924) (lf 2056381) (lf 2056381))) (node (node (lf 1302667) (lf 8264952076524132401176) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486540) (lf 8855401025763917086774) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843353) (lf 16845946950) (lf 1843353) (lf 1843353)) (lf 3309861)) (node (node (lf 7896026205551489900678) (lf 819740897981153308) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 8855337980866691924032) (lf 12282388627) (lf 12282388627)) (node (lf 1062977070778040484) (lf 90169349013516) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342687)) (node (node (lf 14966579351) (lf 98967589650476) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421873) (lf 136354072559706) (lf 106115691421873) (lf 106115691421873)) (node (lf 110620845065368920025317422) (lf 93469226123296) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 963856091493089308))) (node (node (node (lf 188423) (lf 1117010364392734806) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 8412679166894570913844) (lf 11208532105) (lf 11208532105)) (node (lf 1695947) (lf 1130494776672829472) (lf 1695947) (lf 1695947)) (node (lf 3227907) (lf 8191246185913173721150) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 1116976278525132824) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 1035927976967716918) (lf 12819243183) (lf 12819243183)) (node (lf 1126021967331803290) (lf 1130534361642156102) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211569)) (node (node (lf 10805780617) (lf 1116978477548388380) (lf 10805780617) (lf 10805780617)) (node (lf 11437512784544503578646) (lf 8486529200181396406336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 128108608413863) (lf 1044946173620207628) (lf 128108608413863) (lf 128108608413863)) (lf 3309935)) (node (node (lf 87046201075363972919820304) (lf 1116987273641410604) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 136354743648356) (lf 5033746499) (lf 5033746499)) (node (lf 132507192074417) (lf 1071984265401319456) (lf 132507192074417) (lf 132507192074417)) (lf 963864887586111532))) (node (node (node (lf 13490004101) (lf 15033524320) (lf 13490004101) (lf 13490004101)) (node (lf 58827026571307) (lf 1116991671688314932) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646737) (lf 137999715696676) (lf 1646737) (lf 1646737)) (lf 3260681)) (node (node (lf 1466515) (lf 119856968712216) (lf 1466515) (lf 1466515)) (node (lf 11215908654132681342992) (lf 1080973869248479290) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265145767599913156766) (lf 84671522357256) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211583)) (node (node (lf 18143888236557) (lf 117658213859356) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 125357748158536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136905372803303) (lf 111060741341206) (lf 136905372803303) (lf 136905372803303)) (lf 3506553)) (node (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1130507969201946632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 108862791794726) (lf 2023651) (lf 2023651)) (lf 12080734260)))) (node (node (node (node (lf 1335429) (lf 119855827861562) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 7896026217641687826484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512009) (lf 1130488178931875862) (lf 13490512009) (lf 13490512009)) (node (lf 2039929) (lf 122057602613296) (lf 2039929) (lf 2039929))) (node (node (lf 11611119757) (lf 85772107743256) (lf 11611119757) (lf 11611119757)) (node (lf 97318390292645) (lf 8855301946572114755638) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577650839) (lf 1130514568553513002) (lf 16577650839) (lf 16577650839)) (lf 3424537)) (node (node (lf 47832447000599) (lf 9150359765465805717532) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 131948912394298) (lf 3691421747) (lf 3691421747)) (node (lf 15504023779) (lf 1044939576281907208) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 6375596059) (lf 9150666010240467468316) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 1008926170412744794) (lf 106115691372703) (lf 106115691372703)) (node (lf 16175177901) (lf 10335322138) (lf 16175177901) (lf 16175177901)) (lf 1116976279532273688))) (node (node (node (lf 4630585349) (lf 12885426187) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 7896071253637961613364) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 1130494776270176282) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140754267504828) (lf 122059079008326) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1433735) (lf 98966247473176) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 8486484158687564480566) (lf 3288719403) (lf 3288719403)) (node (lf 16711950537) (lf 16846274670) (lf 16711950537) (lf 16711950537)) (lf 3260711)) (node (node (lf 153933775577110) (lf 8043600157037493141532) (lf 153933775577110) (lf 153933775577110)) (node (lf 169328347856932) (lf 963875880487796800) (lf 169328347856932) (lf 169328347856932)) (node (lf 1892455) (lf 93467883945996) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 18144022470681) (lf 7896026213243641315372) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744801) (lf 1117015860944126048) (lf 141300197744801) (lf 141300197744801)) (node (lf 131957436235982) (lf 104464342564896) (lf 131957436235982) (lf 131957436235982)) (lf 1035913685262712860))) (node (node (node (lf 1237127) (lf 1026940571136852058) (lf 1237127) (lf 1237127)) (node (lf 15637733513) (lf 8265123228703135580212) (lf 15637733513) (lf 15637733513)) (node (lf 13893198023) (lf 1130507970812559392) (lf 13893198023) (lf 13893198023)) (node (lf 3293443) (lf 909835981346619460) (lf 3293443) (lf 3293443))) (node (node (lf 1187981) (lf 8412580072309605793816) (lf 1187981) (lf 1187981)) (node (lf 16040452267) (lf 1080963973644107830) (lf 16040452267) (lf 16040452267)) (node (lf 794653) (lf 138004280361054) (lf 794653) (lf 794653)) (lf 3375413)) (node (node (lf 50031738707987) (lf 8043645193033766928412) (lf 50031738707987) (lf 50031738707987)) (node (lf 100617327796375) (lf 125357211287616) (lf 100617327796375) (lf 100617327796375)) (node (lf 131407143297191) (lf 87970996813846) (lf 131407143297191) (lf 131407143297191)) (lf 3457393)) (node (node (lf 123708011454623) (lf 8265006130714777223212) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 16107044970) (lf 15235342531) (lf 15235342531)) (node (lf 132507057856689) (lf 96768029491236) (lf 132507057856689) (lf 132507057856689)) (lf 11543863340))) (node (node (node (lf 352267) (lf 126450951569415) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 864791188308705334) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174882961) (lf 1130534359360454692) (lf 16174882961) (lf 16174882961)) (lf 3195149)) (node (node (lf 1253523) (lf 9150593950447406153752) (lf 1253523) (lf 1253523)) (node (lf 106114751783085) (lf 1026938369496236090) (lf 106114751783085) (lf 106114751783085)) (node (lf 1004422578034032798) (lf 6272631650169745866760) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3350935)) (node (node (lf 10805813403) (lf 9150566931048665137180) (lf 10805813403) (lf 10805813403)) (node (lf 12953559197) (lf 131954818023496) (lf 12953559197) (lf 12953559197)) (node (lf 15638257865) (lf 7453340372176197894166) (lf 15638257865) (lf 15638257865)) (lf 3416479)) (node (node (lf 11208532131) (lf 8412724198492798189612) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 138004279656456) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859763) (lf 130853024677926) (lf 1859763) (lf 1859763)) (lf 864791188308672523))))) (node (node (node (node (node (lf 286727) (lf 1008906381418037302) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 8855464070661142249516) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 1130493675819008012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121147447) (lf 108863060230186) (lf 8121147447) (lf 8121147447))) (node (node (lf 1663115) (lf 16644104312) (lf 1663115) (lf 1663115)) (node (lf 783720904639398026) (lf 1035927976698921014) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151123) (lf 137999849914406) (lf 5839151123) (lf 5839151123)) (lf 3162383)) (node (node (lf 1286297) (lf 131951596797976) (lf 1286297) (lf 1286297)) (node (lf 11879686289) (lf 119853881704506) (lf 11879686289) (lf 11879686289)) (node (lf 15101321377) (lf 93467615510536) (lf 15101321377) (lf 15101321377)) (lf 3522881)) (node (node (lf 12684894365) (lf 8855446047466539712540) (lf 12684894365) (lf 12684894365)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 15638241481) (lf 1044943975268007958) (lf 15638241481) (lf 15638241481)) (lf 702645113813434392))) (node (node (node (lf 1597575) (lf 136348770959418) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 100067638165556) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012041) (lf 1130500273559961622) (lf 15638012041) (lf 15638012041)) (node (lf 17249018103) (lf 108864402407486) (lf 17249018103) (lf 17249018103))) (node (node (lf 647215) (lf 774702705905336344) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 8855337975369133785142) (lf 97318390243469) (lf 97318390243469)) (node (lf 2040023) (lf 1130507971886301232) (lf 2040023) (lf 2040023)) (lf 3277083)) (node (node (lf 100615582834835) (lf 8043591149838238384156) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405347) (lf 16643981370) (lf 3691405347) (lf 3691405347)) (node (lf 1035953273856082082) (lf 82472767504396) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342675)) (node (node (lf 10805829783) (lf 7084360466799689891884) (lf 10805829783) (lf 10805829783)) (node (lf 864796144030826654) (lf 125358956118106) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 62129856929895) (lf 130852219371546) (lf 62129856929895) (lf 62129856929895)) (lf 819740897712504839))) (node (node (node (lf 1122437) (lf 1117002667811340360) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 9150449850652492824628) (lf 12282290339) (lf 12282290339)) (node (lf 1695823) (lf 137999044608026) (lf 1695823) (lf 1695823)) (node (lf 17248952513) (lf 130855440597066) (lf 17248952513) (lf 17248952513))) (node (node (lf 7600842271574581133446) (lf 8486322012608304431128) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 1008906379203444790) (lf 4228243499) (lf 4228243499)) (node (lf 6376087579) (lf 138004280098878) (lf 6376087579) (lf 6376087579)) (lf 3244331)) (node (node (lf 10268893321) (lf 8855256896282189807644) (lf 10268893321) (lf 10268893321)) (node (lf 12685058213) (lf 8855419045659984740416) (lf 12685058213) (lf 12685058213)) (node (lf 13208400238163494748198) (lf 122055186694156) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457383)) (node (node (lf 53328528777241) (lf 8855256905078282829868) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231151776) (lf 8855473108646722584676) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407076245678) (lf 15570567200) (lf 131407076245678) (lf 131407076245678)) (lf 1080949681536499740))) (node (node (node (lf 40133852209157) (lf 14630469639) (lf 40133852209157) (lf 40133852209157)) (node (lf 96768164659336) (lf 9150593965840568942644) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 138004279853088) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 8781650089261079969866) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 105563317338136) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 981890277923356730) (lf 1450033) (lf 1450033)) (node (lf 52232909938767) (lf 6272523563778688778248) (lf 52232909938767) (lf 52232909938767)) (lf 3522869)) (node (node (lf 120407194837147) (lf 8855301932278463594524) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107989974220161190) (lf 131954281152576) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076843046387410583718) (lf 93468555034646) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506547)) (node (node (lf 7084274890716363292816) (lf 7896107278036934131756) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1459205866317692932) (lf 1130488177992351752) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9445818464107210014896) (lf 1044946175230820388) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 981883684142137396)))) (node (node (node (node (lf 286739) (lf 1080963975456096310) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 126455380754476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 16845471756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712130791) (lf 130853293113386) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 6715317487938654404632) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1417261) (lf 12214288438) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672326) (lf 138004279902246) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293455)) (node (node (lf 1286277) (lf 774704901707366428) (lf 1286277) (lf 1286277)) (node (lf 132503030833297) (lf 1117015860944044090) (lf 132503030833297) (lf 132503030833297)) (node (lf 17248821409) (lf 9127362568) (lf 17248821409) (lf 17248821409)) (lf 3227973)) (node (node (lf 1302559) (lf 9150611967044938924060) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 8855473100950141190230) (lf 35738356211759) (lf 35738356211759)) (node (lf 9150666052579048063176) (lf 87971265249306) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 963853892201398296))) (node (node (node (lf 1335443) (lf 900825487650652224) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 1008905279020417076) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 1130512368188047382) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056411) (lf 130854635290686) (lf 2056411) (lf 2056411))) (node (node (lf 1302673) (lf 810731499703140376) (lf 1302673) (lf 1302673)) (node (lf 6936768500368374268044) (lf 8412679167994082541622) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101255833) (lf 138004279984176) (lf 15101255833) (lf 15101255833)) (lf 3244321)) (node (node (lf 6715326495144419672198) (lf 8855247889082935050268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 8412616123096857378880) (lf 12148170915) (lf 12148170915)) (node (lf 195719848542244) (lf 7453178237092054122508) (lf 195719848542244) (lf 195719848542244)) (lf 3244383)) (node (node (lf 12819095707) (lf 8486313016404165951532) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028272) (lf 1117012562409242714) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129856897071) (lf 7453232291282698944544) (lf 62129856897071) (lf 62129856897071)) (lf 85771235573788))) (node (node (node (lf 1351813) (lf 1008923973335646294) (lf 1351813) (lf 1351813)) (node (lf 15503646887) (lf 8855337974269622157364) (lf 15503646887) (lf 15503646887)) (node (lf 6375989319) (lf 138004279803930) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 999903577189679166) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 1008889885857628184) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 1026920777712959542) (lf 7449600047) (lf 7449600047)) (node (lf 122610245001371) (lf 1130514570432561222) (lf 122610245001371) (lf 122610245001371)) (lf 3440941)) (node (node (lf 10805780617) (lf 1008892084880883740) (lf 10805780617) (lf 10805780617)) (node (lf 34638307581975) (lf 1008911876761583680) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407277777063) (lf 7453376395475658784780) (lf 131407277777063) (lf 131407277777063)) (lf 3457387)) (node (node (lf 53330676293657) (lf 981879282807029804) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 15301689444) (lf 1597507) (lf 1597507)) (node (lf 202317723713584) (lf 7453376406470775062560) (lf 202317723713584) (lf 202317723713584)) (lf 819749693805658119))) (node (node (node (lf 9740205138888510980100) (lf 1117015861950873696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127555161342088) (lf 125356405981236) (lf 127555161342088) (lf 127555161342088)) (node (lf 16174932169) (lf 1130500274499485732) (lf 16174932169) (lf 16174932169)) (lf 3178761)) (node (node (lf 5570256915) (lf 8855337958876459368472) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 12885426234) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245099727) (lf 82472499068936) (lf 122610245099727) (lf 122610245099727)) (lf 3391803)) (node (node (lf 981870491076804746) (lf 109961632350236) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9076653868811560468630) (lf 119860189937736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904835916005) (lf 104463671476246) (lf 136904835916005) (lf 136904835916005)) (lf 3424633)) (node (node (lf 8265006124671624741008) (lf 8486466138791496826924) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687899719) (lf 1130496974085505032) (lf 56630687899719) (lf 56630687899719)) (node (lf 679987) (lf 7453277330577507614758) (lf 679987) (lf 679987)) (lf 12080021511)))) (node (node (node (node (lf 1106053) (lf 12214951990) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 1130525561656688652) (lf 15638012103) (lf 15638012103)) (node (lf 16577781943) (lf 11811717168) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537279629) (lf 8486204919017992585240) (lf 10537279629) (lf 10537279629)) (node (lf 26941055082509) (lf 8412580088802280210486) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038103) (lf 1130507971483648042) (lf 14967038103) (lf 14967038103)) (lf 3277079)) (node (node (lf 1237015) (lf 8264916049926136627228) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 15301640250) (lf 132504104607889) (lf 132504104607889)) (node (lf 6778806339) (lf 15570370568) (lf 6778806339) (lf 6778806339)) (lf 3227975)) (node (node (lf 6375612447) (lf 1080949679992946716) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 131955757547606) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1630361895557480490) (lf 93468823470106) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008889888743620632))) (node (node (node (lf 1089541) (lf 1080969473014235200) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1116991671687921716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198019) (lf 1130534358420930582) (lf 13893198019) (lf 13893198019)) (node (lf 2105581) (lf 1900612) (lf 2105581) (lf 2105581))) (node (node (lf 1433739) (lf 8412526029114077249560) (lf 1433739) (lf 1433739)) (node (lf 8707709974640019669132) (lf 9150548930943806783542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2040009) (lf 16845979722) (lf 2040009) (lf 2040009)) (lf 3162407)) (node (node (lf 7896026205551422750854) (lf 7084369465202851627036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 819754100241744018) (lf 109964048269376) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 127558718603428) (lf 7453223273088327909388) (lf 127558718603428) (lf 127558718603428)) (lf 3440993)) (node (node (lf 14966841503) (lf 819749694074175532) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421857) (lf 9150612004428334268512) (lf 106115691421857) (lf 106115691421857)) (node (lf 13503521126143398363182) (lf 8781415878990712094752) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 981870490002604060))) (node (node (node (lf 319495) (lf 14362402902) (lf 319495) (lf 319495)) (node (lf 15637733541) (lf 8486466143189543338036) (lf 15637733541) (lf 15637733541)) (node (lf 1695943) (lf 1130496975696117792) (lf 1695943) (lf 1695943)) (node (lf 3252619) (lf 1044943977952362558) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 10201022488) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 8855473083357955145782) (lf 16040468655) (lf 16040468655)) (node (lf 137453651968154) (lf 1130525565817438282) (lf 137453651968154) (lf 137453651968154)) (lf 3244337)) (node (node (lf 1269787) (lf 10469457948) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 1026926275271098432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 131407143526567) (lf 84672461881366) (lf 131407143526567) (lf 131407143526567)) (lf 3342703)) (node (node (lf 88521357631641) (lf 11543199788) (lf 88521357631641) (lf 88521357631641)) (node (lf 5570617411) (lf 15435907174) (lf 5570617411) (lf 5570617411)) (node (lf 17248952559) (lf 91270471270436) (lf 17248952559) (lf 17248952559)) (lf 981879286095626284))) (node (node (node (lf 7379382255801213173892) (lf 1117018061242564708) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 12080463924) (lf 58827831877675) (lf 58827831877675)) (node (lf 1974497) (lf 1130512369127571492) (lf 1974497) (lf 1974497)) (lf 3293449)) (node (node (lf 10403111059) (lf 8412724187497681911832) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 13422362682) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008928926708973726) (lf 87970057289736) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244351)) (node (node (lf 2214830107) (lf 8412697168098940895260) (lf 2214830107) (lf 2214830107)) (node (lf 1414162721943142426) (lf 1035937872572366920) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16175145191) (lf 122055857782806) (lf 16175145191) (lf 16175145191)) (lf 3539321)) (node (node (lf 2885984291) (lf 981879283881033772) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1130512367248523272) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023603) (lf 111061815083046) (lf 2023603) (lf 2023603)) (lf 100059450884103)))) (node (node (node (node (lf 1597573) (lf 119856096297018) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 8264961099116549947444) (lf 11611185315) (lf 11611185315)) (node (lf 128106595147913) (lf 1130491477466808342) (lf 128106595147913) (lf 128106595147913)) (node (lf 25233924214) (lf 15570698288) (lf 25233924214) (lf 25233924214))) (node (node (lf 6346382602072256233604) (lf 6641602569237720039448) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 105565330604086) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976533143) (lf 1130525563669954602) (lf 122609976533143) (lf 122609976533143)) (lf 3490073)) (node (node (lf 84022336846697872777953286) (lf 94568469331996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 136347495776314) (lf 3959857203) (lf 3959857203)) (node (lf 15369789635) (lf 909801896486141960) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 4228112407) (lf 131951865233436) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 8855446081551400173658) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1941733) (lf 108861986488346) (lf 1941733) (lf 1941733)) (lf 1116976279800709144))) (node (node (node (lf 2483134469) (lf 12886040640) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 8265006135112823734324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1941707) (lf 1130496975293464602) (lf 1941707) (lf 1941707)) (node (lf 17249018097) (lf 15570878534) (lf 17249018097) (lf 17249018097))) (node (node (lf 1695879) (lf 819738698957897752) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8855419040162426601526) (lf 3288719399) (lf 3288719399)) (node (lf 16711950489) (lf 138001460527166) (lf 16711950489) (lf 16711950489)) (lf 3309863)) (node (node (lf 153933305790472) (lf 8264961085922410414108) (lf 153933305790472) (lf 153933305790472)) (node (lf 20669964338) (lf 8855401031261475225664) (lf 20669964338) (lf 20669964338)) (node (lf 61029808365607) (lf 96766418878476) (lf 61029808365607) (lf 61029808365607)) (lf 3457381)) (node (node (lf 35736342749209) (lf 8264961094718503436332) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557105825) (lf 15033253984) (lf 106115557105825) (lf 106115557105825)) (node (lf 131957436235950) (lf 10737975328) (lf 131957436235950) (lf 131957436235950)) (lf 1035913685531148316))) (node (node (node (lf 1368199) (lf 1035947770391609434) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 119858847760436) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 137999447261216) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 127556905418820) (lf 3318163) (lf 3318163))) (node (node (lf 10805715081) (lf 8486367048604578218008) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 12214681654) (lf 12819226791) (lf 12819226791)) (node (lf 191321466421276) (lf 1130534363252768862) (lf 191321466421276) (lf 191321466421276)) (lf 3391797)) (node (node (lf 85231410240267290920763402) (lf 8265006121918684200988) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 126456722931776) (lf 105015642742935) (lf 105015642742935)) (node (lf 135805189808295) (lf 7453205264187376533526) (lf 135805189808295) (lf 135805189808295)) (lf 3482023)) (node (node (lf 106113677893785) (lf 8486367059599694495788) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235375299) (lf 16643981418) (lf 15235375299) (lf 15235375299)) (node (lf 16175177905) (lf 111061680865316) (lf 16175177905) (lf 16175177905)) (lf 819754091852234759))) (node (node (node (lf 614411) (lf 131948912394247) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 963870381587251254) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079569) (lf 1130496976098770982) (lf 16175079569) (lf 16175079569)) (lf 3244301)) (node (node (lf 12147990675) (lf 123155503644696) (lf 12147990675) (lf 12147990675)) (node (lf 12953460911) (lf 117654858416186) (lf 12953460911) (lf 12953460911)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 88521223397517) (lf 119857237147676) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058221) (lf 136352864600136) (lf 12685058221) (lf 12685058221)) (node (lf 136905372803301) (lf 8191210135125922136086) (lf 136905372803301) (lf 136905372803301)) (lf 3383707)) (node (node (lf 11476967587) (lf 1008900881645305900) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 1130534357481406472) (lf 127008023060679) (lf 127008023060679)) (node (lf 137455464104114) (lf 7453376409769309945894) (lf 137455464104114) (lf 137455464104114)) (lf 900819990092513334))))))
set_option maxRecDepth 524288 in
private def p30514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c327871507e93d5e0f88f1308221f742f985f90ad632f465282c31eae108c7b78f718526283a7b7cf5f1812304c5f18f5908a23cd27abc0d3019e108c5f141f188221f742f985f90ad606cc7748ca5197a108c7b28f311ed61104161862f1eda3d5c06a80d317d22f9c5fc81f10b222ea27b6c44d08a2333a7abcf5f0c5e3d5c6448c49199e3d642c886bb16322ea432b815b1ecd3d5e7b68f590d7e3cd432f8bf90e323d5a7b6c62f187a322c2c883d516322ea41fa815b0cc71c6c05486630d213cd635b86bf0c9e197c33787191e693dae3ee8f651ebe32f465282c318fe326c5f7845101a6110464e83d507ea1c5438c864f0cbe19bc35f806f000609027b4c6bb033a195c7b3c68b01513d9604082db05120a8c1334f359e6a01ba7b1c7690e2d3d8635f87330e313d7e02b805919113d761208f5b83e60a327acc1f904813d5e1ea83f49eab126c2064f538b2213342194f518c6a18c42fd85f306d60f341d04f4f87aa12341fc449f8c5e127a7a4c1e309f1127e24f84fc9e6f32ac74f8ca89e4f039c78ec50d03dd3ba60418ee88fbb0b7c3ee818f074a0ea41af86310c6a0f340c7862f0a123cdc0be8f088fbb32f47a48f1d1e263bc416f805f1e4e06a41d283a906be329460783ab05263d3422387dd01ce031a793c2df0c6a18c41e683a1074a0d2c1af81b7035e329403e8c291e4e097465d4f4d80fa0a4c06780069e973a7c6684f499e3a3c4c7788c949e8f1a5408f4f458c5e114c2848c9e9e87312474f8c4a9e6703b47994f3f80d6000408f4f238ef61b5278fc08708aa031a78ecf2305be020478e8cbd0c6a18c478f818f036e06cc0d781a9079a0e841a5825518523cfc6524f419e7602a279fcf311e4d3cce79980a89e7b1da434a4f3b8d2a3ce63b4868a9e4f2fcc02a82c301a6316c6218f27027603b4799c68d0a92047a78fc2df1e3e3c8c0408f1d00be32f431a8631074a0ea406383ab079a0d7c0bf8f2f051e3cca36dc65f0db53cce3178f330a123cde79b8c4d0342307279bc199033a30ca799cf3319493cd600283f49e673cc4223800701a6095412b8bfc800f0b0c31782f51dce1b4c003805500b2193c6128c2f0d863a7c13f859118613cc603d807d187d3c8e16f80811e3a18d4319863105623c8c1d28f1f079a3cbe04081851db510c638f84309e5b1de43494f239e4631c2795c08102e63b6a791cf2319493ca602a803b01a204ec770c06b01523b843374f23997a0b7c0408f1d192a07dc0d481af036606dc0c786350c660ac41488f229e4f30a465c805508a602a2791cc2900aa3c8c2208cb69e4b1d4c3534f23859201f4317844d0b2227dc13f86c50ca61a2405480d5187213346324f2187420ea40d483cc9e3f18d431880af01b23b4263acc7517d6104c63b4f1d840a0a3278dc53d07f13c6615f805701523b9c34583ab0cae0e8435d834b047d3bbe3178ee71db23bba0bfc17f1e113c5e3bc86b69e2b1dec3514f138c6a18cc788c2b50572021416d8f0f83fe0a32786c7790e291c8e351865b8ef61a22004c1610d461a9c329865b0d121c8c0548009085d3c2e0d482d507720e92355c6ab03a53c0607680551e013c263178f07810605b276ecedd02ea020460d4f0587520b541e64ed58bf617cc02e805f06d63b52781c64f0cde01aa780c6870d121a2c32786530cae1aac351869503a6058427181209dff06bc7674efd81e204ba77dc7530d793be608f806b0d261de43374ef7808a3a2a778c0851de13bd632f86be8e971df43a54ef38d7e02a432f868e9dd318bc7744ef185b60a22777c50919bd3bb60418ee89dd707e411f4ee981ee05c2773c2f51dcb02a4771c6d31dc31de43434edf84c20f3276ec17302ea306c76dc04b013d3b66317844f08963b5e66a8e9f19b53b5605d80bd07513b4e057875d81620ea2333c6670eb93b461e683a49d9f18bc1d1c08302e10e861d180c107413b3617185c701860e92765c6330c620e6c18985e70dd7116c2e3466b8cd61baa759ceb30dd9081e10382090bfd0cee108833a9d93180c30f4eaf9d5e1bb2763c31f1d8b188c19f87298eda1b7e3be86de8ccb1dbc3328703075d19b6394866d0ed6188a761c60907de123a760c1b71d6a0e9275fc63f1d7b16243164ebb840200d275cc1cf07613ade1d883550dff1bfc374c77f0dd13ad606284fa9d671dfc36e4eb1863a0cfa34fc11d06a919a6334869e9d5f1dfc3b54ead8efe1ca2370ceab0bfd0c5e3b886e086070c5c18180c69d5700bc01885269d5317e473e4ea785e6072c1d94ea585b20a1a751c08503fe0b6c143428583fe0a841424ea1868a03d408a4e9f810e11741ed843c9d3b0de41a44e9b8d6e3a663bc86d29d2f02bc05984f89d2b0dec31e4e938166030c0f44e9180b6037c747c14f00ed15263a98696840710242a485510bfd080610082030bfd3a36030845d080d3a2e02d80e702aa108c03b41f1898a142474241eb83e202bc0f54e8988b21202743c2d70b89143e287863c9d0b2fe42668bfa9d0708c429d44f78c9218f2279c4f7018613ca284c1ab0a12116427c4e8180b6115c20c84089cff0e0c31e4e7d86fa18f273dc2dd051139e6310852f1cef1db439ec77d0e7939d62d1863c9ce718143114e718c0e188a737c5a90b5602a2736c2ef0ba139ae192838906e539a610282d904a1) (ReplayFast.packedGroup 6 0x12443e4f8b88b617e42f98f898b8e170c2bb85669f0f116c0634ecd857a0afc63f4ecb85ce07c417186350c623b341e681a90752093c2df85d31d953b361d0824f1d993e162278ee49eff015465082bd1dca3374227844b17ee3dfc667465f889e112c32f4eff81e63bfa76dc0af016a3b6a32bc657183a064460f4f838152196c3624f818ef21b0a7bfc62f1d3e3c8c61780391efb04ec0354f758c5e327474f8c9a9ee33c8c01c808e9ea302a42dc8eea9e9b1da435d4f098d5e3a3e3b48672989f18bc22684510cbf322c74f8c888c9f01540548f3b024907c63ee8cbd194a07c4327865f191618bc74f8c8908a2308c2fd85f306d63d441d081a9083e0eac06282db1e1231fc7a68c4e8cbf07c465e8ca505861f7431785fb0be6015c76a836b1ea20e84769841f016e031416d8f711d3e10f400f8031079e3bfc7ba8c2f185a309422885411eb21afc32f871907ea10442098e8f17c93dd63178e9f0756325465a8c4308a206647a68441181d3dc63278cb68ddb1dfc3764f6b8a82334a7b4c079052e024279cc0c307512e362a0848d17193c8e3178e9f1e713c6606a80d317d13bde39486208caf064c0cc8c388ca71b1479182f68c9f07c461487dd03e23d4420f80c5035217cc2fd836b0742194c0cc81a10c5e310c3278cb88ca71f740f88f51083e0b6c05b85f30bf60dac1d083ab03523b4c32b8cbd089a01fc65282c30c5e32547a68c0f02fe310c07685091972133432980d31dee2fca329c1f900ae3c64054828f05221a246388653009a1a8c04f817302c13d260238e909e1318bc0cc81a1187a3234327cf491e11107e2fd85f303520dac1d441f18fba32f40f8864f083e32d42a08c829ecb322c2a08cce8c9f193c32b4f558ef619f2772cee505ed313e2208c088caf1f74641464f997a1f740d98ee903e2313c76886571e6218bc3278e9f196d193e65e854103f2015c65282c3199e3d547b2827f0d861b1432786530da61ae4775834b07420eac17a80cf1e713d9665e8541194a18bc2d884411e26304c4fd89d7019e056c78c4f55997a150465282931e7311046094ed18c5e30f462585411d3e3122627c1b31dd207c429e87dd197a3b4461e8541189e312402e841708ae3d52768ccbd0cae1644265862f1761195e0d98ee91e6207c465e8ca505861f743178c7f187e015c2a08c9b1d3e127c7688c9d193e11340ce84cd01521a1c344868b0c9e194c32b86d30e3e1aec79c823f06960e841d582f90b4e2ec279cc62f0a82326c74f8c9d089a218243fc0dd0863013404f41f183663ba465e8ca505861f7431781f11d3e127c218841f18fe327c61f8c9d08a606cc24f8c9f099a067403f805710fe02a4768c0c901a62fbc20c8f5690ff01fc02b86890d16194c32b871f0d760904430c013085d107e04282db05120a347b2821f04d2107c78981b300ba18d43198631008a035c13180770562052c16d8ed0886306cc0f8849f1dd232f465282c30fba10c443f8591168a30f44308c8c968b01f402b81f91eb209fc35c89f78ef61b12430ccbd0fba32940f881b3086221fc2c8844d04e601f416186350c6618bc2fc85f3033a13344308ba913ee158c1588263168a02a4345865719061aec7ac4b4581a62fca43fc07d0366127c3178e9f1dd201746258c8b19ae06740fc84531e32032406a80d3019e318c5fc8c150296011443ec41900ed10c603e849f0c5e3a7c77482c3051e0a44149887d0b920bbc17884311896322c66b819d00ae3d642298ef28b733ce435d44318c5e11342c884310b72015c7b888608b7311342c884310c6a18c43178f69010216e432b86bb1eb230f46358c8f01ba115c266804d082e12045a2809f0ea3078c1e645b98ea216e2218c07d191a015c7ac86b91996194c1e9843090fb127c77482c31ed611342c885b50ea2195c35d887d191a015c7ac487d8c6618c4317887f0bce15dc43e8f75175121fe317887f175a3dd67ac8f71899a30f27b5c293051e01f43178e9f0586305464580571eb21aec32b868b1ed5127e231849e9ed718bc74f8ee918960b0c06e8457093e335c229819d015203547978c6283e31f742fc85f30ad63dac0f88b1b04ee2f5a7b7c509079907c60f88f6b00fa1f747af81b31dd232f465282c31ede30f40fc8f590d72194c362827f0b2211046254f6f8c6a18cc7b582731ede0ac40f8807d0fba3d7c2f985f90ad632f465282c308823db47b88c8b03f23d6435c86530d8a09f43178cd91756098c0ad8bf901a63c627b8c62f0b22132c5d44f6f8fba17cc2fc856b141d07c67b587dd1ebe17cc2fc856b03663ba465e8ca505863c4c0f88f6f1ee201f46048c03180a3d6406a81911de53dbe2288f71182507c60f88ca5197a18bc7ba8f6f08a611442848cd09eeb032406980cf1eae2f8a7b7cf131ed61f742f985f90ad6329465e8f5f03663ba4161862f0a123dc47b4c07d1812300c60b8f691eb13dae3ee8f5f197a32941618f751eca31fc64d8bef08a2034c7b58c0b1eee3dba7bdc19102ea02a40478f798d0e1de433d4f6b9eea1f747b28bef19363dac7bbc41319313d9604282db05123d947894f7583e2038c7ab4f738102011404f4f5780ba011c0a3807683e31f747af8cbd194a0b0c20881f11e263bc47ab8c0b18fe326c06784511ede108c5f74f6f80723cd403782410cde)) (q (ReplayFast.packedGroup 6 0x6940298f2918ae3df60688f7c9ff30b3c6514f2998ea1c5c3b4868b034a063c03e8f289eff16447d98c68820b31d438b87690d163f740d281af031e3254082807d1e5231ca082c1af1eb63f7464a8c750e2e1da434587150ef219bc33d834b02ae05b40d281b11dd2063c06180c10176018c0fe825104a6095c0828cb700fe164465e85c30aba17247948c5d1ff2329c06882751efd3ca602982c718b603440544c77875a0be2082c1b11dd2030c060862f0bf217cc74f84a10ac2170c31886330be618b402780c3016a18d431785f9087a1104239847700620ad4299816f046e04142614c759eb6400c7948c7504ae32ea63ac0c3016a014c031862f18f23a7c21e8c77079e123463a83f29e533d6c02981af0696400c78d8fdd1e52325278dc0c3018202ec05a862f19863a7c21e8cc100660f3c2468f1b04a13ca603e8f5b034a063c1638f2918b5400e7ee815702da400c80ac5911929400e1a58f5b00a6400c80a853d1e9e32f42ae8cb4a02b030c06080bb04a2171c0fe8c7ca00701fc7ee8f5b034a06bc0c780c3018240542e3807f1fba014c29e8f4f0aba33046309003193540566648c691946400e1638f289fff030c06080bb016a014c3178e9f087a30bc01983cf04a230b429e8fc788260fd27adcee9185139be61a87fd818603042a785c6814b06940d881af1dd2063c0608053014a39bc60f8c2b186603441658ffb0ffa3ffc054868b0ed21aec06080b51dd608fc7ad8c248ffb3ba40d78e6f18560b2c0d28c1f01a202942fd85f304720dbc0ab816d00a618d431883c9184e0eb43fe90029cdf06940318e6f1f8e40360688f1918b13f1e05281a50362063c05a80530c5e40341659011027631947c780f3180a05bc03c817320261afc3998fc6a027030405a8eeb047e3d6c62b501180a63cfc39986bf047e003c0018ef89cdf02940d281b1031e030405a8053201a0b2c8088e6f18ca04ec79f87330d7e3bac11f8f5b193d3cfe02986770d323cfa808c1a501a2032c7c78c049cdf403416580a5031e030c06080531cde1d4c34686bd047e0914005853d0152171c807c4531db139be80682cb014a3ba40d785fb0be608e41b7815702da06940c780c30182014c8079007102a404418485c315c231a42d38e6f0b7316e41225011951e3e5c4e4827718ad403e0528ee9035e17ec2f9823906de402a806c0a51dd206bc2fd85f304720dbc0d281b100a618bc7c88c5d198a034409d806b0cea1d4c8038ac0a01718bc560500998c63a7c63050078d621a5c0c780b500a618bc09d811f024603ac271816f02e6074a802c0a9072e40063468ff78ea61be2629cc57053a314a052c0a502ae05b40d281af1dd2014c31a8631183e30ac06882cb20020f247fb83ad107a400e77481a5183e06bc61583ad036230cc7fd818f1dce0a3c7cb8c2504ee2bba800cee9036230cc7fd81af18560b2c0d28c1f01a2063c06080b500a618bc7ff80a90d0e1de433d8f8f180200e4079816f02e6023a781cf030d0d3ffe03e8079184a3ff67f38c009ff718bc225844f18623a7c61740a5834a06bc06080b500a618bc1a78f9118ba034409d806b0cde19c43bc877b0d0e19f47fc80a5057e0b146538c971f2e3f9c146828f182200bc046817302dd3fe60d781a518ba03440d88cc5031e02d4029862f1f1e03cc608816f00f205cc054844b089e3dc46614ff7994e0d3c6134ff585aa3e6a32dc0150152196c3284ff38e661b2a637cc6f19263c3e0428f0e9fdb3fb4628429d83fe0a727f8c0c509013fbe02e81b5092e04c27f6c37119451c3e3b4870e9fd707fc15a4fe985a231fa38dc6fd0e353f9e040829f05113f962238c4f19220b5c7f1c5d50b853de67bc80a89fc31a24054472386e202a4391815e82ff03440658c5502fe30227efcc9306e2329a7eec08505b13f6e7dd83b2981f05cc0ba8fbd181d0a76042829d05153f6678481d09f4b17e42f98fa49fab014c0658fd49faf03440658c5918a63ef46024fd5811a01b47e9ce8f0cfd3f46076811e9f9f0dc413e4fcd85aa0e927e5c07d04f93f260d7836e9f8f1a3c34180a90896113c7b88c628ddf1df43774fc580a603440c981d1023e3cf43574fc38ea61b227e0c08d1f7f1b2c39986829f7b020406d82a708613eee3b7870285b3081416c828c9f73104c6234fb78d9600547dac7330cb93ece2ec85c28edf1dc43b74fb18d1e02a27d7cc451dd230aa7d6c31f067d3e9e1468c969d330eac7d38b208d871b0c74c82f49f57015c775823f1eb630fa7d4c6bb047d3e9e56f838916c53e962b1856708ca170a0b6c16d16413e8e12983669dff1ca419e416d82da3bfc621416d82da32ca7d0c31f06793e7e661844d19913e5e0418f969f3b3e347cdc1af07513e5e1458289005e0304767416d98860e1c7cb838916c618bc5d880830c6a18c41e381a502da078c26c8bbe9f331b9c38487771ce13e5e77483871f2d05fe0d2817e9f2f17ec2f9836915bd3e562898e789f273cbc1e64ee9835a3ba27c7c0830c5e3e3a7c8c0830c5e00e46088f8f81e606040b74f8d85c60b540f84f2f81b23cba7c5c2e308b6174c2e14f21987e16446254e859d0a2f9a765c62f0a1121f617386350c6207c41718f211d960b9c0f882e31daa18d42fd85f30c620dac0d983a5079a3e2c23285c70a9a09bc13480df0296) (ReplayFast.packedGroup 6 0x2ec03190130d7e1ccc347865d0d321aa40548fd1024a058478c8065091612340b98c611fae10540fa8407079e005276dc18f0186030405a862f1d3e10f46308033091a0a340928c570d2e0b1477d8eea981f331420f8c6483af320c0828117014a17ec2f9838706de075c0ed8cb9102b0d3c16581ab01da063c029862f0a0a13cc24581250d2e1d4c35e901283b731340d58c3883af3a641a7900b05960e1c08b80a509c206e40eb80a5031e030405a8053102a303c24684e71892076c054868b0ed21aec7d54c0f902a138408b80a5031e014c31785f31572128474f8c4b0896076c054864f0d16003c3b48fa883b718bc74f80a5018602bc06080d3019631046018fe70a1a105479084810bb231420ebc387022e029427081b92016063c2f9807b01da2a3c0ac894903ae076c4668acb09c6139455c864f094201a420a8aa88d2718bc80583891615048e3178b48820b041476d8c830c62048c1a583a10c6a06ec1e681b702760344052818f018602ec0298c43197201ec0768c0f18e200ec0fa8c4f0cde1de43268693002a04841e7848b091a32d420a8406981f0294621807b027603440c78053053a303c64a81d11e020b1435880a90ea6112c22786811ee232da627c053189d3b6e082813b01a202940c780531e7e3b6c7948f41188a329c0768fd11f8a1a4c0b981750ef23b34608866f00da3ef401d8c729e83063c79f8edb0276034416590109db73cfc0dd8117014a06e4082813b01a2063c0608053187a32140768fd11e823f1434a8c0902e61da437b8edb1eb631fc1638f7d86e20e4a79fcf3f19053d6e14780531fce0a8c6408c6b058200ec17a806b1e8f3a3c36b4f41814a30f403d8105027603440c780c1016a014c0ba81d102fe1ac41b8875318fe1a04144828f007202320bfc0ed00f605fc0af4f3f869e32ca082c3ab020a0d2c1d08c83069e3be476680a5188a03b403d813b01a2030c05a80530c5e3d04036866f0ef2193400a83cf087a3cfc6614f41807a32fa79fc0a5188a01ec068805300da19bc3bc864d002a0f4c65f4ef9818202d40f981f91f4d3b360dd8117014a06e43178cbf0826330424a867d8a0a13ca038c05300e105fe31786a50d461da43bd86950d5a04840e9848b09fe13ca082c13b01a2045c052818f00a604140918c3d00f63f4434986970ef21d4c337868d02fe02a433e8c6b189f00ec035467d81a202bc05a805300d600dc01c8c091f7a027c64082a31d99090e01c8ef882ff030c060862f0bf617e42f98c4f0cbe324464685c7036e0dbc642900b075a3a642158c8119163f9474f8566824704ec06880a5031e3ca40918c41048630ec14e817f187d090e09d80d1014a063c06180c100a607d48088f3f059a1ccc62886bf0485048e0c78f29024604ec06880531fa21a4c3bc866f0cfa303401c806a9e5304ec06882bf202119f6029813b031e3f4434b87530d7a1a4c3bc866f01a2030c060867d202201ac1668003007631f4121c2430a7a171a77cc175011931f6651829d18f919f609d818f01a205fe1629010820b041431a81bb014a0634091c0530276063c0918fd10d261de433786970ea61af409d80d1031e030c0608053202201ac15f82c5059a000c01d8c6f04863f9c29e85c71945048e09d80d1014a063c0609011057e0b146208fe7187d041631a81bb014a06340b9813b01a2045c0c78053187a01ec0768fd10d2e1a543a987690d1a1a940af8161020a1104645410580f6063c2fd85f3099a32340db836f190a3a641c5842b015102960c780c3018202d431785fb0be63ba40d781b1034a02947ad810502460dbc0bf8c85191a31547948f7d18fe3e5c146828f005e00cc0b7843d02e6322c03f867d075a402c64090071fce1d4c6048681011919f609d8f2902fe074435887530d023e3c0468c088247030c0608fdd202e19f463a81228cfb01f403c807f181609d62208c9c82473f740828f5b034a06bc0c780530246325c62b80d1027619f4054868b04ea1da40008f468cfb3f7406180c1059e0b046518fb3192509d67ad81a51fba315c09d80d10cf9048e7ad81a5024604ec62d412384ea04147ad81af031e014c09180011f22047c1638f40824709d40828f5b031e02d4029862f024605bc0758ef884eb069403180d11e32032c13a8c58824706940318123201a06bc0918f03031e3dfe0298ee09e070b1c15e8ca6824706bc0c780c30182014c09182750cfa02a416382c91f66332233ec0531e0509d60ab816d034a030c06080d1180a11047bf8c62824705cc0ab816d031e014c065812304ea3b82091c0cb202e04147ad81af031e030c05d8053011a3f5433f867d08221da43bd86950d12048c054848b091a0b1c1648cc1199215742065017836232e2082c1b1020a32e2801c55d0b8d04167ad80a5034a06bc0c780c3018202d4029862f020a05fc6428c550276197c7948f7d18fe3e5c146828f005e00cc0b7843d02e6322c03f90030ef619f40468c091fce32041d682c11dcd400e34486ad01520e3c0e84f7d814a3ca432f8f5b034a315409d81af190a05fc0c7805300fa0b1c7704f2980723e3c604465f8c5e197a082c0c30182041463ac453089e3b642e3855d0ffa334a082cf5b034a06bc0298c750e2a1de4337810500763ca47be8c5c9e53041401d8c750e2a1de43378fdd1eb6))) (q (q (ReplayFast.packedGroup 6 0x3b4405483ad1dc73b8c17c4eef818603042e380b50896113c77783ad1e3207cc0fc828d1ee93bbe657854d19513b4606180c10486170c66585d3195d332e06180c11f65019660280c30182090c2e3853d03ae069c0d9824500ca063c0298faf18ba3be4662807b01a22054629c62f0896113c6618c479d3e3302602c0c30182090c2e181d7036602d460282cb057e0b1464b870b194d301606180c10486170c0eb81b3016a321416382c118fe3204385c3090511090e0eb81b30486107e20f82cd059e321220fcc9105963322121ccbd180a075c0d98245014a18bc1218c8d198a313420f8c9f06e21c2c2268451107b3d2c66b470b883e327c0fc80a5189a01ec0c780c3016a014c31780a90d121a2c3bd87690d8a1c5c141859119ae3a7c21e8cd1079e15047e38cca883f0294626807b031e030c06080bb016a014c317828d006607cc0ff843d18f6335c01d844d102a02a429e85410d0e33443bc8500848730140eb81a70366063c02986350c5e18c422982430792107c41e807b01521a2c3b487170e16311c62a8c851916314c6404c6f875a2d22623cc470c6218d40d981a70792030405a862f03e607d477c828d18de315c64e8c53875a13345a44c4788a6063c029807b01521a343a987310d161da435d86310c6a06cc0d383c9102a08fc2a0834b1da2314c6238c63099a1a4a768c53d08a6063c06180c1017602d46618cc1192e13341468033081e122c2754c53988e0eb46138692988f01ec229862f16923cfc613c4cd195520f6318863503ae06cc0d383c908a602940c780c1016a30f46228c39188230fc1d6828d107a07cc79f441f8c6218d40eb81b3034e090c1e48453014a063c03e841f187a311461c8c4103f20eb479f424388a63014052818f018602d4029862f048605b461e8c271e6230fc79080a90b223a7c21e868b1da231241e78769188e1c5c7e34c27814a063c06180c1017602d4029828d1fce00cc0f98c0300f200e405488150d0e14f42a08779189214063378efa8487114c60281d7034e063c06080bb016a014c03d80a90d0e1a2c34687790ed21d4c33787170d761cc420f870b048631546318c5718a613341468c4f09d600bc809813909160d2c099424388a630140c7805300f602a434587690e2e107c385868d0ea61cc434387790cde19ec06080b50a02309c2668c9d05123f9c14782431829309e60281d7034e063c06180af017617e42f984eb09d2122c27f8c271936105462fc40d0902178c2b14c27814a030431a862f1fce0a740c6897f038e05d46278c068a03114c602818f00a601ec054868b0ed21c5c20f870b0d1a1d4c39885f90be60fac2b58c271916133428084e8984f114c0c7805300f602a434587690d76030405a85411eba304e3178c9d099a2eaa385c0c3018202d4029862f085210f401983cf051a326463f870b1ee9107e2298c05031e014c03d80a90d161da435d87170d121dec38f86a30d0e1de433d81d7034e06cc06180b50c5e107c74f843d079e11046138eef18be304c0ba8f709ddf01ec6438c09007a05d40474c5f80a630b62a08f58984f014c62a8c6118be1c2e2a08fc6883f01ec229818f083e309c66184cd0b221c2a613c62f06e2131c585441f8c5e107c62e4c0583ae069c0d98245014a030431780d101a6032c61c8c5d18ca31a462c8c051fce110462b841f98c60dc42c884cd160d075e1228065014a063c06080b500a630746118c3300f6075c7fd841f184a0a340198c2d186e0b34777881501a6032c7fe8c269ddf030c05d853d0a8230bc61a841b081130b603280a5183a091461980b50186030420f8c2518460a247fd81d700f6063c02985c70b8614f438a8815057e0c2461348159de6090220fc065048a30cc7fd8c2303ae029460e807b031e030c0608053058a107c61b85c70b8614f412086bf0e661a3c054871581a61764613441f80ca308c1228c331ff6029460e862f083e30c4266859117611c2e21a801102ee058220fc0c3016a014c3178e9f087a30bc1e78541185a00f420983f50e2a1de438583e6872f030c0608fe2848b01940da8c2883af030405a81f303f20a3461240658bf617cc08b8c8303ae107c1c3836f00ca0d3c7c882cb031e014c7ad81f5072e08fa082c62f089a11448044065820a320c0eb841f069e045c2fd85f3070e0dbc7c882cb00a6034c1228065102a3bbc66f4815869e20547c84eef80f60b2c7778c9f06e22a3a777c18f0186030405a862f051a0a24019828f087a3b9c2268cd680cb014c165834f01a609147c8807b014a063c06080b500ca2a3c777845320093c0680080a89ddf3bbc7f6828f0511091606180c10b8e170c29e85c91e0209127c8c2cb014a063c06080b51f560e5e35d87690dee0e5a7adc0c1151e0dc46378c95053a31c220fc41f19653d062c88c969e7f0b3402980d301521a1c34587790ed21b4c35d82f90482169c5b14f19857e030c06085c70b8614f42e482411e033a6c17c441f8182045c082841f18b5303e1468c5683af041408b80a50182075c76d8c0f188a107c61c4edb835606dc62e4c0f8182045c08281d7181e0eac76d8cb29df71024208806e8ecb1df43b285f09db7320c08281170186030420f83a10696019415f82c5059a316462b8c691de20c242e1406580a603b476d8c63099a112c03d818f0186) (ReplayFast.packedGroup 6 0x12843178cc518563324608848d088231245c047fd8be60fac250862f184a327c13ac48d1705041674c81ab0be6069c1f584a10352001c06580d300ca3f7413a8c27180a0dc408287fd099a31ec6564105820a110460b47fd8ffa335a63dc0651fba001c0658e99035609d40d48c0506e2069c61380ed0e2a02840528f3107aa133466f85911cde094c63d4c05998a30442668c04984f31dc2208c0084eb327c60584cd04e91c5674c81ab0be6069c1f584a10352001c06980651fba030c060862f0b861c5461385d91fbe32b42468af8984f001c06980c30182170c74c81ab019617646068cad0882309a74cc00701a2316a737c053007607dc7db828299a73f7464a4ccb9d3e330c219c591086531a66348cc91dba0dc41478165001e09f2348c691015131de61984cd186131d666f84cd18e530fe3b4865483b7076c61f4c738c5e3b5a633cf75099a327a624c591198530fe64b82c9199130d605486870ef219bc0374c2180a604ec090400780ca001c581c25b19751ff627085f307d612843178b0b160613342468c308fbb01947ee80a50e2f05b47908c50886b164421a46f98c5e13344bf41db858e3fe20ebc03d082601ba0bfc2c706e200440098165085a0a0a003c007194904162468b02800f02940328fdd1e62063c06180c1016a014c31780070b8e170c3fe853d0aba172408282c102fe069c0d581d701521a2c3b4871703b6337461a8f4f091a33641fc83cf0879076e05280651fba3cc4160818f00a602a4344877b0d4631246688c9b185e0dc407681651dca13341498f23199d075e669844f19b905fe00380650ffa05fc6334105800e01943fe817f18ce001c03287fd0352331a003c17f014a01947ee8f31031e014c3ee839703ae076c0328fdd0fba05fc05286350c6232f408280071872315c1e4824586e22bba082c44d0209001e05280651fba3cc43ee8397031e014c054868d0ea61be40ed8395034e32f464a80a500ca3f74798818f06e205b413b800683b701947ee87dd072e05fc0528f31031e030c05a80530c5e09140ed8c5118d23fb40d381ab186e337c0768ed901521a24345877b0ed21a8c38b8165099a336c74f843d19aa0f3c24683f3082633320edc053014a01940bf87dd1fba0e5c1228f31031e030c05a862f18e630fc2c8810501521a2c3b4871718ea30e40ed8c4b034e3a7c21e8c1d18920f3c2468fb907e50416317810508a6308263ac3710c5e2c2c0bf80a500ca3f74798818f00a602a4344868b0d1a1dec3b487530d461c5c37c83990696316c0d38c7501da136c0af4c7580ca3ffc6184c3f9e62063c31785f318ae30fc7a281a7035602a46128c9f0d121a2c34680ed0ef61da43a986a30d2a1cc463a8c9d1eea3a7c24684a1024a0e245814c7581da13340b084dd09d131ce798818f0c5e05b474c834b18e6315c7a281a70356309464f80ed0c9e12345d884cd1ee931ce1b88b20984311440d5883c981f3a7c66b4b6789962c1a122cfdd1e62063c0ebcedb18ba31146648c97198a069c6298c2b015203b4344877b0e3e3d4c0c78c5301521a2c3b487170c5e330c78d8e9f06963304246864e82ff019406180c102fe170c3ee81d702fe019406180c10b861f74318863503760f245b38c0f1fba0e5c0528f31031e014c317863318e630846288ca31fda09145738aeb056a3b9c215844119b5308605280651fba3cc40c78053184131ce05280651fba3cc40c780531992308677385a916c5303e1778b6305de2bbc0328fdd04ee32525b3c6310c6a06ec03280c3018205fc2e187dd07922d9c0ebc3ad196505fe0dd80651fba18d4318863303ae303c3ee85e707920e5c0bf82570561301e09d8fd093973db466a844919b505fe4e585c9014a01947ee8f31180e31d40bf81b5007230841498c73188a30ac76681751fa931ce1d689e4984318d40dd80a5011206340328fdd187e325c0ba83ad12d5301e029803b00d619cc3b486d705ee31dc1488c9682ff01947ee80a5031e02bc0298c75036a332c6108c731876301c7958c6d06e205fa665c25700c931d612b8c7a98531a1c05449cb939606d465c4c0f80ca1ff465d4c058882330a4e5c13b185109161d683711395075e03280c3018231d42e480a500ca3f74798818f00a618c431981d70fba179c1cb8fdd04ae09120ebc0a500ca3f74798818f00a6075c1cb80a90d0e1de43698c7719650e5e78182c1192d09160548ee50d0e1de43698c77192e0a4463942439dc602a20ebc065036606ec7ee86350c620f341d0834b03ae0af464a41d7814a01947ee8f31031e014c054868b0ed21a54737813b1fa2310a032c0a5031e030c0608053048a075c0d981a70486170c2e48c0500ca30f462a8c85191a197c03d80d101521a1c3bc86d3072e31dc640439780ca090c1cb8c8e80cb030412181d7034e091405a805300ca303c63280d1199632b41d68f1903e607e41468c9e981f301406180c10486171c29e81d7034e02940c780b500a618bc6078c3901a23b44777828d006607cc21e881500fe312a777cf31187e07e440a4ed18c5e112c2278f42981f301406180c10486171c29e85c303ae069c0c780530c5e01ec7688c0f1dde2054225844f20113bbe06985d918b1303e06080b503e607e46074ed181a201ec0328c050186030412185c30b92063c0298ccb1dde)) (q (ReplayFast.packedGroup 6 0x3f74664807b00a6309438a82c9186202a421a8c479f121a2213ac62f04e9076e0bf82d31fba332403d800700a6311c7d381da988f05fc1698fdd199201ec003805308b6076e0ed80a90d121dec38f8c47192e32f438a84351985311e03d8053015233243178c270d121dec38f817f05a63f74664807b000e1c546238c9c98d302a47a5868898c321ac0634c07985e301c630443587aa10d2632c62f1615317e6608ccb1979311e1ea842e981f066c0ce8cc490bf3324280c62f184d05fe00385fb0be605fc16a83a906d6217c28082d5197a403c22687151396127c66b485f82fe0b540038ed5199218bc607885f01d21c547d380c7191632f404288630b2231fa42fc17f1992303c7d38cbd05aa001c76a862f10be32d474f80e9196e031c042901510c5217e607817f05aa001c76a8cc90c5e17e42f983eb193232f42b5854110be03a40634c0f82fe3c2c6238459181d311e62384571969316e7858c5a988f116c65e8c83000e05fc16a83a9069601ec02982cd0a8216e62dc80a8981f06740c88c6488670b14775417f999218bc0bf8433088e3e9c7cf8c5f188d10ce0bf8cc900f6001c029862f0866331462e845903223e9c27e841f18be122c0548cc10d16127c3b48c2b0d2a3d0a219c17f01d2332403d800700a618bc0ce8c0f1f4e107c65e80a90d121dec38f8c5f1982018474f8cc318d2031c168843298d318bc0428f4110c5317e65e8f531909303e0bf8c85199218bc2fc85f308ae116c7ad8cc082ff3324003817f1dca111c3178501201e337c228844d181e0c3a280c4471f4d05fe74c8cc9000e18bc7c8817f01d22c2c434886b018e0dc47f4417f833601ec0298f911f4e107c054868d0ea61cc4344877b0e3e1a1c3bc866f199218bc63483eb02fe309c3178e9f07d601840cd807b000e31f462f8f7505a2140263ecc9f01d23dc262fc06103363e9c66485f90be613ac274848b09fe03a463e841118bd31f6664807b1db91be60ba86f882ff066c03d805301521a243bd871f0d8a1a8c6648c7d02fe31ca634c41f1992001c31785f90be615ac1878f4f0d121dec36286a30336332403d8c7d01d20dc40fc816304fa31a414781791e5e306a7d3c2d71f653e4622d841f1f22115c3854f91833601ec02980a90d1a1d4c3988cc90c5e17e42f983eb0ad63e447cbcc8d09d62eac1f78b6f0842323a7c8ccc90c5e3d3c0cd807b00a602a4344877b0e3e1b143518cc918fa115465b817f82fe10ba7a9c62f0bf217cc1f58f529f131dec38f4f71810a0b440634edd9dba10ba187c62f0bf217cc66a856b17562c2c5d888690b4e0dc45d98c9b05a20c3a7b7c05301521a1c3bc866f00de000c40a430f810a0a2418780c69edb03940f444338866325a385c0c50172332431785f90be633542b58b0b17622eac1b885a719361c2c5d94f5d98fe31e46044f5b997a3d4e2b58f4f8a822eaa7a5c77b0e3e10ba7a2cc1118f2325a7a1c0ed18413cfe65e82e3000e0e9431786350c623dba79dc0a91e76048262ec62f18b93cae2fc85f305763e2262ec50918b9195e0ab81910cae3174791c35f07513c86317843d810e10f278dced5018d3c662c88b209df70d3c77cc59115113bce6518c79183532662fc85f319313bbe170900295d70eb45754ee58c5e001c2238cd08147014c0514ccd833601ec6664ee388c6119c66a4edd80a600140374c9985ae170c2e385d50acd2566317845f000e13e4214838702ae18d43188f75193211442098ca30882009c28484711816063416b8c57079205d464983ad12b13b6e22f8ed9800e3b5e3178cd09da33f7412d8ca09d9b001c3178ecd1911321e04286870ef219bc029828d03fe31ac01d806f0826321a766c4631d37125427e4cc999923a66003862f08b2334263ec68b0ed21aec34387790cde328c04282d919220e1c20f800700a631f416881f5189e0a3411f8139004a00bc1a5834f025e30da737c5c70a9e3282667c3eb0892333a66ec2dd01493366317800708ce334628284f8999f019464e4ccd81da0d3c3274cc9898e32e263dc541163131e61688fe698930a4c6064c4186960ea238ac0870c5e115407487150879075e0298cd503ae3332606c03901211cbe66d85f90be615ac7b28b1a8a03014c04282d9051a322c012803303e607fc1668c79015200ec34388150ef214f42808f64804f021c230862f087a009c39785c297030be474d8eea8fbb034c0658c0c814b0214146802501491cbe0438104814b18d4319808505120a3406381ff01491c5601380c6820b11ec06340a581ba0ae2051c53d1029019622d85f90be6021416c82dd1f11001e06080c3014a001c06980cb00ca310460184411f661f72032c7150c5e2c2c74c81a90186019400380d3020a028c1b88cc11fba3f7c05784150a1a12042f18cc68147030c03281051fba02ec64d80a3082a10342aa8ca08147019400381051fba3a640d58c9f034e30940768c9b0e2a028c0c780530c5e122c27584150e5e2dbc3b480690d2a04823fec5c3200617646544715820a3a64061800701a6032c7918715199e32ac05784150a1a12042f18cd88e2b041474c81ab099a334400381ab01a632b406180af082a143424085e319b9041674c81ab0352069c00380cb00ca3f743178715020a1ff45c08c2786e22c2a602ccdf091a30da5c0c5f307d6) (ReplayFast.packedGroup 6 0x28e00280cb1e8a3b4400280cb1eba009c77980071992032431785fb0be6028c7a9830f00c221ac06382ff06ce048a051ccc9004e18bc2fc85f308ae15ac7a7870a804f116c7d3800501a6332465386350c620e5c003845b1f4e001406980a3194e0dc4664862f01921f74040881d018e0b8421a400582fe04140f88105000a111c0bf80070b4a0b8c1d283a90b8e170c1d5834b0b92075c013824f014e3cfc121854f0cbe32322a7c0531701090e655844b1959075e17185a5000e075c0138c9d08963cfc64f4105999218bc1218c27020909d61d68ae6820b0014082900f1dca3312082c243000a111c003827500be3bbc1708027020a33042248cc2820b111c2e18007199218bc1b8881f020909d60028447000e18bc13a854f18a6331474d8cc08a9f33240bf84eb8c6a18c41cb84358bf617cc1b34397878a048a13ac2750486001422380070c5e113c1cb8cd119890e5e002844f089205fc66483711dca09cc31a862f0c66335c22082b5182e0a4c4e74275800a111c0bf800704ea0b843fe8027089232aa13ac17f194e001466480070c6a18bc2fd85f30c6209d46548c15089632b4284849f07920dbc091c693024509d6002817f0892113c6558edb1959090e00284470486403c13a8451089a3b94317883c84eb001c3178cd119bd090e002817f000e075c64b82431eea112c66c8c9e8487113c6678959193d075e2238cdc81473374649400582fe00140f88005000e0b8c1d4845b0b8e093c00282e302fe001c63080a3057a075c22d85c30b920e941d585a500f6014c79f8c8d033a090a0ebcc6101460af4003800505c60ea41a583a50756014c77586b70ef21b4c17c85c9014b116c2e140a3800e00140bf845b1f1631f4650400598c205fc664807b00a618bc43f80051fba0e5c05486890ef61c7c05180a503ae140462f41d7814a028c43f807b00a631840bf80051fba0e5c05486890ef61c7c34387790cf633240eb8cbd086a330c2208c491821075e42f80a599a60012051c87f00f6014c630817f000a3f741cb80a90d121dec36286a305c2028c052845b0b8e153c66340a585c2017c664807b000e18bc1b8881f02ca003c13e829308b6171c063854f01ba3062051c2e11fba116c737400590fe332403d80530c5e028c20f80a90d121dec38f81d7000a217c62f400583ae21fc03d80530146107c05486890ef61c7c664862f000a330474f8cc3197e0f4c217400583ae21fc03d80530146107c054868f0e661d5434687530e6205fc66480070c6218cc0028c91191231fc766806108ae323405284eb09d202c424584ff0b6d00160eb887f00f6014c051841f01523184664871504ea1a2c05e80c50a7a001434387790da618bc2fd85f31762169c604400580f6014c05486870ef219bc6398cd5000a01bc2088c0708191c560eb80a318c205fc66480070c6a18bc31882e51936332c030886b018e039c1e48c6f18ad1a2e04280a90d0e1de436985b9102a0d2c0f9869305160a3c17a4275810a09d463041d790fe01ec02980a3083e02a434587690d76075c38a8371190a30b465e4715999231920ebccc9014617cc2fc83eb0ad621fc03d8053083e02a434687530e6218bc0eb8c7f0e2a3b647cb4715818a321a0ebc0a310fe107c2f985f907d615ac664862f1e9e0fac03d805301521a1c3bc866f03ad09d614688630511028e43f817f00f6116c13a8f0310be32140fc80a30b7a174c663427588b605fc003827519ba325a13ac87f04ea116c630817f199201ec02985fb0be60b0405486870ef21b4c38a8f7518fe21842e48c0985f20d9c349486180f6014c05486890ef61c7c22d8cc90b7a2184051487f8336064462e8c0e84eb09d40bf8f0318c2332403d80530c5e02a4344877b0d461b146408c8506e2207c0b28163001e05cc13e828f05260a44604887f18d5320634587690d761a1c3bc86d308b6014c7758f59069614f42de85c90ba60be43498cc684eb0fac630845b00ca3cac64b819b1eee09d2431c1f3051e218a63ec2db014931860bf8ca48b6f31842e485e70b6e105c29e840c98c318bc5d884570bf217cc5d984810b4e105c2b18baa982b18bc79b4c078916126c6668c36800b01ec02980a90d121dec38f8cc9000a10ba431c07b00a602a434587690d763324773823f06961a4a3a2c5430eca1d1238ac00719b9195e1f585f30bf215ac3178c811e9e32c213ac07b00a602a434587690d761a243bd86a30d0e1de4369866f199231fc64b8f6f00de14f400080030b7a059411f85c907120be20edc62f176505fe66480070c5e05fc02f82d303b6111c63041db82fe0b4c00381db0336195c7858ecb181d076e0bf82d31fba017c1738cc902ae001c31a862f03b63a6478583a507520eac1a5835f04ea1ff465e8c0701d21c54063808110c606342c887b718c605d460a4c07800e315c61280e9027603b40638fc5010205d4605427580f6014c13a8c7d059202a434587690d2a115c6034e9983b605fc1698fdd00be33240038ccb0c5e31860748c60999709d42808457198131f622d845719a909d622b8c9a83b705fc1698cc9000e076c1d4835f19963e9c65e8c7d04ea3b5c65c4ccb83b605fc00382d307520d7c664845b197a31f413a84591971311e62380a884eb0fac2f984e1094209d263ec1db02fe001c16983a906be)))) (q (q (q (ReplayFast.packedGroup 6 0x145f94007988632cc04880071fba18d431981f3048a0c3c12a82b1196e3b2c1b8862f194a32e426689cf052231c2187c091000e3f743178509061d0916669800683e72c0c00340a3834e031a048ccb30c6218d405183c9000e3f740488cab18c632741d682448123001c05186310c6a0f2404884230c6a001c0518631079202440f980e300be054c03b41f38c66011422240919fba00145f8809103e60b8423385c30ba62ff2051c007000a10b400380050856028c00382591fba00143178bff17de16441b88b668147001c16980a308ce170c2ea825909d700145fe40a3800e0014051842d84b22fd2051c007000a028c215c25917f1028e00382590145107e7c1828287d7021473d4007988632cc0038cb6861f00145f78e850a010b660678ee6853b169c5d542758b22337a003c007099613aa120c057048107ce0028bff17de2fa42c8837115d5053628681e8812300143178bef17e22fa4742837104e9022e0b9815e800f001400380b50182063c0458c4518962f9c61e807f00ae0b2c082871718a20a7463c8289051a113461d8c03051e007401f8027019a3a2c61c408b812232dc082841f0116001c06080b50bf217cc0a681ab03e60a7463c828d00660b6403d800517da2ffc5f48beb17c6015c226803f04fb03347bd41f38bf617cc27e836f020a09f41328ca106e23c64670414d8bf617cc27e836f020a022c1f58007018202d42fc814d051a00cc0f982d984ca158c74041f3800a18bc5f68be51d0a0d3c560414d83e60dc4215814c83e731fc612834f0d1905363178a891502164463a40a3800a18d47428bfb17d214045f78c79031a1be45f1408b8116024600285b6811717cc00380c3193217e42b585fb0116322c66d8f65061e030c64c8cdb1eca17cc2fc856b0c6a18bc0d3872f17560dc40ac8c9d132a31e40c6408b800e030c64c841f0be617e42b589cb1ebe01ec0c780c1016a18d42fd84fd06de022c0d58cbd014609cc14e8c7905120a340c6828f03e6053416c8c89184631547ae8c6b07aa03b40ba803f019a0054048808c85b30d3c6178c1f180215040668814829b00140a68bed04ca323a0a6c2d9029a09947b542d98c5e2a1c55e8159128505360028bf717c62fa42a081751285028e2f985f90ad609f416c8265085a323a045c5fb0be613f41b780070186326406080b50cbe0534045826501460a2227ec5f3000e18d42fd8631034e06d41b383c70a9e048a187c36f061d10b61a786d306e2309216cc2d906e23be213ec00517de0dc4349408b8cae327a003cc43000a16dc003808505a20a34012808b048703a422b80c68117001c04282d1051a00940eb85fb0be6022c1b781050bf215ac13e8c8b1862336c7b2824284fb001c04282d1051a00941448105085a17cc132808b0bf60dbc051c4fd04fa028a27ec5f30bf215ac64785f3094218bc2658abd15563dac6028cd4885b075c0a6408b800e0214168828d004a022c0ebc0e902b71164063408b820a001c04282d1051a022c0a6c5f30bf215ac002862f17da2ffc5fb8e851e9d028e1828122812330fc33f408b805e00942fd85f306ce053409740279ef20242003c5f90be6001c0138717033606646078cc3190a325c65e8c2b093e16442b58cc1014615040ad8b18804f075c622819f004e022c60e41d7833606646078c2b0117127c1cb40079e62001434381050e2e1a3c35b85b70bf617cc1b78371000e322c618834f151d001e1b883eb0bf617cc1b781d70c5e1a4c070808b09962c1c0038591069e3242215c50104fb133463b834f1919022e1b8862f0fee1fec5408a89085613340038591085a03b46488cdf1dc607e427e848b199a049434b86950ea61da432c86c90d4a005413e815f006e022c1478173013e306a35bc0050b6e17cc08285f90ad61a3c38b85fb0d0e0dbc1b886b7191630c466d8f65069e2a1a35bc68f020a1c5c2fd85f30d0e0dbc1b886930d6e17cc2fc856b19061b4e1a78c2f186e001c63d46b7951216441328ce08d2700145f68be51df62ffa347c1050e2e17ec2f9868706de075c002862f17de325c64e8c7f184a015c076834f05b20fac346846309fa122c09286970ea61af412f8c6d03ea08fa346c62f18ce2b0216cc62f0bf217cc64d856b05b2132c55e4687820a1a1c38b468b85fe031a32fc3711e32197c66f4687820a32543438265196e331c1b88f1919791a1e002862f0bf217cc5f68bf517f22ffc1b88591160e3a1424f856b18f62fda32fc3710c5e133458546578bf217cc64d856b05b2304a0ebc1d7058e0b1464241d783ae325a2dbcbf504ca331a2a7c4cd197110d67d285be872f119c64c417186d63fd2003c397186d001600380051885001e04180070c5e05c21cbc59118490c3e1218c3085b3328c2a08c7e84870d3c56d41d7859631fa0b8c0f302e105fe786866e820b116c7d34027833e068c6198ee91899001600380050192009c08287dd010207c4171845b1e350416013800501a2316a013c0271965028e6428cbd0c5e17e42f9856b198215045d440698ec21c2438383b2804f33242808cc9000a034c013862f01461f74649808105b2195c4348ca908ae04146578417081a2dbc03484a911e9041600280d30146009c0688cc90fba020464982d90cae32a422b8c59019217e42f98563082e15dc053c50d0901) (ReplayFast.packedGroup 6 0x1b0c2f8446781da04ec0c8866f04ea119c0b0472d807e07dc0468fbf04fd1cae03e829103ee0a02393c0e703d11c7e01f81f704fe3fcc341871e8e4b0b8c1d3471f82f2023238ec6711eaa023a38bc48b081913de025818509ed1c5614189f70de91c4e09886598c320d9a045cdf7000e022c1a586591c46366c702836d858e0dc40fc82830d8e3d3411f436586ca17dc1b646598cb23822386cf6107e919666fb82bf000e022c1a581f908661ae44fb82830cb238a221ac1a30869002603f800885030af4140402780f2009a385c057102916e602b85b884070184101470980b23cd21cbc2c7072d1c1e03e8fce8487018412146fd8326308237dc1931e511be603c8c0c8def0b145a246e7800a3a12037c05300dd01ae029806a80db014c036415f80f6057a11fc057047d09fe03e827e82c301ec0b043f580b20fd2046c07901190fce02c83f287f301641fc43f780b20fda0b1c07b02c5049602a812482430154090411f80aa047a217c07f085d023e03c808e812701e4049428380fa0a0a34ec7710d391b363be86cc8cab1da432a46d38ef230a2326c7790c991b463bc871c8d971c2438346c98e121b9a362c73b0e711b0e39d872a8d7f1d7c3a746bb8ebe1d1a35bc75f0e7d19863bf86608d6b1dfc3a446b18efe1d0a244c6fd09111abe37e87568d4f1bf439a46a58dfa1c4a351c7330d691a863a986b08ca31dec32846998ef61c322f8c7670be119863b185f089bf1cb426f44898e4e122200ac6610029197632e80148cab195400a46518ca20052326c64d0029141e06880530a0d0e4e1b8819b058e0e4a219c05708651a5e0428ea48d2b013c7504285810a0a12128c05f04a10a36042828c850f02141434289810a0a22145c0850515134e31784d289ab18bc26a44d78c5e135a268c62f09a110260308408825f0174097413580ba04d209bc05d026d01de02d8076813f020404f413380ba04ca098c05d026105ae041816a82df020c0b7440b80c2102a206c0610819101e0308406820b10a4082469387b63a32347c05f1cd11a360028bfa8d1300145fc4687800a2fc233fc00517d119ce0028be28cbf00145f345b7800a2fd2207c4430c79022e0458e2885031b0c13f4147889e126c72940a98b3e18f2045c40f028e022c70d82c1086202a46ca8d2f1b32364403c829303f216da054c28101523822283cfd900d502a602b819b00f60b0402e837103f205240788283025e04cc36286cb036a1dec39986890d06141c06980a901a601ec6248d53089e126c6a74507858233e42838cec850301ec1608deb1a0636bc69d837101a605d401c8293050110c60d3805d028a3bf2045ce1b011638221cac64b0c7903ae3af86d08117051c20780eb0292022c6d081f900ae01f4160805d03360dc414186c50ef61a2437a80f1025e04cc0da843101a602a41ca83ad1ba6113c24d8dce872b066c1608394886306d40cd82c119f2348c06a80a9089e126c690408b80fa0b0402e8d031b2a034c0cd837101e204bc09980af036a380432f877b0d461b141418431001e022a32fc0530d1202a4227849b1bfd03ae2078df7028a03aa32cc3711b4103ae0fc81a705820174097801b01d619646d044f781b2020404f81e709ee168c1bd82b08cb30364040839702e6027c0f4849f03cd195e3248e9489ef0364040809f03d2079c2d182ad09ed051e70d840f1bee051c704454f86fe14062d182b0828f0b0403e81f90a02051c2a78d2f1b220a4c2dbc27f0d8a1dec36a84e48a9f07e41608d451b86141e067829302ea01f41b882830d961ccc341839700020232272c2c10a0d051e6d081f900fa015c160819b06e20a0c36286cb0ef61ccc34486ad0d52153c1cb816301d60b0402e8dc3028e03541d681d5025e02a40da84e51c85153e06b81731ee60a3c362877b0daa0b046e1850781aa0eb417a450180ba069c0a58efc89fb0a4c1488d36872f01f40cd8371072e057a273c37b07890a067e08280893f19241bd8e74881f38a424f8d9b1bde38146b6807b03360dc416581f9069e103c141449f9bee38246d081f900fa0b041b882830d8e1da435d8057058205c477544678332034c33987690d5e13640e9416580f60592218c07d01020a0c14081f7051e10c46ec4435885a049434c830f073110b62738f01073110ae0d5850703d1103e362877b0dea0e621e5c061081d05960b28397872e0a0a1e1c4d709f10e5e7e186a6861f1ccc37d41f38596015c0cd8f7d1dd61aec3b486f683b70f2c31c83c282e337dc1a78d74820b001c2fd85f3020a3ba40b841058c5e076c5d881db02da001c16a810503e5076e6218007020a0b541d4809101860e8431785f90be60c3c18982650b86076a187c00705aa07ce1d481b70a9d041600382d50bf617cc1b581b3074a04141828ef0820b02440038f0b0c6a07cc0c6810502da18bc5d88b2102b2266a0f9c0e1000e17cc2fd836b03663b5416a8081018e11a47ab4105800e17cc2fd836b03663b5478582d50c6a17e40c68105093e0e5c2b58cbd0e2e164463f8c571816326c0ba85410f7e075a082c1f3020a1c5a14ec6fd0e4907ce003809105aa17cc2fd836b03660e9431785f903e60c4c132843503b7158c65e829d03b507ce266810503e509d63bc86a0800f001c3198f8f0889091600a8fb50d7d07ce13a8c9e8123)) (q (ReplayFast.packedGroup 6 0x6e616b85d908b617020c4c4ef09a105c60d680f702d505962d18444828f02cc05885c281b303ec0b540a181e606940be816a809b3824050804d01b21c9406880cb1b86001409c82ab1a8903666d081710e4a37dc162805700fa028409c80d9028e10d407881b3025e04c47218dc30696126c0cb8188828f06dc38f4125836e13ea06cc04d014237dc3928171024a38a409c8147037203c42f282c503f2015c1b880d906da0a0c1a586c702663d3424d81650726114c2278e62872739842288e6682cb17640b24243813a06320b2c0c31d0e14f412041478bca0b1402b807d02720594078812f02620d2c7a8836d028e39620b2c5e5058a07e402b839306e203641418ff30d06059409d8d8908a6113c6c58d8505ae090c04087351a5505961b882c503f2015c03e8d5f0e2a374a092c1710bca02846fb87250e3e06d41c98125027606d46ba412583f20b141b882830d8e3cf46af80ed069e04940b2848b098a19f238fc0050a0a11641e144359b8604ec6ba43939b9604ec6be41719b4201346fb83930e3e01340508df707261cec0c781a7035638a416281f900ae01f41b881711c8610d46ba4393858a07e41dc83928e7f149c2ff4393872638a221ac0ed08691cee07281391e391c56076834f086b10d40b2439386e21c541c9472387ba17fa155cf2f030a0aac154850f077e07aa20fc07d058e1c8a06cc07d058e0dc420f40a19c12036439280cb1a8a036439280d1019201340508dc3077206a40c2815103cd028606c872501a237dc0508dc303f23cbc147827f0d8e3d34219834b086205c471443bf87820efc31e473988ae1022396c41508191c7e0d48fcc81b303647044653893604ca1cbc5f50c59075e196834881b337dc0268725072e368406c8191031e0b540eb86531a6600e4035866f1e2e3104219465383ae03640c782d5058a0ee432941d781b23c2c040819d03221cb46e9805d03ad19760ba81d081b3036438f865d0ce23d546a28dc30e6b00e439c471f81b20b5416283b90352194e329866f0cb9036678582c50e3e19bc0fc8f8104fe0a3c33a86a11e2e10cc1a58dc301b6012c04f817301b11c7e627806b007a377c1308e5e872f36840268df70e4a1c7c16281f9072e1cd414183711a9a00e4035866f0ce23c5c7aa8433069610c46e5873982ea023a39ac6c71d1e19721cbc04d1bee1c941cb8e288e671bfc1d74397858a07e41b88397050605cc3638fbd1d1e313c035803d1bc91c7e16281f90e3e35f41b88397050605cc3638e8f189e01ac6b180390e651c7e162871f20220d3c71447339f7a34aa392c04d0e4a344a396c1910332357a392c2651c89028e02e80a28e3f066c0cc8d7c8bcb066c0c88dca8bbf17942ef863c8d5b032c01c806a87270eac1c9834b086205c21cbc6ad0cde01ac0008003072d1ab61b882c704ea3e04356800f05051ab61b8819b02bd075e16a81b703ad13f62cd863c88cf0f441f9404d809a386a1b1c1310062101a140c1d30127023c7aa86ac809b0134704408b807205d4283407186c60d6c2ff404d9b4237dc0fc82bf00e20a4c13f8ff30d06033c0268175012501c66d08d45009a064406a807d1bee0afc02b808b0e3e1a246898071027204ec6ba81b301e204bc0988fef0696126c7218189886613f471d4071832201c46ba80dd0366012c06a807d057e015c0c4809f02e6062c719803d0a0e01ac1d5866f0cea1b4c32986a1088e0b8c0e98e451c8e13fc2ed84510902105c71d418983f201f415f8057051e09fc14081890dee1b1c4fb83ab1e9a3f8421985ad06961c9208bcf0903a501c606e81170096064406a8071051e027c0b984670e5a38ca38fc0d702a61c7a398c31f06e51cbe22b84068e2f0cf436f8701075d176e2f085db0c790fb605880af074901c606a81f900ae0af403e827f0dee1b1c4fb853d1d1e3cf47f0806b00e2111c000803d08220fb46c18e5d0e2e1bf2396c03d00d51aae36986aa8e3f011403b84251c891b0e017823681b307441d583a0809b03640268df701a607e415e8d45052609fc7f986830df1197603580391a89194e0fc8f17047e0d2c1cf44fd9dea1cba06cc0d91b8513de05783a881b3013406c808a829f080411b40d982a206a400284f6809b37dc045804d1b861cb40fc8057057a01f406c8ced05261bdc13f81890a7a1b1c4fb85c91e9a08fc1a5843119e606647f084470b5a349417185c481b31b0c15e84fd1a8a1c7c6ef404d9b86053c68980d9011606a4040813900b6011403b8653009a1972329c0d902720114329465d88e2110c23481ef018e0ef47c6863c829f053c32e872d819e351232ec14f1b86344c361865c8e4b1c94723465d82aa0114064865380ee1094134414f9bee022c329814f1b850ace078812e829f07e402b82bd00fa053c67682930dee09fc29e86c71fe63cf47a6823f069610c4679819901da04847d8848b07e2111c69083cb079e19740208d1e829f06a4361814f1e92037c0fc82bd055e0acc27e83ab0dee09fc0f386c702e63d3411f860b0e62161c2c68d45114a22a43968f948e6313f415e8de70e5a3552159c07d0e560a041498d36855f0acc31d82ae8ca737dc0458dc303f201f40d480d91e5e061414782810756079c0a78d1283130af4329827e809b013406c82ad0312027a397c44f1f611b0e1318e448be3) (ReplayFast.packedGroup 6 0x2fec60b439380ba0e4c5f88413183335c43c4c13b1b7d0e4e5fa839309521e221c9c0610726305e71b8c15882638fa1c9c05b00c2104440187d9017e02b424085e30b9202ec17c84fb1c690be6030805f00ba0144209803d1bea35cc6e08e19059a03440c9806b0cde19c433b83931eaa1b6c71d82f9088207240478d42801b002c00683f89827062c04f4c118bb6177c1374c0f9c0e0a4c70c478b8bde17ac24747898f3a18943b686df09ba1e1c08887891f5a1e2a606c4cf09f1302e02f805b1a010f561ea842e950306645404c0987160dca346c0bf0176016c31784f90d1917565f5862485070b3415f8d190baa342a009c05b1a2d000e00980030505301e2cc8532980b0dec18683cc9803184c3da4bf98b4218f238bc31d0e2d1b26364876897ef3d1c17b4bf5817e02ec5fa805b0d1a12dc5fb8139017e02b402e848117fa18fc31e8c0117f235dc601c13b1b89300605d80ad17ff07bc1be81e897fb02fc056859b09012fee05d80ad03de07a41be80bf0bb612025fcc05b1a292fde25d87a097eb129c27d4bf38dbe0cfa421c8430f1a073c4174bf180c2017402d8d731a222fbe09d8dc097db017c02e832d06d517c630485f11d85200e05f80ad1005002e15f800a8e131c241204ba98332066c75b46ff8dfe0ec23fec1f50e1f0b341204045808a035c03b46f7885e0f9c38787208d531194204468185be3c8a0afc2c3019e3d9a007c37105261a040af8001001e1bda340c6a91e4a3fcc3408707000602321ccc1a3059e0e6237bc2bd0ff91b0602a81a11f611abe1ef85fe828b051409845b583021d0a0c4c439031107e62a0807f0b2207e438582410dee1b0417886af0b692d9e0e787198e321892581c1830e852b9e35a86dc90cb1db439e852c90b318642ff48518a2a14b2426c4d10eae1282410ccbd05c616fa2b8c51d0ae1207e1c185a3013a0ad23ecce391a32104c72047d59a0237cc2098df48fa3183c3dac6430c591d0628a852f0d931b243a047a58f4a01323d7c081010a168411a82b68f4b020404283050f4708a4157404d809a1e944108aeb0f5e136c3d147a589b21e8e55e881e8f2338346a482931c3d013602684b3009a1e945738aeb09b61f2a026c7a5009a21c455e84d910c915c62b8853289ab0a5c69e404d8f46013426a837d017202d4040808501062af4253818d0faa13d46a38da31c160dc41498e2b0772387226ac04d0f462af425387b5017202d4041884d09ea2d9a026c0870106138426a87a30fa22c0c42c86430fb2021c0418085009a133405a80ab0106129c25d88510f6a2fb43c84b03816a02ac042808310b2129c25d87d510a21ed43c881e904ee05640e38d8c90b3129c42647d186fa190c3d188590c5a2c0c31e87d1016e02d42ee83a90789216630888588fa302e4055858d09011e8e3d184e117521f36043808309a91e8e3e687a30fa1022e0c8808a8f470df42458643026e02e405b80b5075213ec1e381df0f451f6605b802b04a21f645f1c60f0c591e8e04280831b4638ac1b887a3023a35a23e6c48b017202d40418abd09ea2ea46d1886b02b21f325d4c86b09c621d25b3c1591b45200e2e984808fb302dc015857b04a11f465f1880315d61eb40ac87d90fa1200e55e88028fb302140418d9704ee202a3d2c7a50f8b021c04084448f4b1e943ec8b670f8a136c3ec8abd10b6143431d8637016e02d41d483c68f8b2af43db8087010a020c3e282771b2e132c7044b6795d6201c3038aeb02223b1c3f547d989ba2ea455e87d909b21eda3eccabd022213645b387e68faf08c429a47a5957a1f5c26d84d90f4a2bac3ec4bed83d2071c6c74beb8eda2fa636f8fac97cf14bc5f2c6b70dc520fe1bd8081010a0c3441f4aeb86fa02040418aea97c7201c5d4cabd09b2200a5c0c3171f412d9e7cc8fac968b1db436f8fa0963314542974b03816e02d404383a9000d2bae0f1818c8d3f183434f4ae7957a2192335c37f0cd520fe2ce82b4902f205c1c4883e8cd708a415b43558c0e0d54311866b0eed2af6043808309ad2aae0408083031904de01480b5025e12a409b476786f61d9a331c66307e52a3e105820d0bfd2a06076877c93ef01fc22586d2939f033c06a8ce2939706bc0b549598352031a454c1ab018d21fe232840c90d3012403b48638a2a39e2430ce770c41217e3338772907b1c64738481d8a261464567429d853a005240ac4cd085d1ff6149808d1f7e3f2a38ec71d00dd1fee2ae82508fbb3f4c04647bf8b3e14ca07dc0fb07451dfe32886708efb015479d477b8a46185c2ff427f857a07dc148827e88c7118c206475788ba1d5a1cfc1af05b60e7a3bcc3170e051dc616a83a88ed3144c2974767860a0f323b1c22906911d86321863c8ebf18fc27e475787b610223aac63f0c791b26364833c8b03160429947538c3212823a7c61906d11d3632383130bcd1d26322863c8e8f0de431e474381e605aa39dc1e3078d1cd6323831307991c96290851f00691c7e31187199f760ec238ac31f06ed1a0e0ff82868cfb01fc03e84348bcb1dbc3a644ef860a0f1221ac5150b2d0fd616d8f9a8017015c38c8f631dea3d9c0058240872701fc22686d286db0dc41cc419f833e06641b6419f833e35640d08da8833f067c0cd81a31ab50db60ce819b1afd0a0e1fa817f00dd056e0d580e702b5))) (q (q (ReplayFast.packedGroup 6 0x136c4c4497d89b213744be4927924e24a426d8a5c924f136426e892693bb2b0c26c8aba93b7277426c89da92bb257426c895e98eb2d4426e896898e7148411185348adb166428e856d0a6531be30a85fe98db185c127836e98d72f9c1a04a6794ce13744984c679246137451f46658cca1882430c86110a125e626c897887270c741c94c65939227cc08e88aa98c709cc21a4c5f87de317c3114c618d621daa62fc7730d76150a62ec5130c0639e262dc31d0c16198262cc31307892f965f2834098af185c1b54c43988639c262ac63f18a922d60e481c5116931563098ebc98a7085c628c31d0679313e17382b0989b0f7c2934c4b8b0614ca624c51d0ada14d2622c22d0561310e18e8efe988311542404c3f9f5a0cfc18e8a84987b07240e288f6987718542b548dd86f62372544c6250eda1b7c7d6833f063a2a2261ccbf50c4530de08080348e531ca43124c3388aa10f2429c85312c130c60e48898985f0dec3b04c2d81e60452615c389107930a60008848908f0004423482f800220ba613c2a3053e099a612c4b90229308e048863c982f03040618c16984306bc1d2447588ea031a60fc2e70e1130767ed86228d6b1ad43ac420d841a07fc29a4c17851a00cc21e4c1381ce1202606ceff0c49302e23085c2980b1abc21e4bfd8b0a21921a6c56f06992fee307856097eb15a43b647798ef20eca38ac7151d663e824e7c3ef0a85237618282b8911b15cc29a486f834a031a436c0010fc92196116853a90a7071c46e484f80021eca401c57d0ac91fee0e7888c8fd30c1c15c47dd85ba170a3d7c607144d003e160800e883f066c20f415f80f2057a1b6c2c706d91e6601f8f688e0f0b1c383464f8362193a3cac647180905160d381448d0306cc340478f81a6273a3c4c2e10ff51be606586f88f0b18bc0b780311e0e030c21e81af000d1e0e1bf87ae881315dc2c5840880071504001477d80f601f438a476f8bfa159a384c5d110be1892001c0030e111c6e0db84f88e1f391472685911c191aa6304860517b11a5e5bc85a716f501ae01c806a8d2307d4165823e8d1b06c43a146858a4a00d2336c54d0d511096071842500ed0816102869680d7032c3ee806a8c9f117c60645bf8706191432741fd83fa09422dec5bd018a16fa257c6030a262194310448f8a821c3a1fcc4d308790f6633286248507392c72185911c1507e60d0848d0241045e17783b2804b064c28340238c0a19b4247400b8a1618f2000c0bf004602b420884810002002c030805f00ba016c02880911a2234046778d0f089e345c0d0848d07a2200c2f182830fb2342c2a083f90e36009467584410bb6344c1ec81f9054a341a012c079057e033c34840238046000402d850d19ed008e01280010016018402d819701223444687844f1a2e0f4408b802319d60be41ec818b06fe1df2011c68500b601440118079019a010434882cb1a1a023c0b98175139633d208bc05b00c2344402e8cef091a113c05f80bd0e360fe429e8541022e346217cc50b081d045e2e985c4804b302c000c06100be00046fa84af007a0004002800b0176018402e802505f213fc286850b0d1a03440cb8d730c7a1dbc3be837f16060f6408b8d9f02ea350a3bec023002e12d408a476f80ba01846b980d102e6045a346c0611b810be617c8001000a10440308c171b8205445fd42f9817e02b420884810b9212bc01e80010016018402881bb01a2065c60b8bf11006178c0358e4105f219bc22982cd0f0a1b4a08bc13b022e01aa012c4af007a00040058411017a018402e8051004a35cc21f868d034238ec5f88dc10b4601fc22580d1050e381c1628ee08d1b14345fe44af80020184718434d8a3a14ca006c7730c49000602e8413000200343b78d70801b00042098139000a1044030805d182e35c45fd87888003104c005844f082202fc056806100be016c028877d0342123460b8df3069a120440185e30fb2385c2a080d3001a00021a6c05f1be612340d0844f00a211dc286878f1b7e12bc25f80d110a61e0c3468855069a189442f85ce8f1f128c3c7477d80ba35c23b7c13b0a1a36fa39bc1f5047d1a7613b8e6a8d1b113c02881a1091a1e0c000c0d3057e1b4c3be866f000201aa327c59d0c790f66056801718250f5e30380139dee3ac2005c00b00b6004c2828d148027002c009841300c2141471e40138016141471a400b801601741eb801310da0fbc42783d9082612a43ca868d18310f6602d8d170016004c43683d70822017c02d8d010a82200c68c401387b2004c0308c1707b3104405f80ad18350f5e1eb800b17ea21bc20880bf015a018402f805d07b20544254810d182e37d46b98dc1109e1fa424085e30c0a386430f83510df50f663ca868d17e10f5e030805b1a210d463b686df1d610d362a082cd1ece3d8c1fc801107b20f5c3278351069a0e4e30f86610ed5002e27f839300c2016c688873717ea0e4c34e8411017e02b402f805d00b6340467784810326130c68b848b1006178c6878d191a160f44228854101aa002c1fc47378726104405f80ad00be016c09c8d010902345c40187991a311a7628187370d3a050c3b7805b0c4a1e740a88cf68f3315042bb879884fb01ec13e4c1b8aee12023ccc799020e13743de45698dbe0d022b2c5690bea15921c9c39302a21a36208868d00c2) (ReplayFast.packedGroup 6 0x3b46309862c9d9b00e461a4cf180a633c2765c321067d33c602a805919e13af6317863c9d6f167c29d4eb381e6134a730c43b07c132c630a8cb11cc200d2001c45100053aa6065806e85bb0b74146487788ae103242fc24f04d117be2f78490891f114424745d190be17423f6c8770fb6085c3f646d985c6170a0eac1d50d421b62752c02f0229048607681209d43348408a4e9b86fa063274cc293057a0bd232fc7850cbd3a5601c806c86eb0c941ba4e8d93623eb44e94e8b836205aa742c1b5026934b603e807b1a593a0603e82bd05223b9a4c1c983112e073c4b145358a3a15bc29a4d6981ee35a200dc135026602bc00d80769cf711741ed83ca9cf339e45a988e7038e25aa73cce791316071447f4e79839e072444e4e598b323962446c51d111939de02a805706ad39be02282669cd303c40994bf781a62fdc0374e6783be0df439a43978462399c1a4863b0c720e5c29a4e678bee17f431686370a69398e2b2841904dd398629184030acd397e1ce81da9cbb0de40eb4e598c8e0c4c2c185e69ca708c40eb44e78626191c2734c498626191c62485830bce116c2e382e104d1391e34782689bd7145435b86bf1bd614ba722c5411c7d30d60298c349c870ef41db863c99bb0b9c66e4e3181a601ba714c6051d8d0e2e1c583ae9c47018402f880298071374439484980022122419c4a51065221e1c48e22847b08f42a2485789f620a66bb8c031a291fc63f888871052215a612cc250985388e18f8374905339cc3b686df1f5a20a270dc4dd0f51382606881d11e1201b2443c001110e212625b88489c0f191c27e4e058b9a217e42f86209c0717f42fa836a9c030c7c3304dff8dbe0c7c64686609bdf34042a08d108eff00f43bf806e86a70c941c483529bd7330410882730561379e2ce8647061a179a1b7c6171b2a17f41b74de58c2e2fb2348ca8f051909160fa82450d210db60cd836c9bbf02740b24dd986f21cd2665c57d19952ff62d08bfc9753167c29c4799819e1e620a2c0f102891c360c88ba8891f1504386848e950301ec54047798ef23eb2185c309045209c217ec30b05fa031a6e9c04700ed1d8e1bf87629b9f0dfc73a4dcb86fe18f26e1c0e71f0d36a61c18e748faf14743eb4d918182030c2e14c73822232ac2cc858318e636a46d0853b0a6608442fe85f502021f1401a805d017602f41d283691b211f36095836a8787020c04380b507861f326d7cb95177e138c5d84127824e0daa6d4c5830b32191c75485329b43147c299400f819e003a655c5991955366e2fe85f506d1366678a86709b2f06dc1d24d958c2e159a6c8c86d108e000462187fe9b1b041c555420d841a0a326c4c1a50745353e19a83a299f3353c5b446a98d5233e207fc381031a03fc6c44ae7865a1dea14cc277053121f657385948d0f21f43434d8b87de2e626c4c0830069135670184d51bb5361631c85e69b07116427d4d7f947229cc53b89b50a3209dc2cb4d7d8712289a676c56519da1a4a6bac16909a535b616882889ad306b409841ff83fe0a2a6b1c1ad01ee04ba6afc1af0745356e18682b885b70b6c1464a7594ea26ca6accf21000d35561b58367036604c2653cca709ad354e17185c69a7b34f450b4d4f964e0e2457147138e260d926a6c6171a6e17fa6a2c389164129d651b827714e934f65ef8277164d0cc61978331006934de1998d369a07017c05e8d029a77280c4fd84e313e534de19a80348df737e468a8e1d1aee1bec6e24d338712235a697c8f509c623ca695c16709ad349609687529a47184c6834d2181ea17fa68fc0b3018607ba683c33506cd2a0e18f831d1505340e02e80bb074a0d9204ac095031933e63018b9298d7085c6354cf3887e18f2676c6150ac533ae5948a91023a236259eca9b11c2047459e4ce38c0e2b8266fc27319bd33862d38a0e99bf10a42cb4cdd8422099a2c9c5150b25336e137886904d1303660685ed001933666668348939f169c4e74cd788f211ac0634cd58c0a2e2a669c6150bfe1a162918684996314946584cd1957600d2006c00d0a5d31663238c58999f0c5c1a04ccd844208bc01a4ccb8c2e093c29183fd0acd1b46368867a801b1adc0064cc9852233021c9c6070725331e1d88fbb1ce5331630785750f6932f610b8cbc99870bbc6564cc18a2a165265fc2170e8101a603485d08d371b7c34d44f588be13d223ac46908e91a9e3538014997b0c7436447058cce1c1265bc2ef0b991d662c287b48d631ac43ac45818b321602658c2490acd1b1e0fb86550d8e3f2a624c599189132be2cc853a995b073c1d94cab8b0632a6119853a994f117c27d4ca5815602e4240478d80021e32651c6070c062b6a650c13106c9327e29082230a71327628c85a70b29326e30386051439326652f84e314b52aae05580b503de2aaa619cc330889325e06e8480992b18143038aac99270f8401a4c4b8b32312a648c0551e65323e30b824f0a3a15cc2b14c8d8bde0cfa2b8c59f0ae1322e12a85649913167c1a64c878af618b2642c57b0fa11c5e17782170e2d1ca63948340973b012c04f4979973a13744bc4b9d973a136c4c24c819d62271263fceb1159d31f626e894498f713744cc4c79933631de26e8bbe974b13744994ba1820e130a55dc6170a4a17fa52ecba509b22eda06dc04b01b6027a4bec97d1742)) (q (ReplayFast.packedGroup 6 0xdfc1c184a702d618043468558910f35f451c468d974a1374763895682d705ac26984e1094e0dec1c1837f0ab212a4443868d09ba175458848879cf2262c49989571f5a1b9436285028d1b1374534416b87061a340b5484d8706129c2ac416b894a05aa2acc9a109ba2f120b5c38302e2213444384d109420f6c0308abd02d608ac69b855888bb2c3c26e895482d70e0c0b8884d110e2d0c1c1817109a2128422e8eb3070605ac05784808ab318d42ac488787060dec0ab84a71fa23f545e28b1116a62b2c4438eaf1ce13f5626e89a109ba252430386230eda1bbc4ab888712d53f4e1c483749fa30dfc1c18fcf974a29a27e3c38912912d3e06c86e102d515662ac836a930b096c7ee82ae91f70b2c1638de891c323845a78985038a23ea7e2c49702e2134a7e1c5f70bf61a427e0c5fd0bee17ec5478fdd05ba158a7b0c60715713c7607e810b00690b8e07382e29d3306dc78e4b0588762c12067c0cf1d31350e3018d42801f066c00743d588920f522ecc0e90bb121962d188649e63191c7b04ea98b463cc22b0c6150ac13a560658e948fbb00e4754446188c21f72354c61d0d51356e2ce8d5a9eb3108c7ac4d2d80f234b21cbc585072d3eee3028c5e9ab70dec6ad4abb86662aea6b7cd6f04dd06c626781b09d77013c75d4121833204821ddc3b5077618f2618c10f02021a12470c8e1038e073c4b248e1986223822d7c2eb0b5e17327dcc59d1cfd30de1c48fae980f167c6d08c070a42043c61b4fb7823a3d3a7dac0f31abd3ece1be831103c20f322bcc5790fa13ec61be86471d793cd60d58f348eab0e0c3aa4faf864a1a7a654c58719513eae125824f0b813ea628e8ba890cb161c4324fa78b0e3ada3a8c37d0ea13e9612783649f47046c08c865a85c7116c1714c458b420dec1828c449dbb180c76e8ec89f3f085c3644f9b9c1e352c1498e209f332f645f085a717bd33966728d0c9af737246bd813b1a313e5e21d84448bb3116c2ec4f9585ba0aba7c8c6490e8d3e3e07281ee9f1b3a2c391469b823a1a6a5f2cbe50ed13e2e2c28c009f0f36b46b2813b1a013e0e1338f7d85be0942297c3250ec9122610b873d0dbe1224297414180aa014c0a04f7b8cee158a181c3030c8e0bd27bbc207066d3dd618883cc9927043c64941d38326074a012c13b00493dce79f85271d56007408a4e838b0e3a0a7b8c64306f20f1a044c089052613527b7c57b1da13dae1c48b36902b112c40a4f69815602d40f64f6584ee3272668c32d15ce33427b0c37b0b3a3af211ac725046a36ca34dc13d0d363ac27afc72308153d7626c8a5e9eb700cc1454f5982a61f9a7abc59b0e913d4e1c481c5107932a62998ca90e493d460278e5c9007071438c43ff87fe093c4014f4f8c4a04f433487748ac3148c20185609e973d145d14f479c5a38341b88da49e8b18142518b829e870dfc11481d69e830de41968e5d1f460f1279fc031003e0452454c08708be22a279ec6370c760f1279dc4e3172d13d626c84db131506c60d884f49e6f06c41d14f359d2613ea39dc64906fa1cea776c1ad1dd93cce12d83c49e6318bc6e54dbb8b4e172a19dc5ed0a220cec5d44db99f1a0e926d9c5a10a7116460e282ef1b7236ec2c88db292b318dc446c4450db7037404f46778bfa17d41b344e58b4208b444642e385c6256217ac37d079109fe03e805300760a440fb806f0cde19dc7c086db04fe3f2c27282f5071a16a436944e5857a1392795c0c900dd27de2a685c0814f039c2e9845b014d157e0cb89f686c7126c1b145598ab2157c2ff4417882e1cba794c01f00ed17662ec8480814f108405340f981f217fa792c19505821b4a791c07d058e3d9a78ec45b0a0a13ea78dc1b50261139614882f683ab13941d6819503a90c5618a80e304e12e9e4c884db174d3c662ce83091dfd3c2e5698b5d07122c5a784c4990bfd39ae4e4838913ad34ce4668d3311cd35be0fe82709a87144c2a34d0f9a6e1d3a67fcc191a1d216e00883f28fd7287c4df821715851f9e0718dd28faf093c13747b98b3e1f5a3dbc59f0f8919ae7388eaf1cd503fe04080850cd500860108081005a00640158abd10b61f9c07f87b709b21ee23f3c7e709b211dc3f547b988ee1ee242dc4dd09b611dc42d485d8102020c74d47bb90ba136c3dd43c38c5e02e41e1417f807205fc7544ce98bee17f42b04ce59b7a04ec6b74c498b323122413c277104d303e6078d42852f0a5c67f8ce5052233a267fc293052a33fa3b7c5f70edd3c0e32387469a0b02dc05a83a499fb11cc7a44ce78c2e339a277c37b09dd339e12785670bfa0d9a14bcce719fa0a5c6824e8b806600c419b4b43849e0c242bb82688eab16743aa4b058062253e26b8e8b09a125364a78b0509ba25324a7c4db09b2253a4bfc97f09ba2e8a4aec95d09ba136c5a1416588760592276c43909da1342113c521044e2ea2780c22d17513bfe1bf822905613bf6191833e9df73f4c37c4ef981be21a277bc23904cd3bce41f804c83f707d40fd833c891317b419e401589120052777c25104cd0c06180824b04dd3bae2dd8dc29a5f34bc47f4ee984ee0dda773cdfb1af20d3c7164c4f871239ac1d78273189d3b9628a8edd0c413b8e1738dea9dc3348401a4edd8eda37fc3b54edb89ae1a342684ed9842e303276bc5730a3a1efa76ac0df03d1) (ReplayFast.packedGroup 6 0x40401a414f8c5e013c0a74b2d865a2a84595c0f106d52bc61ce80c695cb091c110826c95430e9c72e4a8f83ca3dd23aec1a90eba07a2525c37918b1273e1c18242907b2dfc1bac37515ee2aa419286071d8a29421bac11115ee0dd45ba896f139e137426d876d16e62dbc3a586491d5227ac5bd8277086a040c214894e86eb25b4554860702222bdc30f876d0dde0dd44b78b3702ee20f24ecc3051cde23724e7c6210c0e2aa24b6c94b1522252c7b58ae492972bdc1c48aa892232a3c14542038e46080a474c4dd149522a62898edc914713744744873823a35e2399c733186d21b6081886c90df071408b486d8d0a17fa42bc93909ba2a8242ac94b09ba2bc2424c27708691f963f28b70908f349c6b082951acd210618f8cbe85eb357c17a482f965a13645954819886e3f1a1c9cc8d07251ad613b85a7193a1ad465b4813822e1c0e66787028dff0e240e786ff1f5d0c9e1c183269023163c400c26d04d2038403b47ff80723822345c3110d151f9626e896c8003000443747c780023aea10fc001043d1ef60008f1c8f67000461842e380020b8a3d4c001180d1e860008c92846b000411a479d800222a2342c0010d091e360008cd28f0f0004668430380020c0a3c0c0011e3d1dfe0008d0e8e4b00046a6470d80021c92345c0010d151c1e0008cb08e0b000477542fd80020bf234dc0011b85188e0008ca88663000419845cd8002335a26fc0011a6d11d60008474874f0004666415b8002056a063c001018d00d60008034817f2c6410880be869f0ebc13ac27305ce207a076c3251fa60e241aa870d076203b40bb816104ea137a194c5a3185d0c9e2d1809d056d03e63338ee30b9902fe6ef84bd01d2310205ecf49079902b630a84c280c32764451869b038a244202fc00119b1017608b8705196d00fe01f829503ee02347df870680b703c4098405181f204c2000c8490001005e28c89ce8003000400b8111074d000600b811100a2211c00088190fc90146436834f062602fc7e34017802e128c43984a5105d005e42b834f10da0c4c05f80bd00a239746f282610b8a3934028834f00be01741b2886d1cba09841dc8017015a21b41a78305013e2fb43d0805b064e00045f88d4900c2345a193c05f00ba016c7c34061859a3f5a028cbed002e0d3c056886d060a027c030805d00b60004028879d10aa204408e8d7319de349c01c87dd0ce21a646b880bb87a20f9a028c8010002188c3b9876b0eea199c374866900a21ffc60187a880a32fb4028878718061e32028c001069e0de405d832700a212c43d94327800206ec09e811d09622102028c34f0c9200040288bf1078e12c41c387811082204c34f811d07a20ca4193813d027e070c3bf40bb97da02b405d805f00ba016c43981e910863e1c5f884dd10da0d3c18982e70f8e17342d285411c461ef2614c3b906c92fb60868fe890db21b42108c2890db017c02d826e90af0e9c614484f842212f2421c10d09851d4632487509067166c78147f18b4e32da3d8cf170cde38c2264c1cf0a05005607784c900291c7e30185a71c09130617384bd870602742d182b8869f12f41a787a0897b12e425e434f869e12f41d3c4a50fe10d3e09c84bd017602b41a784b103dd0d3e25e83a70f6202fc05d805d00b62fc425284b1022221cc0e78d5d069e21542468856869f017443981cf1aba016c02f8f87069e386c1b28bed070e180438f44bd874e1ec402f805d00b6000442384bd09820444086884f0f1a07147c38d5d10661ffc1a7c34f107913063d8886d074e211c000881910e6331c421883309821ffa663c107105f137442748198002128c4208e29103112f61d3884700021ec405d80ad037612f40f781e7105e1ffc08884c110d920ce02f805d06ca0e1c38c44bd874e12d425480bb015a12f2417c05d00be0d941c380010946331c420481380ba016c67f44c18c0e188c3b686df00be016c18e833d19ba307225ecba103d90e9e6818c290b1a1ec405e80bb015a017c02e805b074e20bc25e8873102613043d081ef039e3e1c672834f1ab920be05e80bb074e00043ff805f00ba3b9a3d8c82f0f6220cc24581110fe11ec63d8882f180712c4601409583c202527f4c4a90fe1200630286071001396e7cc8e5a9fcf072c60e80d302853f962d485ca9fc73f74158486f810621ba7b0c175001d326664c8a689e2b0a4469a4c9180f6324237acdc51a8e05d46d1436d8c0a3d820b1c19b06da0dc437a8f1502c536c66ea8dd10a8236c27f0c5851da13b262d38ec91fbf1dcc33385ca9fb7081477883669fb306bc06c4fd78196000a7eac0af018612024aac95512ad3b862718b6c968b2d1430f45e59d92179464e49e780b6011c770469b93ce228c4dd869b13513f1e07484809e9717dc2fe8562909b02742d18c328be3120c27185f082d705ac251884c82d705ac7ea8fc71fae137476384db1e953f5e25183831316128c0b5838309b225fa5cdc98109b62e6a5f9c3b3183a1c042f58bf29fab128c0b5838306fe249a7e8c4e51259116e22d84809f8f05ac1c184a3129932be1168cae9d5f0204157468d8d1a24ca014c029022935f658584db12ad2c3e26d8948843f087c115803492ab3f1c4b5468d89b6297a0b5c4a302d5156626e893682d70dfc1c184a702d618642ac86010d1a29a45418ec48d1b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86010805f0c3a0bce23984c280430ce402f82f3015602d40f7802085e7044402f85770c2a0bcc4ae8b050f5a149466342f383d60e847168dc702f317bc69941779ada09a202fc10d05e6196c26387a506f205e4671861f0eda1bbc0818111133e136c0bb805f157d05de0bb890680bf2c143d6805e82ef28545cb8b2517ba3edc192827702ee0dda32dc17909462f0c26e8111133d13c6243865a899707147db8b96898f05e4503811119c618843b686ef1236131c26d84cb12ee2f7458288630f5a084467186210eda1bbc48d84db0996131c3a58b0517ba1e1c76d82490852318c10744cb975a2d1c55f8b091ace27e2263c79b106e1f244078f53104905e6086817887d7185c127832d06ce34141968617049e0d9c1b581b31b7204220bcc17905e70cb430b824f06ce0dac0d982f300b50d563178abd0f190bce1968617049e0b861b5811109463f1427a42df92022d744018990853b0cb430b824f06d604ac3bd83a682f3043417983eb0a7a05e4278429b8cb6121c24841798c3a20f41b682df0f4a05e456f8ad310c608440888e9d12921eb458284db158105e632483790c3e1dac3748179164224145ca83250d3e0e1c39d83c5078e266c17f80e503ba136c06384ed176105e61bc861f0ee6199c3b6874b0dde1b347f2817910c2218c28a83e507c608440888e9d02260c6c1988765160a35f417082130cfa09dc21a8377099610bc0778867053905e63248b8b1202282c58b811d064a09dc1aa8377070e1cec1e2899105ce05e414d42df86da187c3bb86cb05be131c46689c9153e0bbc1d78117022217be0e28954898f187c3bb86cb0ed61ba43b6874b0bde131c43088630a2a19f41f281110d46239c41d8aef03ea2d02351cd67022e255c0e288d689e30fac30e82f30985131e5b187770d961dac37484c70bdd0bce25181110a7a13c455e87a505e513c630a89bf09ea18bc35185fd065e13c421d878689eb13d44bf46a38c2a1a8a4f2cb85132126fe29e82f312ee18bc6378b050f590bce4ae82f3100e0bbc38449778a461496292878692e3136426e89768e17137448c42f38c0e187c3bb86cb0ed61ba43b986670eda1bbc4a689790cd630ac1c48fd306a63f9403e827904f60ebc0c882f30e1507d6192852f090e07d2436c6671cd9201e48684dd137d1eb619787868e2331f456345ef93ca275c4558c3713e5131e1778d45075d0ffe08e85ef0d3d0fae08883eb021a0ffc25884c687ff185c196824f19960d9c1b58b2d02060e6c1ce80b90b860ffc09844c787d61e9425283790afa044c08184c7160a372a263cc0309e6369472484c712fd1a8e74e822f10d90fae25c84b107d6185c196824f06ce0dac25281b3020604c21f5c57d0d462af4582811302061e1c19883a70d0a0faa351c4a50c4a1dd4334876b0dd21db43a586ef0e7a15f419c895d12f225344b8888b13ba2c64108810302261c4434286a3065e0fae124820f1ada0fac135841d0ac91c463d684dd100d1a8e02184110d0a00d41e783fd07c20f9c2148711086a1a8c13b827b0439222e6b38fd3071230ac0bb89131f5e222a4b8c97910a227744b8851b11ed2b262d18ac89ce712945578e730eda1b7c61f4b8589ba2ee24b8c971170923de47b84dd1129146e08e851b130225840e7813c8a3713745a58c3d027909064a884dd161907d6374811d0d3e0d5c0fa82cb04821ae4328851b090a1982730c52307fa3982771c3251dd13b7631b863905613aee0db877095930de411483050ec63f041584953959213744a3491b928e265c48d89670d3a254a6e5c33100bd2e7e2528013973e29845618c9500252e7e26e892b07ae25024c3c98709b62e7a2ebc31d1515106626e88fe80cb167418482291e3235c47ee84190aca01942eb8dca9c6309a434782b0991710646454d719fc609aa4e6cafd139a314c53f4ccf94ee28f451589ab0d3a28724fdc6031c61247e080870c85c3247c26d89fa85bf35c456941fd862609c413781fd05c20b7c6674ea9835e1d0a746ce8d144d398e189864718b20f340d483a90b7609347314303816202bc05981e107520c0a461c1c511853a364e4821715a5391e78c82290612391a718c6050c0e2ac2711c59b1f612b164a184dd1589386e639883c9c131e342614a3594ee28d44d84e0587ae3a3453b8a35948a359c51a4a0797962b445038b131ace2d626f2cde51f2a09241344de7808a09aa6f2c04504e113c626884d7198e13c406c4dc389ba2d2a6c2c94109ba2b0a6b8cb5d179e282c58b8d6784ee19aa6b0c3a91a9b02c41268cda9a6f0f5c5694d2784aa0daa687c0f11e35340e28f87be94cb137453248f989ba23e261cceb7042230e267fc1010c4533be25a8ba08467192473e42238466088c01a445b8a3e14843c34147828e116a4c1c983038a072447c4cdd9bce0b8c2734cd988f611b406341ed8166030c0f64cd79d56348260ec1c5183925c626e897099a73dcc7504cd183b20f1a667c6471e7a179a666c05b06d5331e31785fe996311bc23e80c6995318ec6c24c9d82d60ada3c3c1130f0d324e24d876e986313744c84c2f969613744b04c07836e031a601c0f302dd2fc66dc8d5897db043c26f4787820600d20f2c1e50622076a093ca6f1d8e2c5a084c617049e049c084878685af185c16a82d71ef5049e19a812696e3) (ReplayFast.packedGroup 6 0x8b430f87730d7608e41eb8a72847314642f285a70e3e09cc2a282e7055e08e473747b98f52046e081811302351ea605f89fb0c3e1dcc35d876d0dbe0dd43d4880f0ff21ee4412ceb114ed203e30e80bf0b1e1ea41ba89fb0c3e1dcc35d876d0e961b7c39e880f15be0f8c58c88510cfa0f944128a9d144a251c55a8ad711963bf41f78803046a350a412c9fb0c3e1db439e885107ca1d2c33e8b1907c61ddc36587750cd21dcc3338fe51b76288c463894315322ac410a81c51d4e200c1d9813d05820912407c61f0ee61aec3b686df0e7a1fec58c88510422203c412883707de350c71f82390816007c400483787262962412c39314e1203e30f87730cce36ec2ae8a728ff70f5c53b452b87de38fa1c9cc430a560e4a3fccad1159a2b3c00b8aae8f5318743d484c28d3f1a7c61e885316951fde5ac801716751ee64fd861f0ee61aec5c58bd3002e2f223d4c0bf0c3a163c114837f022602642d1807709d6002a3c1c583195d0b5e16982d6812b0dec04a427f8c8613ba122c0551f4508d602b8244843b0af413f408985ce022206ac0d51e49075606a81d480070b3400141f58f6e1ea208dc7830469005e3048016817f02fc2b88021043a02fc2be81f502c218943b5876d02361ee473987e99db214544de89b70c0a37fa3dcc7a31ce5046e10e80bf0afa07d4258841115362324559811b158d05862588411143628744568a1f0237073c26c8dc70c4a1dd43348173030a05f47a781431a92369408c811b0fba36640b041f5817e15c405f80210c4a1db4377873d03ea0f5c2be8a770f72333c1d08e2d1a6604743f1ce691af11ee67348d790a2e22dc08e8a548a2f0c2458c8211084609c20fac3d703e90d4e312876b0dd23b6428b89e083eb008453b8607017e12c431287770d961dac374876d0e961bbc39e821d0a7a0d4c28a8851163219f43dc8043199e28d43e787e3116207d451447cf8f9230dc4d28cc3145d1f2644f869d115d1ee653b87a38c4a1e6e3b6874b0e7a1ace28a85bf963214b610886a2817f087430e80bf098614b430e8577197631cc312876d0e7a008435985bf0c3a31cc56945bf8b7e1b3676c85d5136d1ace2bb8cbb0b7e29dc5108e8d163114b61eb80bf0c3a130c312821d004215dc65d85bf0ed61ba43b686ef199e28e445e8c37149102fe76b80bf0a5a08741eb8ad30c4a1db436f833f0bda1ca410885d507ae1d2c76c89b70d470c9c66f8dde817f0084524852d0c4a1db439e8353017e2c621a9c02114dd02fe29680210c4a1dcc333876d0dde02fc6678353144a39b44d143538c4a1db436f8e0506a622bc6b3889e86a71dac37487730cce30dc73689a4817f0084312876d0e7a14b4108821d0d460d4c05f46a38d6628921a9ce690042326c312876b0dd208741a98383097a168c13286a286a7043c4008d7904720d4c515811d115d14b6010865a8a2f229c4e289f1186e27421f1c3e30a2e14b2359cc1f09791a7e4b08895039e260210ec021043a15f425881eb1b8e15c447084cb0c9b2e7c2ae86458a96230449b81c71529152e2a584dd1185152e49f81cf111d132e63382a1916a1fec494421d8c3a130c76b84770542087430e883d004218943bb86cb09960f5c2a58ad11382231454b886f1281152e31287770d961dcc333876d0e961cf476c8b1910a219f410a89c71372228448687cf137a086c2a5455d8c4a1db436f85150725132e31287770d96132c2a9ca1b144a268c456886f1241132e31287770d9624cc52488bd0996071408b89b48543008453b821d0c4a1db436f8ed719023b6463f421d8c3a130c147821d0b9216742bb83090c8a179c65d8e1f00161434282847f1bca0a846e38e4910d2336c70680d5032e345c2ae807d057a014c7c28e3e843b008432d84e50c3a20f4312876d0ee61ddc39e86df0cce1b2c10e872907ae175461f8ecb126a29fc5458a7d117e1fdc3fc821b10a2152e7f28ea7038a200c1f18bf31e9e0b047d1421d8042196c2728c9b0c4a1db439e8e691e7e187441e828f14de218c428821100860f8c2d1869f0c6a3d6410e8c3301360aa408a827104ce152c2a98d20843b1d2c33e85151db610a43498593086a33c40fb82c9043a1acc7c0864d1f960cac3b2848714b51a7e2d180211e7e1a7c61980450d470244005469f8b46142c75e465b951229da17dc07705f5152e138854b04cd17be53b83d71536232460e894487d7044c18283ea8043043401042fb849a0bec13340998b4602643f445d1803e026c61945258b46026c15c82e70ba1019672b8d1d08263942010c021045201942be8525060a0fac0258047130a099a2ddc2b90b760ada2ecc327097a16ee17d828c87d708a42a78fdd07d51586251864a8a4b0084032861d0aee168c1bf87630bf618f4263c50b0c950fae3b1822904ce011403b87a301623f0a032c02106fe08a4032861d0b4603fc3b181130bf63f04198854f0016130c2ec8560875f35c402282b880cb0084564802106fe187425883af00ca192a1d7cdcf0bf61d8a02fc5a306fe192c75e84f4804300842b987b88043017c2bb8021075e0c4c6ec8cfd0fad0ebe010805f07d60cb430b824f06ce0dac0d9824f0aee0e947e685bb0602353464582688043043402f802106f2376462c81a918b20c4c2bb8e631ac10086010847700bd05e61d98179075d)) (q (ReplayFast.packedGroup 6 0x187c3b986bb0eda1d2c39e83e50b92116c54f828f0a321dac75687730d761db436f8c8d0eca3804191832109e20fbc7dd8ec30a8e12442d981a1047e1af47a685491fee1b5c08f83990cca1c640e582f689e31d2c39e85bf155d116e3a5873d0b7e28821f2c5bf0ff10d4602b8ade861f015c05f8ada84eb16841168db3193e147c0878b7080af018402b811104ea0f5c51d42758c3a02fc030827500ae04444fd861f06a20c3c1ba8c730a321dcc333849313521fc4527430f93f60a6e30f876d0dbe209202bc061017e015c088839116c6292428c89fb0926187a11dc519092628f202bc0610c3a015c639848f061e116c28c8275017e27ec30f823b09261dcc35d801714f108ee28c89fb0c3e1dcc24986670d7629643f884f080af123c187845b0a3209d405f89fb0c3e1dac37487730d761db436f85ed07de3eec2a385b10b66015c11d829b1d6222dc61b8a308537187c3b58ead0eda1d2c377873d10a219f41f1855d0f920f947db811d037e072c14d45ed8eda1bbc36f85d913da295434e89cc8bb31574667448f82220182242c9ed0d3a2bf21ffc61f0ed61ba43b686ef0b5e0d5c2ae87c9186e28ca1abc3d714d509d603080bf13f6187c3b586e90ee61aec30e838304ea17645998b31165233ac46c8519022228ec18e8c5b06ae121411d85ed0b3a0c2463983ff165e123c6f545ed86ea2cd411682388bb309d403080bf13f6187c3b5861d0bb2386c1c187770d961dcc35d876d0dde27ec1ba822d0b420444627835104722bd21a8c351149917663748b6b11da30dc579439187ae290a13ac061070602fc4fd861f0ed61db439e861d061e044413a859d061231cc1c885d90bda0fbc45e83ff9d5a1ba430e811d09220ffc24181230e92130a2f6ca55109e2c622ecc76d0dbe314410887a909850e464fd83910c3d16be52b855d171109d605f89fb0c3e1db43b986bb00c20c3c08886df08b609d42d78c51042208e4483427588b602fc030830f022227ec30f861d04ea17b408e87e30b1e089e11682270bb117b628c849314b109d62f282750e3d116e05f89fb0c3e0184088839186a229ca1c7c2b105721a3c737430f80c2046605f89fb0c3e1db436f81111049018605f89fb0c3e1dcc35d876d0dbe0c3c08c8061071e116c1c88a91143626e454c8a931db2005c1a08a97153a08442d6c5831d6d0e4630e839109d311dc2614391817e27ec30f87730d760c3c08c8061071e1db422d87770d961b7c3b58553072214646468e0113f6187c3b98667151639b44db445b93f6187c3ba86690ee61aec3b686df14ee2b544648a9b15662a9476281c507de0d042f781430bda151c10882e700c63bda1c7c9fb121a248449d8943128a24e41c78ed907de14644a085470a8616642c18e451b42102a030c119017e27ec30f87730d76116c3fd806107ae28ec27484dd08ee28fa274ca3d1486005c52240618c3a130c05f89fb0c3e0c3c08c845b0ff613a403084770ee6199c2d688eb0fe223ba2d6c7770d961db436f8eb1038a045c52744e988b60c3c08c80bf13f61fec23b861f0ee61aec27485ad0a32124c2d7c8bb002e22ca2d6c3d7117113a630f87770d961dcc35d876d0dbe3ac40e284e909e2045c7db8a5889e326ac00b89b089d329c408b89ae88b7046422d83d71245116e30e84c3017e27ec30f81191336116c28c84e909262492274c0bf13f6187c08c899b061e116c28c87730b5e124c23b892e89271db436f876b191a316a22dc3d71259046608c8235846205065d487b708b5046630e8119098504d60998135005e03041434119861e02fc0a08adf08ee27ec30f87730cce1aec30e858f06ea1fe41c78119153236ec54e411993f6187c3b986bb0cce1db439e885107ca0f8c3a5867d16321ddc36584db072236ec55a88cb157e0fbc40184ed1a86103473482350232361a1c8c9c3118e21bc56b438f928e24ec00b894282830c3c05f84f108ee05020d1c8a50d3a23420a0c4ff13f6187c3b986670d760dd42d6814116be1fdc0d18dbb11c5068e28c861f0ed63ab437487730cce1db43a5873d1632214433e83e307ca36ec41a8b3f13c6136c1f7811d18be084c1ff8493092216c40d184e9090e1a9a0a0c9fb0c3e1dac374876d0dde222c3dc81410c3e1dcc3338dbb120d05064fd861f0eda136c1ba87770d961dd433487730cce1d2c39e81c510060ecc0a08391071e1f045e987770d961dcc35d8017022e27b23e0cb190cfa0f8c6dd89d305da0a4421a8cc1089a31a23dcc9fb0c3e1dac374876d0dde222c3b9866711a607147db89ef1cda2e3a2d6c5ad12c63b244b345ad93f6187c3b989950b5a16be33386bb0b4e005c65b89128b5b187c3b686ef123513c623b830f017e27ec30f87770d960dd42788b63120a3d4c0e289d1022e2c72278c61f0eee1b2c3b58ead0ee6199c3b6873d12ca265c44c87c10f86264c4b9898d1232045c2d78ea70a2631741f7811d1f760f8c1098219037e12442d684f0861f18742618477061d1ea62ce82b90e920114048478b8b3a08a4184837f05721d241d08441000d0c3e3dc87a9045a02fc4fd861f0eea19a43b58ead0ee61aec32d880f106e146411c8aa7153a28944a38ab5119620341f78c5f10063b1c0e28ec50f1616c41cc85b3027a3f9c18786c0906f288c7638a86901f203c1eb8a78901f) (ReplayFast.packedGroup 6 0x1b2c39e837502f20f8c00a894d1db610a421a8b110522137448740159ce21dac374876d0dde181c1928fd30cd609ec2978e770029068e02b8111094625ac26e8b5280bf181c02b861f0eee1b2c0d1805f022206fc0de84a3004218742c7822906fe1a7c1d982e70b46153c15c868f1bcd06f63c589e480bf015c30e8111094606f402f423d8c96373a0dec0570346181c30f876d094604443bb86cb0e961bbc114837f1e3216741398c4f086a10a476d894c8347181c02b81a30946044461741a38c3e015c30e81110946017c3b681110e963c64139843508523b6c4ae40bf817e015c0de86070c3e1ddc365876d0dde08f425181a3047e2c347858eb8847f359c1c48eb913f908f6303861f0eda1bbc2ae87c9094607344d6869d145d07364438b66837b181c30f876d0dbe3ac452440bf80ae181c30f876d0dbe02fc0df81bd039a3ac453741cd82d6181c30f876d0dbe1cf430e885116320e4c10884a3054207ac6e38099039a05841ba823b1ba633da11dc4131b8207ee2028480839b047c2c741bd817e015c303861f0eda1b7c0de84a3039a3ac445b41cd9d6229840e78c2b146106f630381bc837f129402b40bf80ae129405f816b0c0e187c3b686df0e7a18740df8b190422128c0e681610b4602640fd852500ee02441ca41fb87ae29120e6c76d0e7a2c64108885102d6187408f8f3f06ea163c39c8e3f03971f9c0e0c4131a2d06fe7588a40817f181c30f876d0e9602fc5ae4161861216742bb83ae823f0c242ce838e817f06fc431406185a6094202bc06100ae02fc4fd861f0eee1b2c08f84b110ca058440588c915362b1c4e281cf022e2b7426e859919fe25120b0c057023e02fc2c384b100c227ec30f876b0eda04d40b081eb0a96371a0b0c0bf00c2047c02b8587022205844fd8c38826b2a6454a851909ba24dc0888a1b1bfe29f208fc06100ae04d408f894509ba12c4563411f80c204d405f8ad5023e015c4fd861f0eee1b2c3b6873d022229dc2588ac71192073c567835307660b9c4278768826b018402b81c1026a12c46c24135838204d408f806100ae02fc25889fb0c3e1dcc3338ac50396201c3f8847312a5072e1bf828f13f6187c3b6873d10a22c6402184110eee1b2c3ba86690ee6152c2d183b307620b9c1608deb0b4e2fdc0a18473119507060888135826a018402b84b10382070e49084dd143d07060f5864d03f504d608f806100ae02fc4fd861f0ee6199c3b686df0ed6070409a87e902c2288c4d1858b0fe228920e0c9fb14422b3440e8c8d1c022a1209ac0bf13f606f208fc06100ae02fc4fd811f026a12c454a41358222156208fca1b1d8e29f208cc58b1c61018602b80bf13f6187c3bb86cb0ed61ba43b686ef00c204642c38111096221941eb8a77199e047c3e781f51469047e53b88b1134e28a408e82771af204d4706411980c2044408c811f017e27ec30f8391047607045208e2915d107062ae8a48837b1e6c30f411f8232015c59e8e690385046608f806100ae02fc4fd861f0eda1bbc08c81bd038204441ff85190ed61ba43b686ef09261f2461b8a2f039613640998e851aea28b20e0c485022217620dec119023e018405f89fb022207040de41cb823a070e2108d788383187c3b6874b0e7a070428c84930b7e22dc53081cf1f6d070630f876d0e961cf43598356837f145429641bd8c3e1db43a5873d0b5e146424985bf14a9046608c806180ae018425881eb0b0e167c74183d70996371a030c0bf00ae018411f81bf039606f44b084b11b8506f620889fb0c3e1db43a5873d1632214433e8043096206f444884dd11b506f630f87730d760c3c11e87750cd2070408e8fb7027e06f40e18c34838304744af8fb7027e07340e08c348397256c25884dd167106fe4fd82f7037e072c25888f68397187c3ba86690962146a0dfc9fb0c3e1dcc35d830f047a10443bb86cb0eea19a43b6874b0dde1cf458c88510cfa010c25881bf113a137426d80ed119d06fe08e8fb7027e06fc0e58c34861f14642d883f10a850bde4fd84b10c3e1ddc365876d0dde25d426e84db01da2bea11ec5190b6608f211fc057096207ac47081fb8842371a08fc4b100ad018605f8057172601844b188df1f6e071c2588b4c80c302fc5c980570962260c7db88f9112d015e03080bf13f6187c3b986670d76187402b811f15222a8c552837503f626ec3f88c73154d07ee30e822d18e608e4553411f80ae018405f89fb0c3e1dcc35d848f061e0d4408f81fb1526005c1f78321153907ee05f89fb0c3e1dcc35d806100ae1874247830f06a2047c17b8667090e0fbc1908057061e0d4428c80bf13f6187c3b986bb0c3a199c030848f023e0bdc24383ef0a8e3eec2d9845b0eda1b7c0fd823f0d7a3fdc77a85b1002e271c4068398890f26f43f88c731569116e50e801707de2894190c5990b0636842058e3e85ef27ec30e822d18e608e4570411f93f6187c08f82f706420f964dc8ed9152d0c8628c89fb0c3e1dcc35d832107de151c3b686df0ed63eec2d885b303f608fc35e8ef51fee1fa440489c107333eec1f7861f0ed63ab43b686df191a37fc76184910d820e64176866486432abc76c89bc85ef14643b986bb0eda1cf450e87e10fbe28844d183ef1f762c641f182130432151c2d98a19047e1ae4328848706561d9208fc51913f6))) (q (q (ReplayFast.packedGroup 6 0x21dc0db43eb821a0faa000c10d0002130a247c41703b50ec613282590edd022e0458d17182a3062045cd170762104c6e88dab01163542243c3790c860f32242c50f0e4d11ee41f8cdc859b1c3c71f8d791c9a2e3472442cb9c32385c2098d0a858b0b1416682cb1c21116e4518892882f02c406081e8880b148c2b28c0b07c10ffe22b8fc687e30cb430b8367073a0cb430b8ccc87cb2dbc7708b7287ab1a5c5be43b384de3df41e243af879a1d741e240bd90861924086837907d602f40728399075e1a4c3978457006614341e683c705fe1b64143870e875f19241bc850d079a0bfc05287d91f3233a42b2825306910e66089807681cb192454740bd908619241bc80e504ca02f2072c10d07d6210c048839910ee105c2a88ae70e4603944888e69068a24245cc8ae3075e285a1d8cd41183236fc0458d9c875f047442343998c9202443a382c98c920de428683cd04c23a740eb85fd065e1e943c381b7887e0f82072c64906f2044c7978f75013d0006259810d0592190c1bc81b71ee20f147498f3501ca0bfc0008394836f06dc754839589a613d21a9c35317850e4e5e281c713410e462c78e4c86af3f1c60983cc86a73cec5d94351818a3ce20dbc1b7024a03141d4432589e632e215bc2b717bd0c8626d8bae861f31ec5de42f79d26304a164cc010c260cb472e86431e820e7412b8ccc856f12cc63c42a18c1e321a14dc70d09be2162148cc610c4109e655e87ba84772c1426f41c38ef61a1439240fd897a0c9c168869081db10d466083d3089a1bda011c2791811005614880ed002a08ec388401585220054086802301da0054083805f042203f43948a1e81fb1374394892080bf1edc5d480fd02161c32011c015021a008c0768015020e017a011c0ed002a0a3c312876d0ed61cf436f874b020e36140e18515001a19f414d82150436201449f84a9191a136c77e8aad192a380425c885707c619540d1872107aa10bc22580228537137414d8605020e12a449d429b89b21374312876d0e961b7c39e876b051e041c6c281c30f4e1eac49e8515001a085425c821b10ae12a46468dff07c624ec330832303461954214872109a20f54270802284f73b6453b40ed84f603b43fd423f810a020415b40ed81da12a400a41a38cfa164c21a82c90d8d03b613d8015096a0f5c0768607047e18843b986670d76005415087b7020e068c25c829b01fa042c38687bf05ee294c00b857314c50bde26e8e6d1b763f4448542a181da00543db80fd02161c3462540ed802a12d411d823f13ca157449384c50c0e18843bb86cb0eda1bbc5d280ed145d0a6e4748924847f08fc148c4b5002908fe11f827b821a005211fc23b07ae319a11dc107002908e61088fa683eb0e8465941bf8a3a31ba0d1ca65125d05e65d48161821e247a08dcba90233043c05fc1010f6e1c3202bc091084e32ea00ac01515be068c08d8235002a046402b80bf0c4a1ddc365864502c2201c08b895282c3046c02b8015023202fc312876d0eee1cf43a586450d963614403859b16320ecc1488435022610a4222813588f6027a08dc057002a04640f586250eda1dac3ba87770dbe19a4365805f0c8a371c2c185870ae6154c40388571b7e3cfc19f87390bd6370409a8413022e050c465405f9b0a201c76c81c280af017c08d816100be08a4010805702d6005408c861d017e18943bb86cb0a96168c1d982e71dfe0ae434784a50b1e379a0b0c0150232015c02f80bf004207ac0b5859d04520c2415c854b094a391c022867f0bb5017e02b816b002a04640f586250eda1ddc39e86df0d9605e402f816109ca02fc6c2854b0b460264252885107660dd4173823b0572011467b41618232015c0b580150c4a1db439e86df02f2017c3bb86cb02c22a7c2d0816b0a9612941d982e7071d058600a861d023207ac02b80bf0a9612942c78dc6817f156454a405f83d6017c0b084e50aee02fc34f8dc682f308441168b190682288208cc111034604640bc8015037e07d431287770d961dcc3338ae1159608e473688a08473073c5b381171cd507d6312876d0e9626e454e8a7d1eca3b5c54c41bf8c4a1ddc36581bf03ea281c4628ac3198627020fac6250eee1b2c3b6873d16321b343f588ad1346330c51241bf87ca286a08cc11902f2005456981bd8d9a289a0bcc1790347128c02b417980ae05ac555827500ae05ac555801502f218943bb86cb0f46231456181cf13ba0ecc173809d097a0594080821e82c3058402f4179953e005602b84a3002a31e408886070536005600a823502f2005402b81a3037a07d476b86070c3e1ddc365876d0b7a06fc25181eb1cf2045c6708dc883eb00540bc80570b06128c0e6c1eb1cf2371a0dec607002a187c3b986bb00ae05ac11684e500be1db436f84a51d6206f20dfc6df1d6229e20d1c17900ae181c30f876d0dbe128c7588c6682f304440bc80570346128c303861f0eda1bbc36f8eb10f92073453441bd8c0e29e411c8a7282f304440bc81a30c0e187c3b6874b0dbe005476b8e051d6229cc4d38f651451068e30e805702d600542d0822d10ca13941c781a302f2158473f41a3997609940484179802a04662c181f4817f162c28b405f8612167408c811e802b015c2518057017e017c0d1811113ca122c252860710c621840218e710eda1d2c33e85150eee) (ReplayFast.packedGroup 6 0xe0431a810506860d1c0818113062a01dc08f8e088313062425b8105074206dc08280df06fe06241a3857d084609c413682d304bd08be357803483130624259822f020a0c861d081b6845f06241178105021a1f9c251801519f20e840868e6912121434672418981be0d1c0c441ed83da304a11ecc41088906260c480df07023f546c187430729062611e81050742050425380150b7a33e40c4423d81be18e41508843020a037c31c82a10479097e0748318847b00541a1863518de044c08188890d0904d667b81351b7d08be32082a084530d4c0e385a71b5d079e2bd8bfa81bf044406f41c996222d4c1c48aca838f097c5dd41898b1e396a030c27100c209b209bc8270fb5037e08680de81ff071c0e28b5081bf03fc25880de825f13645dc40df81fe040c08284b701be08bc11083c3002a25f2091c8fd0392239208fc3a10245037e1a480ff096212dc06f812f0b160c2478c8fdd04d1037e1a485fb01fe108c21080df04e203a4082811f04da09c41698318823f0d2407f84b1020a1294197857d086e030406284fb01b20e5207fc493023e12cc09b81890b4603fa0c4c137020a02d405581e7016e021c04281890632005444080a50f3e20e43ed87cb0b2222120dbc5bd002a33e47cc8e2e826f047c2868136831311dc08f4137823e128c7348103096604140c483a7160a005409b4189823e12cc251811306920cc45828105002a39a409bc3a1090e005423d41358826370208fc105023e02ac682839902472af409b81eb0246339440b882c82471e5c26c8792823f048c3b1832f0f0e1d8c2fd82290bee062408f85fd07fe168c190838e825f17ec082823c824706dc1178123026a06dc1a28221045e1e1c091810503d61f9c1d985db0bbe04bc271875f0985138e1d08015094e08c4243cce5121104be0188133025e1e340608d6e87670e842db865f0cfe19cc0ba895484630f7469941b78246124c1a485fb01bf176c06f4123892604142438231044213c43c381230be617d405684e3094e189c0db863c815b183c0564123890e0d140828231044213c422d8787074207ac1d984e3094e048c2db8ce50e461abc76d8fd51b0634bc68d8e4f08263952091c95509b6137409186af1db62e8a271c1eb09c6163c1ee43b392ee0eca278c78700623f5409744e3802a2422243c4870927038c1cc448786920cbc243878688b70e840f5896d19ca116a243c349065e121c133832104a2123e0588ff0864309c41a485fd0bf60414190857b07c2192c67944878bfa0ffe1ff83a91f8d11ee4aa830b89b62ed208fc229023e15dc18541898732011407080b10311110e06080af063110de18c8eee87872c141e18034880b3e647254105821a04120d0c1a11b45041608284b100010f7e39d875103c608cc3b881af075f110c0c64105822204121bcc58d18010416081810509ea2af45828aa0820b000423981048593061422241058222041214ecca709a5041614e8405000212dc30d87a5059208843c38105068a08a41178379075e18c42ff83df12b110163d282c904421e1c0008579004239844be43f189b22f021f5cbb709ba263a082c11105921e9411081050f0d0f7668b8dc7027635e212fcbab09c62e4a082c2c90002129425b834504be0fac1fe8e7b07ba186c08285fe87d7094c17f826104be101430d83eb1db613d21f5c3df076702442ff43a9886e0f821abcbc5176a138c5cc42c982223a7416485fb0bee17f41978e5d0f4a279c58284f48593000416483130b1609c2164c0011d3a3974197835704e2099c2be811105910d5e1ab8e5d05fe0ea474e832f0f4a00043c383fd014a33a21abc42100010a76252800083131a4415740018002054c3f38000817b0f547cd89ea8003044405e84a3000102f604880bc820b001c344868704a6041205ec001094e02f47a183791c0e0a7405e83791ca6163c72e822100020cb47a88859189a25641458357031225e42de870e853b02f472e8001053a021c76d83b2864309c42aa8266817b0fac41980010f4a12640818321017a1f1c1a28722817b04341bc8e9d02820cbc2c780bd05fe0ea2190c40306410fae419810d00020de43d2810307d60fc41188221074e163c05e82ff06223f54744812f0f0212842fa83e087e30de43d2810d1d3a05042fe832f0f5a163c1f0881901790fae3d2800106422c141d9c02112f90b362de82cc87533a74136832f04a10c864bb87ad18dd0b361ea8e4c85933df42478250856f05d401f4097888a025c24040018222000206fc5df04e10006086837900020e6418880df01ca121c26141b983520ea205ec26f076635bc7be8649091d022e23d8794800306e4045826700023a742fd8f9104da17742598e5d02060b243498877129e00847d4883d017a0c844cc41b98002022c74e85fb1f220fac197828b1cba013432483790a1a0f341e385df05a63df412d85cd0042364421f82b68117022c525831306f200043438f56811704340458e6909260de400083eb0c92143428283cd078e094c75183f110ee06e42758f91087e0b346fd43f186f2000432483cd078e0b543d2802112ee029467682b78e1e0ada045c3eb092600041bc864909e2040c08683ab0a1a0f341e382d5073a3aa4098825307e221dc2e6808b1095124e0008379092513c67de8f92892719242868ede836f)) (q (ReplayFast.packedGroup 6 0xe647d084e8828f0424004861d1bbe11540a384a51f8e120440f84bd01623c3a0a3cf59020e027474d8d63075605cc5d08411084201366e38d1707ba35e46a481930ffd0026084837d0c3a00240f1804d0b36191c7d882310b3606142188473088a2e842848e9f094102b630e84c2809b0024084818503c607640ac84a5009a111422a8c12809b042400481d903c6077c0ac84a5020201340f08633033602b43d9847b03f6051c61d419b821200240f1861d03be07640ac84a50a520dd42c781cb08ae304a0acc2e1090500260048109096a12c4087815902db08cc077809082b30024084863303ad03be0718076801305b408481a100121294254837d021e2174323830309fa01dc0ac4009821206840b68101021e05cc312876d0ee61bbc3a58667037a0dfc241860707ae1454262835514f226d451c831b1fbe3f9413b852f1dc616ac384843506e603bc0cd82f100110686084816d094a12a41be810f10ba0684323830309fa01dc189868707910686651861f0ee6199c3b681a1037a0f5c5398dbb14f105b630e86250eda1d2c36f873d06da04240d08b1910a2010c0de816d1d6213644da8a39174209dc20880ec890706f40b683d71eb911ee7bb85fe834329dc2448ec713a106760ce81a11aad06760cc819d1aed08c62f9863c82db11ec53441598aee13aa09fc4830e89042600a8021021204fc303816c827f04240ac813f0a2a18843b686df191a1d9418e816d84622b2a09fcfcf0213056409f85a306f604243468d7d1dca181c5878f44827f13c40ac8a270f5e24cc31088610eea1a3433484a309da296c25884b514a222f47348f3f023a3edc203813f02f6104c69484791739056627a85a313362c8463b837b0cae04240b68159176113d653b84f19db20f5c4e444e989b22c1a271c4e309b2136c48b44e393ea137448a449d809e1b0c08a4493863e175a1ecc38707b1121e127852688f73b64501446d862615dc42f43ff89520ffa22dc785169d10de08087a087ff12ec67743df8332324210ec0d304390f0e0d284d28733310c5634397816213dc1e443959d161aba1c7c37d1d790dfe53b85d516410d2653c8ec716490b962fc853885c3028414e42d394ee26d47b28a38845f3f747e1828d005e1c4a06cc0d9198d052e0ed814b06c908960da84d283e3076472f41d786fa0f7a0b8c30503e1038607082b881b3036414e41339df61ab2089c1711f921d0a084c6491d790416100873e82070dfc1a482250f0d027e04f8ab70c122b6204fc60b0c1a2e42032c97117350086032832d013e093c010861505c1008604f80210c1e0194196824f18ae03c40a48d548043027c0828103004218bc032832d0c2e093c1b38d0502120cb462b861706ce06cc086cd690539040e032832d013e093c62b811102e2008428284d2804300840888132813f027c253811100ca027c309832d1e860e5c0818113021a3554123839503ae095c7688631045d08d64c384dd09b225ea110c91d09ba2802107c43b09a234ac6c1409f8222083c01083991112019411a81d70226027c129824b044218642cd832d1e861e1c66c846d0db6111409685c70d5e07c43a7409f80ca18642cd832d1e8604141b3836b07da04b404f8db908da0b4c22242358226040c25480650c3208d47a18473065a18d41ca838f00560b921ccc10d041e11cc27443919b162dfa107c20f04420e445828abd0f0d0e4601083ff046a00847cc85bd0721083e11a8113021a01941968f43020a0f0c5828abd0f0e091c107839910210f0e01083c307ff12c44be43c380ca08d4089810d1e8604141e1422f8c6e25643e2822e839738fc0e58e36876709541d98076876302ac03b42e580ca1f9c17241b7836e2672010c0211e8601921d3cc330617012c36d4021846a0084032832d061604141d883a7005600b405a80b90a4e2fc442c43a78952044423986190b360cb408981030fce1b6c1728033072a11140eb86af09d6178c12b868706cd0b9601a83a7048e0b9457243b387da0d9a1d8c3b108ee0c2a1d8c30b08e61874421439582260eca172c5e304cd028e17280a2865f0f7469743159842365c269420f888635b47e68677041d0c2e01083b1062a0844088830b174d0c561d8822104220194088832d072a180430f876d0e960c5419743b180ca044430e83b109ea0434089810509620f0e2c7881104961f9c12fc25f04e10ece31a838f0e7d0ec6032810d0206044c088832d0c3a2af45828787048e20442528d550bea083c1448ef101821c4a1ccc269084e099a1caccc7189a3b6a1c7c63b0d5e22321c0c6050c062e22197cbc917a62c5c5058f65179d0c2e18583158c3e218c3b6873d0ed22f5a185c5e9001908c626e894881ff03fc11881cf131108c647280ff12d1082626e89a0836f13745e041899d3e377a099c30b1341048e091889a80cb0434032411f88fe21a206fcdd300c101960db818908e6041400a80df03120d1c1978315070207ac08981030b5a0d0c08f83a10c6a200403b80610066082425381330816116c1188064841308241d0883d19f2130c7848064865f06242c587e7020a037c0c48589002a0dfc1c083a119f2162c0f58113068618d431d86db088a11b44848ce509860b4e7e2849d18090a8620e83b0823f0624239811f036f11dc0c4411f81be18e415081890aee) (ReplayFast.packedGroup 6 0x130c324802706fa02a2013c0031f16093c2618555040a092c03a8eb704a6077c0138447050611fc06340279a2e014c70683ab0696077c70f805b0e86034c15e8d791b4a06641ef80271e5e0f7203acf8b0986092c12d81df0b9901361ea8d7b11e100de7c584c28007000c2588036804f387c696879105b23522001c037084600dc0018617049e0e642be802f060a09b403a82368007009c01b804d00060e7417f847480070c4c173837908220d940a2805b044a030c0da8e87082a000c07d810c800734546e28df91c9638f40688002809b009c129825b048e0bfc1828037040a013427b810f020200d4189841102f6030c0c781d91d0e083c2798e2d1b8e345c7068de31c92393416380d100fa00ec2298c3482f7043c080803505fe0c44345805b07f6366c3c08436809b0bfc27b8311060a2e7420883ab03ca07c41128dc7009a05ec6a441f1980638b46e38d171c1a378c6a48da501a20ada0f2cf3f06263db40508e931e6a05141e18e87079610f411740fb8e120d4a013c03706f203ec1338211004e0e741cd841100b607c40fd84fb069613cc0f286fb0d5218845fa8c9883f7016c05081e1030a0a7406384f3088e06740fd8357038e32643548c5d168a2c5a0fdcd151bf238746a382bf01a601e476641f180b608441a58743053a13cc39381e50df6071c62e8ba681f7009c340836106b2091c1ce8037075603ec28d81f102e60df40878101006a1abc210827106e6360c78884d10302067419780d883e3009c1b083590ac9079627983571052242207dc027048e00dc1de83b71cea03ea086c5bd09e60d5c20240fb86e61084138402783b6009c0a28364804f00dc07d8d9b0496076c08684e703ca030c0f881a50356171479f83cb03f609c401382a307f208be71f8e491af23d1c387848d15fd009e07d80c303e2076c1478f3f079633c40d5818f1c6e38b470f8d171c7e39246a4804101a60b04227802683f7076c0f883c31e7a0de412b88dd00963094690860112fa249c763894c83cb00dc086837b04963cf40ed8485030a08bc15a410d9e7a076c797810d018607c40d281ab1e7e0fe4222410d849611d207dc14503b500de01b80fb073a0e6c2e6403781f61924277873b006e04340ed83130a1207920f9cdf5089e37e20f2c1db05fe0c4c32483c709de07942c78dc7050607cc434825903f507ce71682ff07560d2c13f836504da37ec6b482851b4a07cc7064283888e10342e28e3f08a2393213fc2051c1a0b1c03e8d1704a6378c01d80d1032a30d443b81ca821b143407dc4c3006f12cc3098c55190a04341ce8283006e16f4291827f01f5099627985bd07aa0f9472540fb8c260dac18d8c55190a16f43218fb31ba605cc01783ab0a5e13b427884f301f6067406c8d2f038e0f941a98d7b1f0e14fc2d38329177d036668a8e351b8a20a42a3403798aa32142de827f0506184c086839d190a148c1b5833518aa16f406c8f0709e630041d582f106220ee41328b9d022a00dc1e68d2f045235ea1e6c19d1a2a371437a88290a0d0bc614182f11ba602cc086839d0506184c642852306d60cd41cd80c700e60452178c54304cd0a0e086839d07363004309802f18aa321432183590d02097412b825b0ac23ecc06385bd04fe075c2de844706fa0f347af8cf1075613b427985ff189a3aac6af8f2f033a0a0c1f28353059634ec178808909aa3a0469a42839a2a387406982828acb3dcc2ff45618c2632140868359005e3cfc39f428385063874705872b1bc104de09b888089f3094c15a445f87c2128422f84f88abb0e0c04e8ddf041e06346a786ae8ab3087c157452d8c3214b22aac5a1045a31147ee89d88aa7118c73d84d08aa319241be873b1fc215422a7c4b50a3a19247f0859f1e7e327c39c8f990b7a0a2c2a745519f322084054454f96fe2e645ec8d3d07de384a2a5c61f0ee6199c6dd45498a9214843df45499a061ef228ec5730a3a323c1278d9508ca152417f85c28a93093c28e8573191e365423285330db23cf22a3c03d0a0d0d36309856f0c5a18dc1a645438c26129c01783728a5f184c253802f021e08da1b6c61706d90ca65d885f1172909fe13f8171065114b619a87cc8a4b04b40d587528a470144755813088b7116c14e410d894e148c6008c5506f20bdc0ed825b1faa143a06cc10d01b1148e32184f506fa3004799850e8a3718dc31d83cc87873cd41e1451799962fb2287cd23194104360868e028a13093c30b8649096207947d286771a0e04c40ee8d91078e15ac31d8b9d08f513ee25284ed048e0d941cd84f7873a11d227ac37d073a3342278cc2904cd08966b48225053913b60878101041e00d203ac57d049e01d4027826c89d30cd40788374890727ac10b8a50802f005c6dd447b8d26111200bc6b1002d0f261c88bd8873315f43eb4375849e315a1b9c04f046d0db662b80f11aa90c0e0428081056907ee13680471001077e0ee8e5e83af0b6c7ee8366837b030406185c683430214757402f805e0ccc1238d5483370ac47ee826682db192c6d44159802a00260108008828f15ac20d856282133c141e340098212002408385a302b2051c08784b102d9056604e837d0c8e0c3427e8f1309cd051e084814703b20024312876d0e961b7c2d18ddf0f8a10a422a8c1305fa129440f84bd04e6084421a8a7705c2)))) (q (q (q (ReplayFast.packedGroup 6 0x39a432981330d2a2ea425284a70faa20f2099c1f31bea122c03d8df10182012c04081730266082c01a83cf0faa0fcc7b18f67058237b414f8286826737d46f4841f1e4600447b187d507e503de0d68d9300f606cc6f880c1009602046fc819701e20d2c199832d09be04b408a83cf02e6134c07b8de911f60dc40908af9099a37dc1ed8df503e61f54331412186e201ec216816281ef309c14340d5809602042fe85f702be3e1c09c8c83056601441ad8333052e122c24d8df10b6a0f3c6fa81f31b2601ec3ea83f31ec63c8c7b38de9059e0b746fe40c9884e37ea057c41b0932080a055c2931bae1a0c6f4408f81ba038c69c8d0101561ab40478dfd01c602cc05880af0faa37ec2e989f6815f023c6fe80e301ce36b407480f701aa10540648df7015e37e424a814504dd032607480e71b5a038c0478dfd01ee035420a83db0cda09ba057c0e71b5a023c6fe80f70192037469c80e31a0202ac33a86a10cde014c057855f024207440b981750e86364a090c0e91bda02ac0718d0101ba34e4174813281ef065c0ca81931bf237c46b284971d3103566fa86750d4219bc79680ab011e37f40718d0100a6039c6d680dd1a7203a46f680c9015e035422481f31bee141407b848b092e3594090864f1b2503de2828e99036237c46c983ad0cb903563378f0d00f203546f880f709163a646fc811f1aca052402d40ab81c6340406e8d390072039c05781391f0e016c245849b092e37d40f980ab1e5619bc78680f788ce37ca055c0e301ce3e1c057813900b6126c3ea408f81c6340406e8d390072039c06480ab1bf203dc3ea808f00da057e09c8f87092e343a047c0f71bea11440558df901d237b416180e31a02014c06e8d3900f2039c6d680c90cde023c36981911b2503de0558df901d237b416180e31a02014c06e8d390072039c6d68495082a03dc3498df7089a09f46c9808f0d5902ae0748ded058616940718d0100a6037469c803900f2039c6d680c9015e114c0cb815f1ec63a3c6fd842101561f547bf80f781c6039c05980af02720d8c7c340ab9a023a5409c8f8700b6122c24d82291be9023e3388f550cde03a46f682c301c6340402980dd1a7200e403c80e71b5a032405580d50da637c40c98d6501ee023c0b989ca815702bc05880ab089a37dc26785cd1d2d0b1e69087c685670acc7c342b785322e0436742439f5a1b74376831f07060c9c25e827305ce0ddc3bc81570376090a141c38905050a9e68182231d6d0a8e1168eb70b0a13941518bd910ca097c054816b07221e0c1518f010b0a139428f88650e720a9c7cc8e40854f1e0c116825885471684153816b05450a9e3c184e500421aa41bf83490a962c6c2ea8a728547097c31e429789be196212fc5f30bf217ec116825e850b305c76742839f5a1b7436f86ed0e020d3c398427f8c8e3ee2132ccff18e5097e29c86330bfd09667d485bc84a70f4c40a86d1011d08d622c8c06845f0074752422988ce0fdc71c85411be507ee2c084c283f3110437341f1894e2db20f2c27710fa3eb20aac5890e6a05540fe41df8b12022a0e6c019076106d6310860316f1067e15f87368333056430b81590c3a166c0cc87c50f6506662bb824f1b2a043c083819909d610740774199821e15dc1278d950b361f142ff87250a2e0f6c23b817b87c2100c5d041779a2634542668cf4828b153443f411f9e5a3c34246844f10b607e207dc40d081602cc79440d99e7e102a05ec05300b23442035c45308a238f2033cf3f022a137c5954025804a130c0138067008e01dc05783ed0a1d019e013802509863154033806b1b5218dc315826f04da0c1c153823c80cf009c01284c30c26019c79f806b017a087c34a8b2a817b130c13682670c56168c73a82a9186501ae309802f18aa0dcc13384431f9a143a033c613044a0d941b58fd91d82134a012c02518aa130a012c025048e009c03384c30c26043c08080351faa3c9c2ae406780ce009c0e64067849e130c309824b004e097412d8257097a3cfc2058fd51b06016c033804b09be0e941b4406780b612f40f585a3051e0ae4581829d00ce20a41f281eb1cf204d2033cd2f1a2a351c37a806a804b00943f3824b048e009c1b9825e806f306409d84131ae500961258247050e093c2c7861304ae096c12e8027006e18ac05e84ed02e6184c07d85ff06b20d7408680250316103a012c26509e616f47ea887707461f64165819f026a00941d682291c55009627989db01b20a5c4238d2f00ce0092086cd1f182503ee7ea805b074a366a05ec3350dc100de1258247050e093c2c7861304b609740138f3f0816149c2de85ff09be012c05e82cb1faa116c4ae823505de138a013c003004e00dc2c384110a520d2c43280751bf638dc70684330d721a642118d17007a0fa203ac1ff02ed00de0138003006e01d42c18c490626047c13740c781c621a203ac02700ea000c2aa851d01f61f9c06340fb8d52084430f876d0dbe1d2c1a0834905a629ca063c2670b3e2ea41dd8676806f00dc0014075800600dc0638075023e312203ac003006e155403a40c78006009c01b8555018e09bc18980758a3a01d2063c003006e15542b9858300eb15442a740278006009c12e82551d6d009e00180270b0e10442948eb71a2e38dc129803d1c3e034c03786710d320fa2013c0031f16) (ReplayFast.packedGroup 6 0x4ac3a7852d17f206b412d8eb6835b08b429082db1db902be1968333066a02bc2d187c5035a12a401a811507b6377a057c4a9015e0cd4199832d0bfa168c3e281ad006a04541f089cf087606d20e4cb270e2a29ea057c333015e06b60b585a30136013c2dd40af8bf605ac0578e74830b163c16640fd867a29e2057c4a30c6e05ac05784df06060f040e440af865a02bc31b85fb01fa0efc25286470c3205ac0c282b50d22031460940fd895218dc0b581eb01fa06140d680c1025a06a47e184f906c906b60f78f8f016206b207ec4a903d617ec30c80fc839336347b441bb83b6192a0dac3351e6e34941d140e1808a038403b4123867a29a207fc0ff024506c628f83e0835b3f0c15a4081810202140418f470f221f4a0d2c1db078a18d45ff84ab004d067e79f8406832f0abc7ee826a832b008453c41939f5a2c420c8c02114d1062e7d08b10830f2c6453b417f855a062c5ce417589121d6c736416f8042129c25b802482c716b412c415f8c5e0a120a8c7b70a91027e4fd809e809301241d9414d8822072a099cb7502662aa201dc03b0f62067a099c14d0b0a04cc57b834d0f7e2ff428889eb16f60f540f2414d96fe0516312876d0dbe3eb457b413388ee3154639856d0b5a08443f281b50eda1b7c7d0885482633ebc5b641218b32099208fc50d021904660e483a11b0103de58088d5023a2a32079cdd11b9a104c67d40d58b0e024a069c0d3097212dc48440d38042034c25c88bd1c52235a069c4a5097223ca068c8dd0c950336269804f1859032e29d85330a3e088a064c51f0a7102de05b80b90b8d02be2548f3e815706a420b8ed51add029e2fa87be812704643df408f809603cc0c08114811b180c148854480f700cc00f823680f32b8456d85a715bd01be6f78d1880db06a476a40639ac63a14269403f89720ffa01ec63f0aee2f8a01cc021022900466f9808f002201e4680806d1a7200e4065803f0a1a14146d68df9007a37dc22583d300de364c031807b0e41018e0798df700c610bc262816e80f73a3c356406f82ea094a01ec011007a01bc251869280db023c008806300f2340401f8c83173a168c0368dd7007614342828441001636b46fc8df705520a940688197089601fc6f68de9057a3dfa036c011011e018c5ce85a319060ab4005403d9be600442868dad0a0a37e404780791a0203440378df5007e104c01e806d0cde047c6b2814911e1018e0318d390316004464182f880c737cc0088063019603346808dad08e23d22031c01100f63594020817309fe00fc286806280f70104008817309fe00fc07881491fde37e42868dad032e0a0203cc4b100a5018e6d6809303a5014e0a98dd28023014c01f808f19063d646808df3007a01e400880631bea1f5405d86a50cf23a540368d3901a60aac6f64063882a115c609859b09fa061c5ff81eb085606940d4800109ce134c79f8f2f186500466f98f591a0200fc0478c831b5a034400880630faa37ec22b84810bb6174c2f18dfd1bda0b0c03d848b092a02bc0b58df908a6023424d8d9315023592046c34303063f640ed838480f7130c2ba887680f337cc7ac8d01011e054425484b91b5a00443ea8dfb08ae306c43b405380a6054403c405380a601e66d6808f1eb234046f980d100c600443ea8dfb08ae1784240401181a2018c01e803f00da19bc3388f2d0d3202ec1f38df5079e004422b84070916126c37e8d6480c700f401f8411082a01b46fa80d50ce1014e03787e70c7218dc64180531822304a029c45505923a4a01fc0631a723d64680803f1b5a04e4047850d00f607a421581a71bf235940298411082a37d40f98df3091a04ca029cf591a0200fc6d6808f0272143403d81e9035207ac20b80631a72320c7ea859b09ce0efc6f680530df21e640554053807e36b404781390a1a01ec0f481a91be207ac6418f591a023f542cd83bf1bda0b042158df9031e018c69c80cb00a601e433d86d308a637ec0538dfc80f705cc01f8dad0a1a018c69c8f591a0200e40658c8302fa061c6c98df3182201ec208871c80f7018c69c8f591a0200e4065808f1d1212046fc8455011901be2108dfa80c700fc6d68185007e36b409c808f029a018c68080531be600fc6d681391906063c0d281ab0352364c6fc8df100f60aac6f6844101a60b046fb83d30896311c40a40638272032402240478d4a03da01fc139007e3404023808f019201da01fc1bb0272018c7c380f1007e01bc24d865302620db4061872c80df018c6f987d51bea00f406880d50ce201ba06ac699017502361298df6807f018c0dd815f1bf2065c7c380d100a604e40478c830bee17f406a8d3900f200e40b1834b06b60ccc1968df11be605fc01f8df503e604840468d931dda06b43c084d0811b37e40cb80d102ea0232090c0c1057601447b3848b1ec6119a046cdf1007237e40298145011a37a447d8120811b01e414382dd051e37f404682cf1ef100fe0788c83093604c46b480b51b2605d41298df707b639ec34987c7028e375c16e803f1bd105fe6f9803900c610443ea849b0d261cbc6b48df71e7e364c0b9825282c7035469c80630376057c7c380f1027239a4329848b1bea07cc3ea81459be604ce1e8817f07e503de33c87dc81ab17f403181bb02be37e40cb8f8701e20344029813901aa06cc0d68d9301ee)) (q (ReplayFast.packedGroup 6 0x2c42062cbb9007e280a024c5fb009231c2039c0730489030e0398650817b00b426140b79c6e070471f40af88ee160c0a882f28117085c5f38c50802f022c5da8017096e2dba00bc08b176a12ec00b40a3845a017a00bc017176a022e0108a5f0baa2c2a00bc01701162d2200bc4a71706008447a8c8500362eac00b8bb2811712cc2538b8311ea0eac0518bb318aa2b040458ba28147129c5c180a3015e3dbc5d58017802e2ec2057c4b3094e2e0c208886b0c6e18c4315816f1b420d345d5840b0a55028e2598ba3169223d45c18ac101171bfc585408989aa022414a8ddc810329a4541812280d7124c07e404d882e056a01bc4710fce0244039850508e21f9c28584b301020a8c03f826104ae14c423584a31dae10342cf8c9f009e1edc286847708f213fc005817f011605cc0808183006a00447ad80a3015e0d2c01b805b00e2063c16280b707aa01ac02682cb0f1e16e205bcd4b1c42383c7178dc91ec2369a026c3d50a820b2c09a8c0f03aa389a01bc073002202f40ce804d059604d43ec878f057e01ac2dc86ab006e01ba057c4b3094611c43f3859f088a142c040861b0729028e23b85bc81170a8c03f85311dae013c3db8ea10c36009c1c240818b3e05041a38c2280ff167c29d80931a0603341d3407d98e624ca03dc383094e01d60c684d303560a72039c02110561fcc3be86f30d7e1bc418b807f00fa220c33e8597067621e201fc5290c3a0564039807502223b6453487f51472136452f862f1c4629e4087803f020229dc31282770eda1794001874b14e612941aa84350f66137c214817a80eb01cc0838ed900e60a3c0108a69117a29243f787f3039e2d9c312876d0eee1cf43a586cb195a045c17682e914f2066453984af09b228e453b8d7f00ea0e342d883d318d101ce0398ed9004224ca03aca771992061a039ced909ba064200dc13900ea006c0398091010201ec2bb858306263164273837d045e0dcc133825108ee105a040c0910b060c4c323808109ce3cf473e822f1e7e0dcc133824b0052009c2518e930812149466c4029803200a2040c09100f7166c721407580e6024400d85770b060c4c32381390e6a1d9c0ed837d045e3dcc1b982671efa0d841ac85fe80e7006c2c58313027201cc03a81db1da6374a03ac01b0b163d22039c58b039a01cc06280c319b101ce131858b008a356c1898425003a0a2c03981cd04ba174c03a839b15e101d60ed80a306c9006e189801b0272038c03a847319b501d600d8139011601d418983ab04aa108c02280ae803701ec045801b062609c413787d70492093477980810e9a156c2ab8789016e076c382815b034e077409c84a103f60dca05bc09102720b8c39a837d1e7e0b1a040c51b03723cf203dc08b0626033c13881fd04de091c03d8019016e396411b407b8626033c13781fd060202041af83610272034404882710116191c01380d71cb2179c03d851b01ce08d439c84a081af033c0fe83010dd50206045831318b2076c0408ca9037a1a6a068c1fd01160c4c323847d01a2316404081a5037a32a2068c0d103fa0c0404583130352035c3a680b71961035e13781a9048e0c041388599046e006465840cf88e6033a068c3130e6a076c654846f1aa5033e09c80c702720114045807506260eac057ce1f1a92383406786d51eaa1e646f1401b862604e462a8cc51d7e16240ef861103fa02bc00d80d110e604e403a89f3008a1e42068c04501f601d406b80d10f2226f206bc0450f22270a068c04500ea1e4429589ba815f331462a8589084607f203ac20500e902560c98a6880730bf40364007805a00e400383a0807302bc003c5a3094a128c01c827f000e0254059c09d047902be0b584a50952001c08780af00720444253802d002a33e47128d0d16fe104c7138457093212547c683f91bbd02be7a4807701ae063201cc4a7000e00b42518039002a33e40fa40398c5e17e42f98039139e21340ec843108bd00e63178188800f129c251800702fa060408084a5005a05ac7ea80391d9e207c73a83f5037501362de804c807303a42d1823c800f0c242ce818102d60ae408082b5007200b41cf80070c7e08440888157002a09cc0e440079cfe057c00340399e62191c186803880db3fac15c40399b120bd2016c4a5095200e406884a7015e1864016803101660384082872304fe163c03640e18c621d9c77c8090816700c401684a9007203440578619009221641008c4d1bbd01b60a68184806300b4254803901a202bc018806d10b200847b9406d8c3201260248090806300b42548001094600c4318876709de01b40484031895203440578f7310b100b601c822b049e14b4016816b0b4602bc3c683030bbe128c652402d807212a402780e1016600b4018809104c6095438340b38166128c0d640b3816621a404841b59ba602420d6c62f0bf218646ac871b09420d7c04882630acd038601c80af0c32126c6938090807312a425285a3007200740b5804b0b7500e606880af0c32038442c81ad0072081c2434039807202bc0708e0310b106b607080af0c321abc0108ddf1e7d03860b580e1012100e601c810f02d6038404e861902d6327415c82d101221a4201ccfc50ba204ac01c40d184be1684253816b045a06b42518cab17f2012c06841ad815e097c42c851f02d61684116823f0536) (ReplayFast.packedGroup 6 0xae25884a5003218943ba86c50ee6199c00687c5096e008426c80170c5e043c10780d30202192c5f681c31d7a39fc0c184d300561384264805c807736fc2088d31084610540208cf71b82011c05d4019897200ec25884b712fa008401d84b1096e00343e284a50c5e009c07f81eb0032185c23985bd1f3210846ea4019804200ec25884a5001a1f14317802703d612dc07f8edb087208bc1128f3f003221942398085082a108407380d71d820b6c18a8eb305aa1562073c24f1f563e646e440d786de2f642de8db0810b00843178027044a023c02584d30476334c7608c6c8033008401d84b1094a00343e2862f004e12dc07f8473096e008400c403b801a129425b87c509620214239803a810b0084013862f09e60d5c65c403b896e12c4484800d0f8a0084252864b01ae18bc0878ebd1b52040410781830c4600d414e803b157610840608d91010a3e641448a751c29035e25884b7002e033e26c8bc4811b11cc325401994ce12dc2588221036e12dc04680190e02045c63a4019896e1b7c1a0823907d5003601084b70b3e168c2cd84b1001a006425c8909094a18cc55e80270076033c4d98a6914ee29e4523851509ba073c08b89310e021d2c53a8a371eca16545ec85a50c2e093c3d98146819f008455e8027010a2422046c217102631d2042c0851f5a1b7c380808d17b62ef45088cc316c102364208a16810b2c8c5888aed13aa0bbc10b8703195900ee5368a0917a22edc5ad82ef039e1de458a4019896e12c4006859f14ba003425b80170042168c258859b0c6612941f884d9140229a443884b9042e009c06782ef16a1003625c8019049e185c252800d0b46167c010802f06e609b413482a106d900662cd85a3007612c42cd859f0c660084252803f010a00aa006c5a30962166c2cf8633094a15f400c800d007600fc042cbcf007e18943b6874b00422f2428c80e70b2a09dc25c8823000500ee5098a0f1d922852006c0190b36168c25884a50afa00842cf802b001a29dc5068a0511522742006c59f0b46166c25886250ee6199c02e8a0f1416031428c800d095e010c31287770d961dd4334876d0e960d2c20884d901da034c0e78cad16ce050c01d821d011901764ef89e11b76278a015c6250ed61db401f838100562d545208b570a3237fc574402b807e0e0431287730cce1dac3b6802b00ba39b45e3405d8a321fc453c8dff162500ae01f86250ee6199c7368bca803315f42cd859f096e00845ec8105003200ac02e808514ee1ad453c4085863e02147cf8bcc810b0c7c35a8cbf17a101762cd8b1f1646169c02e402b96b6035c5b040198b46167c31984b70042129425c80030056021400c87ed026e08dc6ed41058b4612dc50b40d7948e32fc18f8aec80bb167c25887f100ba1d6c06b81cf0972242206bcbb7091229a205bc4d9012901e603680b708ae067a00ac079002a0084082806b84223b5c651861f0eda1dcc36f866700d60d04040ca771b7629ca03ec47b08ae325a03cc105002a008403c8a790baa0f5c54540799f52328c30f876d0dbe01f432d854b14e63ac403c407d9f52328c7ef861e802b0054082861d08ee008462482111dae328c30f876d0dbe02041a084dd00f9014e32482330ea21cec0f18fb3071e035c75d8f9d002e014c0fc4105802a04140048d36820b00040048a6e81fb009443b8cb481f7008453740e7979e169c5e9407b8b4602747cb406d81f612cc073806d01f60414253807b0c5e071c192407b80da041407e80fb00f62cc425384bb108a041e0108026820b03f407d8105020e048c600809104c631c2091c1070c5e01ec417410780f6041c07e80fb0246300425d883102dd048e2bd80fa820f041c07e410581fa041407d82110a6a04c203dc0fd069603ec0918211026614a403d813189763dbc2bd824f0c62200400c816e824701b45bc80fd01f60eac30984bb020e0124425816e820f0d3407d40fd81f601ec6428b37004229445548b7301f603f462886df0e0212ec478894b1d7103f65b98a5109ba25bc07e8b751552120c1418af681fb01ec64480fa80f72de4036c06d01f6190c082807b002e0e3c083407b80f603ea036c0fb024601b400b807b89b203f2036c0fb096618bc4258b370a7a041407d8b7309ba25bc04e83830eaa12ec087816500f623c40b38169039e16f41ea803500da3e3c6e4412382462bdc4f5802114a20c7c1a58f9f0265048e07d8aa9166e27ac0918b7309762bdc47886ff03e1048e0108a51166e03ec0918b75014e12fc5be84ad11e20bbc5b6896d0e662bda091c0fb18a61b7425d86e9095a23c44b6813115ed041e4b784dd01f9041607381350b4627ac0828b37020e2aa40918b7d12da1c5a091c63b0c661d7c07d410781f6041c2d189eb020a05d459b41058b46048c0008a77020a03ec64281230b3e2dd455289e9197a2dda09ac59f16e9048e082863b02462df400080fb190a006c0aa88f082471724082800102462dd45288aa9063a32fc2d189ea824703ec6428585059904162d18104820f31545be410581f6184c082875916e904160008a5116f62bdc42089ea81fb12cc5b940fb96fe0514073c02114a103865d481010445022626a80891e2a34fa06bcfb51d3501ae0358a78814f15fc31f80a70c5903460c58a6880bf017c26140cf94d22ef450080cd856e))) (q (q (ReplayFast.packedGroup 6 0x18943b686df0042002400c892b1f42254200cc0210c4a1db436f84dd01a1002e006801500160064013803100120e0400fc0090042049a00cc00b002a18943b686df004e000c0108009049e0104017831b0032137c79f814902a6099c19f836505ce0f645204019802a00bc19a85fd0c4a002c0068b430082093c30b87730cce009c01885a3003e026c23d84450ad600642d284610b9e0b9c2ac402f802a00342d1861d005e042c04d80bd0a0a007c00a824f0c2e009c619811309a50106004802704f100be017804080870e1c013800300120b7a020c027002a093c30b800d0062000c6aa8c5706ce04a41f682fb074900be00a824f0292315a005c015004e003401885a30c3a0a8c12f86390016017a013c027001200bc2ea8b16807f0e0c2d1809d097a0264184823c805f010c013c6250ee6199c010861d02361edc76b821102421ca40408a78803300245e940038012006400a8027005e18943b6874b0dbe000c30e811b0242084428e803f0e52008451c403f80423eb453c8a7714e63d944da403580421b7c26e8094804f009c01a85d5162213744ab4035804e00847e7402f957a005c0138021006a1892013c015004212c425a84a3005e009c5758021002a128c25a84b1005e009c00487b704f100be31a809101ca374a001c01506f60c14312876d0dde000c0208211007e168c280819b04e63f740a583870e6200ba01fc03f0087002407d4041807e18943b686df001200bc7d080fa805f00fc0048b16800700fc0168009005e08ac43d802d0042000c020863101223a443b3402f86f60c1401081a1000618cc2f985fb056200bc0eb403f90ca028c2aa4009801a01b401f81590c4a1dac756876d0e961b7c39e8009051e010c1f18c0d0422086c02685150d46011c0168edb191a10a419f85eb0646068c02a80590922206a026c6250eda1b7c01f8fad1641010e02180478c4a1db45f4803e808700fc00486250eda35f404e83830b4615a410885bb006630ca01fc6250eda1cf4010818704221d2c53b80090a2a1a8c346803f00420564312876d0e7a061c108874b14ee002428a88510d46010c3bb86cb0ee6199c0238a79149224cc5d28a3900ae172c534802d001a3b6c2d48a5b00da10a425a83e3086a22f40fb8ea7038a01cc7a74047804229dc312876d0e7a061c108874b0012145435184771f9d00fe01086250eda1cf40048305007e12f41088186807f008401f86491f9d00fe0108a7702b2002427780210c4a1dcc01f8a7906f6168c07c85a502e239d201fc37b0b460c141818c59073a0e6c66c4009809a011c004803f00a6008400d88a713fe399c38540538042006c25a88a6807f008413d8009808e013400486250eda1cf43b585151632084472e846d00a600fc4da89d7141e180c6ff405388ee011e0298625008e0172035c4d1002d017601089b500a7013400486250eda1d2c377873d0912014c02e802114ee061c42885a90b4e086410987ef14e6093c0088a390ffa212413b86b907a63e24061842f065605741bb405d8c4a1db4244819480a718943b68489032a3f7c312404d8042017402680530c4a3b643b9886d14f1018e269801680bb01740108a4880bb3b64026405785d60e2a029c04d08ee00fa026c021136a17544eb404797d6275a00ac00d002900ae39d81af075e014a00ccb170042175453740139c6a38cc2668d9c801b12dc00684a50026005c2588019004200ac2b8809f0c3e00d63b686df016d00ae00684b10055006601a84b1003100ee53d831f164d00d625880d5001a00ae0098017019e0564097401992fa004e01580190ae212c40068013006a08840108a6708ba0fac420830e806b056461880c480270034258802b003215c4252803502b200840094035894a12e4258802b0076034c1c9803480770f0c170403580563b6c21c80191cc212c400684a50972018c55e8d5d01ee00ec02580350662040a01ac22f011e134c14e8d8f024a03046de828d06e236d2015c4b10c5e00d4015808d1b5100d608880190ae2003401c8159006a189201ccb2714f62f5450b884117bd00d63b686df187e29ba00cc01901aa1294006861b004211cc023814f06420df4080810f09622af431784a508d2108c210803902ce360c34584d104d610ec1038034808f0064258862f005605b200cc4a5001a186c01084b9157a18bc79f822f0032219466b8423043e10840304019894a12e4006861b004208bc317801919ae3dcc19b85fe8033129425c84b1001a11cc01080d300c62af42c38fa70b3e01fc211804d1b0601ac060820d003100e603a844109ad00ae04e837b0b461f142388469094a01ec08780750202059c01c8034803316f47cc8d3d1a1236dc09d8d6a801b12e425880190c4a1db436f8021001a02dc00b400d804200ac023808f0032129400687c5008218943ba86c50eda1b7c26984e1012a39e42814047808e11cc010802b1e7e129400687c50032010431287770d961db436f842301a6108402b821f004202540cb84dd05ce1c24656896680af0034069802100563cfc6198019094a1f1402086250eea1b143b686df1d66025427084dd099225aa023c02b06160034010802b1e7e30cc23984a50f8a010425b864b070a3af2015c47301aa12c4252800d0f8a006402086250eda1b7c0158021012901060108057004d) (ReplayFast.packedGroup 6 0x5c25d8011096600042c482f68003000c25b8001002212ec0148007002602440834013800612ec25b80010022190c00b87670b0a12742c4857b045e12cc00e831101b6004c1e3863b0479004e0018643002e1d9c008857b096e000425d822f0b0a127400e8003097612dc00080111e7e006431983b506a2004a00cc003076a1d841a88ebb003201ec79086e6803b3e0c0ed40178006004425b80010976300464287b50bea005c00e801f0a36076c2998ed3093a08bc06f401f800612dc25d83111ba6000c00f83b50f6a300400b85f3190a004425b80010976190c11780610152127200fc003003a005c3da85f5190a300400884b7000212ec32183c70c7614cc117849d00c100760018011096e12ec259801d1eda0c4c7ea401d800612ec00884b3082e321460084b71e9235ba00bc003190a300400884bb0966190c1828767015613ba009c003002212dc25d84b30c861d7c24082f71f8e0e5a008c00306fa00743af800300221f44003803b0c8618b47ac837d0462300425b84b31faa10fc6c1810900d605f4009817700da38fa008c0030c8612ec7d980310006190c7d986291d7e007473e857b06fa12dc25980071d12005c00f803b090210fc1a883c702fa0044009401f800618a475f801d096e12ec2598007194a041a00bc003003a12ec00380170036041a00bc0030c860df42598017078e0064031401d800612dc25d86431f6606d200cc0030c8606bc0508108802305dc0368010801715ec00140098b12000e00480270005002601080030012001c00580571682011c006801d009a008c0b08053063e007c76b806501c2182404285a70a3204fc00c401d802a000a00dc083010d006600187b702c20034003803300fe3b5c43b8436802b001c03c400b806a008c00180550032005401b811b008208447d086e301d60bbc14c801e8007008c02f8003067200e2001c0350036000c18f82430422002a00dc04300130024006801c802f001c0be81e100c6006c00b401d803a008a00dc01b0f3900760038ba08037030475a40119c7a367c2668e3a801f17f42fb856308ca1dba004c4b50055001e01084a70046002425380070071002e3a0801e8013129c0048477001a31cc017400981321edc25384a9001e013c00680bf012603bc048800b00ca038412b80090b7a016404b806e801f129c08d80228017002c30a81bf1a4208041a283368017129c254800f00ea002c04d80210c32007400d802d022a00a434a8067025613a412a83690122004402c8d7b0092390a016c09b001e01d4005801b1f52012429d80c9005a00740108115005204ac296877f04ba390c00880591af501262cf809a805b18cc172401d805a186400e8fdb04160a2a00ec4a5013601cc016800f0022323c02c8e0f1c72017405f80ef01c200240478d1880233b5c2de400f894a00b400784a301360074005828b009e012c2cf823d0622022400c400f9956026a005c00b021e008a005c00b0202008a005c4a9094a026c010802d022a31cc3db8179012602fc25180ef042207fc1118ed704ae09840058009009206c403f806502e601d408684811faa037405880810b82004403880591c1e38846d38e2f001e352a04dc021094e000c00f8515005a005463580188133129c0114087810e005a008cd7b002201bc2a08bef1ae500ae01584b30ea2008a015c4b3004602641be81dd0c9213d4238802a81330bfc04c8aeb0b99026617f80210052173204bce39011f01b4720408d8dfe2c6a036c41300d902161f7806c810313141d1401789ae005a03fc43b002d01ee3178016809317cc0244079814e02ba039c0a718e500ee22b872c8037008400d4037814e0482018c4271ba5009e1138023804e00dc03d802f08ee010401784db002e18bc03f8075001a01b403c8031004200d4294801f007600547d6874100721b8c36e86e50dbe086c10a849f0d6e199c37686690e02010c1f18fe5038a008c7538073027901fe25a802e80f73b5c0014079894600ba02fc021002900de01b801709b6009a01bc02f094600342a9805f08ee010402c85bd006e163c7324037805e00342518ed700ca21dc25a8037003e169c03687e702c61f6203bc0f300d900be03b802e8007000c5ea4039800600e201dc003007501de001820880eb000c484406580062f6202fc00307910176001813680b3000c7cc4057800620e202ac0031111014e0018aec809b000c5b240478006291a021c00316d101060018be0806b000c593403180062e62017c0031789009e00189a0803f000c5ef40198006285a00ac00314f5002e20083a88013128c2cf87570802025a001c01f000616b400c4003800611dc00f40038012000c108800b004e0084312876d0dbe01940a780d10482180426e8b451255000e00a86250eda1b7c00f85990b0636846558211004e000c010861d001a1edc76b80af054e054439c806d09be186409581eb1a4e03cc1a084ca803f009c001800b00420e1430e8019003e18bc26380a8803f18943b6802700421a3436f80271f5a35f200cc019001218943b68027006a264200cc0090946335400f400b801a009c00a803100160064056822b004200bc23c807700f100be005822b004e00540068031045a006412b8263012202b40108f3f0c3a11dc2c780410e4a010c33b4019896a009c005822d0422)) (q (ReplayFast.packedGroup 5 0x1400a8009001a00ec01e8fd500b6360c0098045002e024a009cdc11b8a12346ae4009800a00cc4798015172e00041a5800d003500160068bc9000200845c5887b010a03f2000c007003e39a400680011dae007c0008009045a005c00a801d0026123c0024013818e002600080170a76167c0004005806235ba000c00d004e008c000801d000a004c09c81cf0052122c042802d0012371c0158e3e805b00ec0298dc0805300a40038b8a80530074006802d004e008c0098029000e144c00281cf15722e5c18e808b0d9227cc26e8069042213044ba402d8046007400680050026073c09c8029004e00d4004804b0be600e455c8b8b0a26022c6bc8dc718ca3ee401740138026007c00388f2802700a400e800d004e00042458085003e2404466851301160c7445580130d92084443b8053007e01146e040138012004a014c00d004e008c000801d0042289c01480050042073c016800714b500b609c848b010a04746b98d5d0057010c2064027801a009a014c01f1179009e0138001003e240a013c0230002007456d8027000e2e4a013c08d0009008e01180070065008e011801f0059008e0148001003a0474245802700461364006808500aa35ca000c00d00020074001848f014a00aa018c0e9006100060058003003a000400f80451b8d00ae0018037001600ac31b8ca50f66001c03e804880ab1a4c231806a800300040f6403d8002047a001c03d0005014e000810c809f0d34001404d8002110a025cebf000501260f38002808f00047e64045800239e2021c0011a3d010630980028073184400140378c1e000a01ac63f000500ce0008b408063000418c402f800207aa016c00111cd00ae31680028053000454f402780022d7a011c00116a5006e00281cf09b2006c26e85c90272167c03e80030002167c2c280cb01263adc3df80f501e207ac4a485f51a4e01da002c0030976000c0008005000e2e1c47f8c550b122b2c734811d0231001601080011786008c5dc8b5314d200140ba8a02800b000c00284bb11fe001c01385a31bbe02cc22a8fd51826038c02d83dc804f000c5348023177200142bd8bbb007e08445f24023800a29a45e1887502c2008c1138a03002e14dc5df82110199008e0008b5310ea0bbc13a8a02800b00044c58b53003e00040f58001000e39e4011841909ba2e1c5dd8bc310ea025437286df0cd21c040a1813d022e001408e8a03159613940124023800239e4003853d004e008c6e04027800e0362011c08509ba2e1a00fc4bb0005007625980028033315400140178b0a000a009c003007a21dc71f40118c66024402280e3047900067ac8003096e) (q (ReplayFast.packedGroup 2 0x170a004c001000a093c005800704da1f5c048800d008e0022006c00b0006000401080b5036604b4094804d009e339c10f83fd00490026000804106ca0d9c33b8c9300a1001e006800500063b5c0718481017200040108007003e00440124005800e007c00680010032000400880050a5200846528024800b) (ReplayFast.packedGroup 0 0x1d003e001c00280030002093c00587d705ae00241ba8f4b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30514 : (runProg 6 (evenMask 217) (s30514,get4 s30514 0) p30514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h84 h92 h93 h102 h104 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u74 Z2166 74) 106) 108)
  have u110 := (R u108 (R u106 (R u74 Z2175 74) 106) 108)
  have u98 := (R u108 (R u106 (R u74 Z2177 74) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s30514 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4334,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5296,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z6036,Z1802,Z1802⟩,⟨Z3018,Z7620,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,(R Z5423 u93 93),Z1047,Z1047⟩,⟨(R u104 Z2081 104),Z6408,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3376⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R (R Z4893 u63 63) u127 127),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u84 Z1215 84),(R Z5557 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2458 46),(R (R Z6808 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3615⟩,⟨⟨(R u74 Z683 74),Z5036,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u126 Z1545 126),(R Z5792 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2704,(R Z7263 u52 52),Z2704,Z2704⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4396 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),Z5321,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6180,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7696 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4769,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,Z5447,Z1107,Z1107⟩,⟨(R Z2241 u105 105),(R Z6488 u52 52),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3441⟩,⟨⟨Z515,Z4937,Z515,Z515⟩,⟨(R u57 Z1244 57),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2542 121),Z6863,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩,⟨⟨(R u7 Z723 7),(R (R Z5056 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5821,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2816 126),(R (R Z7356 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4478,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),Z5346,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6252,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 Z3302 126),(R (R Z7753 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4800,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2288 108),Z6576,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3506⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4960,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R Z5624 u63 63) u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2632,(R (R (R Z6993 u28 28) u92 92) u98 98),Z2632,Z2632⟩,Z3783⟩,⟨⟨Z765,Z5216,Z765,Z765⟩,⟨Z1652,Z5850,Z1652,Z1652⟩,⟨(R Z2874 u117 117),(R (R Z7446 u28 28) u92 92),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4633 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1009 84),Z5397,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2019 71),Z6324,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3327,Z7820,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z366 71),(R Z4834 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,(R Z6712 u52 52),Z2401,Z2401⟩,Z3566⟩,⟨⟨Z621,Z4985,Z621,Z621⟩,⟨Z1385,(R Z5648 u117 117),Z1385,Z1385⟩,⟨Z2660,(R (R Z7205 u28 28) u92 92),Z2660,Z2660⟩,Z3832⟩,⟨⟨Z798,(R Z5243 u117 117),Z798,Z798⟩,⟨(R (R Z1706 u98 98) u105 105),(R (R Z5872 u63 63) u127 127),(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,⟨(R u104 Z2921 104),(R (R Z7528 u28 28) u92 92),(R u104 Z2921 104),(R u104 Z2921 104)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4347,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z6052,Z1814,Z1814⟩,⟨(R u57 Z3032 57),(R (R Z7646 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,(R (R Z4732 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5427 u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2105 u42 42),Z6424,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3384⟩,⟨⟨(R u74 Z480 74),(R (R Z4903 u63 63) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u84 Z1221 84),(R Z5563 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2489 104),Z6828,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3620⟩,⟨⟨Z692,Z5040,Z692,Z692⟩,⟨Z1554,Z5802,Z1554,Z1554⟩,⟨(R u84 Z2710 84),Z7280,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R Z5327 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,(R (R Z6196 u28 28) u92 92),Z1871,Z1871⟩,⟨(R u108 Z3105 108),(R (R Z7735 u28 28) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z317 7),Z4782,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R (R Z5453 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6508,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3447⟩,⟨⟨Z531,Z4945,Z531,Z531⟩,⟨(R u57 Z1251 57),Z5589,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2560,Z6910,Z2560,Z2560⟩,Z3716⟩,⟨⟨(R u71 Z739 71),Z5196,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5828 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2828,Z7367,Z2828,Z2828⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4510 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R (R Z5351 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1990 7),Z6268,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3306 126),(R (R (R Z7766 u28 28) u52 52) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z334,(R Z4809 u117 117),Z334,Z334⟩,⟨(R u7 Z1145 7),Z5491,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2302 46),Z6600,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3522⟩,⟨⟨(R u108 (R u74 Z576 74) 108),(R (R Z4965 u63 63) u127 127),(R u108 (R u74 Z576 74) 108),(R u108 (R u74 Z576 74) 108)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5631 u63 63) u127 127),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2642,(R (R (R Z6999 u28 28) u52 52) u92 92),Z2642,Z2642⟩,Z3801⟩,⟨⟨Z774,(R (R Z5221 u63 63) u127 127),Z774,Z774⟩,⟨Z1656,(R (R Z5856 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2878,(R (R Z7452 u28 28) u92 92),Z2878,Z2878⟩,Z4112⟩⟩,⟨⟨⟨Z159,(R (R Z4646 u63 63) u127 127),Z159,Z159⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5402 u63 63) u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6348,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,Z3337⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4842,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1184,(R Z5515 u93 93),Z1184,Z1184⟩,⟨(R Z2425 u63 63),Z6720,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3572⟩,⟨⟨Z632,Z4989,Z632,Z632⟩,⟨(R Z1390 u92 92),(R (R Z5652 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2664,Z7235,Z2664,Z2664⟩,Z3854⟩,⟨⟨Z806,(R Z5254 u117 117),Z806,Z806⟩,⟨(R (R Z1738 u38 38) u42 42),Z5972,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u57 Z2939 57),(R (R Z7568 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4362,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z5308 u117 117),Z864,Z864⟩,⟨Z1818,Z6068,Z1818,Z1818⟩,⟨(R u121 Z3047 121),Z7659,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4738,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1077,Z5431,Z1077,Z1077⟩,⟨(R Z2213 u44 44),Z6448,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3390⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4925,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u84 Z1225 84),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2507,(R (R Z6841 u28 28) u92 92),Z2507,Z2507⟩,Z3639⟩,⟨⟨(R u7 Z707 7),(R (R Z5046 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,Z5809,Z1559,Z1559⟩,⟨Z2735,Z7301,Z2735,Z2735⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R Z5334 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1894 u38 38),Z6212,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z3195 126),(R (R (R Z7741 u28 28) u92 92) u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4786,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1124,Z5476,Z1124,Z1124⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6532,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3472⟩,⟨⟨Z541,Z4950,Z541,Z541⟩,⟨(R u121 Z1271 121),Z5593,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2590,(R (R Z6936 u28 28) u92 92),Z2590,Z2590⟩,Z3754⟩,⟨⟨(R u71 Z746 71),Z5205,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2837,(R Z7421 u52 52),Z2837,Z2837⟩,Z4070⟩⟩,⟨⟨⟨Z88,Z4596,Z88,Z88⟩,⟨Z969,(R (R Z5362 u63 63) u127 127),Z969,Z969⟩,⟨(R u7 Z1996 7),Z6292,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,(R (R Z7774 u52 52) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4820 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5496,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2342 u105 105) u110 110),Z6644,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,Z3531⟩,⟨⟨(R u108 (R u74 Z585 74) 108),(R Z4973 u93 93),(R u108 (R u74 Z585 74) 108),(R u108 (R u74 Z585 74) 108)⟩,⟨Z1361,Z5636,Z1361,Z1361⟩,⟨Z2647,(R Z7020 u52 52),Z2647,Z2647⟩,Z3821⟩,⟨⟨Z779,(R (R Z5231 u93 93) u117 117),Z779,Z779⟩,⟨(R u1 Z1663 1),Z5860,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z7472 u52 52),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,Z4196⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4668,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5409,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z6364 u28 28) u92 92),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,Z3352⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4848 u63 63) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1198,(R Z5525 u93 93),Z1198,Z1198⟩,⟨Z2440,Z6757,Z2440,Z2440⟩,Z3593⟩,⟨⟨(R Z651 u93 93),Z5023,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1461,Z5691,Z1461,Z1461⟩,⟨Z2695,(R (R (R Z7249 u28 28) u92 92) u98 98),Z2695,Z2695⟩,Z3861⟩,⟨⟨Z810,(R Z5281 u117 117),Z810,Z810⟩,⟨Z1782,Z5988,Z1782,Z1782⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7588 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4374 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,(R Z5313 u93 93),Z883,Z883⟩,⟨(R u104 Z1851 104),(R Z6096 u52 52),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3060 121),(R (R Z7690 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4747 u117 117),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5438,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2223 108),(R Z6464 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3428⟩,⟨⟨Z497,(R Z4933 u117 117),Z497,Z497⟩,⟨Z1232,(R (R Z5577 u93 93) u117 117),Z1232,Z1232⟩,⟨(R u57 Z2518 57),(R (R Z6847 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R u7 Z716 7),(R Z5052 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u63 63),(R (R Z5816 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2809 126),Z7337,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R (R Z5339 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨(R u102 Z1899 102),Z6236,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z3203 126),(R (R (R Z7747 u28 28) u92 92) u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4794,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1128,(R (R Z5480 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6560 u28 28) u92 92),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3500⟩,⟨⟨Z546,Z4954,Z546,Z546⟩,⟨Z1288,Z5618,Z1288,Z1288⟩,⟨(R (R Z2611 u98 98) u122 122),(R (R Z6961 u28 28) u92 92),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3762⟩,⟨⟨Z754,Z5209,Z754,Z754⟩,⟨Z1640,(R (R Z5842 u63 63) u127 127),Z1640,Z1640⟩,⟨(R Z2851 u63 63),Z7438,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4620 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),Z5387,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6308,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3323,Z7784,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z362 71),Z4826,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5501,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6668 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3548⟩,⟨⟨Z609,Z4979,Z609,Z609⟩,⟨Z1378,Z5640,Z1378,Z1378⟩,⟨Z2655,Z7179,Z2655,Z2655⟩,Z3826⟩,⟨⟨Z787,Z5235,Z787,Z787⟩,⟨(R u1 Z1675 1),(R (R Z5868 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u104 Z2914 104),Z7495,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4228⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R (R Z5416 u63 63) u127 127),Z1038,Z1038⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6380,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,Z3359⟩,⟨⟨(R u65 Z427 65),Z4884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z5551 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2451 u127 127),Z6787,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3610⟩,⟨⟨(R u46 Z661 46),(R Z5032 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1539 126),(R (R Z5701 u63 63) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2700,(R (R (R Z7255 u28 28) u52 52) u92 92),Z2700,Z2700⟩,Z3866⟩,⟨⟨(R u1 Z823 1),Z5289,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z6008,Z1791,Z1791⟩,⟨(R u121 Z2958 121),(R (R Z7594 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4315 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4340,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5297 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z6040,Z1805,Z1805⟩,⟨(R u57 Z3020 57),(R (R Z7633 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5424 u93 93),Z1049,Z1049⟩,⟨(R u57 Z2095 57),(R (R Z6412 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3378⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z4897 u63 63) u127 127),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1217,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1217,Z1217⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6812,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,Z3616⟩,⟨⟨(R u74 Z684 74),Z5037,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R u126 Z1546 126),(R (R Z5795 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u84 Z2705 84),(R Z7266 u98 98),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4400 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z5322,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6184,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7699,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4772,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5449,Z1108,Z1108⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6492,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3443⟩,⟨⟨Z518,Z4939,Z518,Z518⟩,⟨(R u57 Z1245 57),(R Z5584 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2547 121),Z6871,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3666⟩,⟨⟨(R u7 Z725 7),Z5193,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5822 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7359 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4486,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z5347,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6256 u28 28) u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u126 Z3303 126),(R (R Z7756 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4806,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5488,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2293 108),Z6580,(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3517⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4961,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u74 Z1320 74),Z5625,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2634 u52 52),(R (R Z6994 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3784⟩,⟨⟨Z769,Z5217,Z769,Z769⟩,⟨(R Z1653 u92 92),(R (R Z5851 u63 63) u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7447 u28 28) u92 92),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4636 u117 117),Z141,Z141⟩,⟨(R u84 Z1012 84),Z5398,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2021 71),Z6328,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3328,Z7822,Z3328,Z3328⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4835,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1175 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2402,Z6716,Z2402,Z2402⟩,Z3568⟩,⟨⟨Z623,Z4986,Z623,Z623⟩,⟨Z1386,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1386,Z1386⟩,⟨Z2661,Z7209,Z2661,Z2661⟩,Z3833⟩,⟨⟨Z800,Z5244,Z800,Z800⟩,⟨Z1715,Z5956,Z1715,Z1715⟩,⟨(R u104 Z2923 104),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u104 Z2923 104),(R u104 Z2923 104)⟩,Z4261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4356 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z5302 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z6056,Z1815,Z1815⟩,⟨(R u57 Z3033 57),(R (R Z7649 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z259,Z4734,Z259,Z259⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5428 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,Z3385⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4921,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨Z1222,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1222,Z1222⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z6829 u28 28) u92 92),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3632⟩,⟨⟨(R u74 Z695 74),(R (R Z5041 u63 63) u127 127),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1555,(R (R Z5806 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u84 Z2711 84),Z7282,(R u84 Z2711 84),(R u84 Z2711 84)⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R Z5331 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1885,Z6200,Z1885,Z1885⟩,⟨(R u108 Z3114 108),(R (R Z7738 u28 28) u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4783 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z5473,Z1118,Z1118⟩,⟨(R u108 Z2273 108),Z6512,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3469⟩,⟨⟨Z535,Z4946,Z535,Z535⟩,⟨(R u57 Z1254 57),Z5590,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2570,Z6911,Z2570,Z2570⟩,Z3722⟩,⟨⟨(R u71 Z740 71),Z5199,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,(R (R Z5831 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2829,(R Z7381 u52 52),Z2829,Z2829⟩,Z4063⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4512 u63 63) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z948 84),Z5356,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1992 7),Z6272,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3315 u127 127),(R (R Z7767 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4810,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2304 46),(R Z6620 u98 98),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3524⟩,⟨⟨Z577,(R Z4967 u93 93),Z577,Z577⟩,⟨Z1341,Z5632,Z1341,Z1341⟩,⟨Z2643,(R (R Z7000 u28 28) u92 92),Z2643,Z2643⟩,Z3803⟩,⟨⟨Z775,(R Z5222 u93 93),Z775,Z775⟩,⟨(R Z1657 u92 92),(R Z5857 u117 117),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z7455,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,Z4116⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4648 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1019 84),Z5403,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6352,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,Z3339⟩,⟨⟨Z387,Z4844,Z387,Z387⟩,⟨Z1191,(R (R Z5517 u93 93) u117 117),Z1191,Z1191⟩,⟨(R Z2427 u63 63),(R (R Z6721 u28 28) u92 92),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3579⟩,⟨⟨(R Z646 u93 93),(R (R Z4990 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1391 u92 92),(R Z5676 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2665,Z7237,Z2665,Z2665⟩,Z3858⟩,⟨⟨Z807,(R (R Z5257 u63 63) u127 127),Z807,Z807⟩,⟨Z1765,Z5976,Z1765,Z1765⟩,⟨(R u57 Z2941 57),Z7572,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4366 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z871,(R (R (R Z5309 u63 63) u117 117) u127 127),Z871,Z871⟩,⟨Z1822,Z6076,Z1822,Z1822⟩,⟨(R u121 Z3048 121),Z7672,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z271 u38 38),Z4739,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1079,Z5434,Z1079,Z1079⟩,⟨(R Z2214 u44 44),Z6452,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3422⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z4928,(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R u84 Z1226 84),(R Z5574 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2509 57),(R (R Z6842 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3641⟩,⟨⟨(R u7 Z710 7),(R Z5047 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,(R (R Z5810 u63 63) u127 127),Z1574,Z1574⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7322 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4434,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R Z5335 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1895 u38 38),Z6224,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z3197 126),(R (R (R Z7742 u28 28) u92 92) u98 98),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4790,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1125,(R Z5477 u117 117),Z1125,Z1125⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6536 u28 28) u92 92),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3488⟩,⟨⟨Z543,(R (R Z4951 u63 63) u127 127),Z543,Z543⟩,⟨(R u121 Z1276 121),(R Z5594 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2607 u98 98) u122 122),Z6940,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3756⟩,⟨⟨(R u71 Z748 71),Z5206,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5836 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2838,Z7423,Z2838,Z2838⟩,Z4074⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4610,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5383,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),Z6296,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3320,Z7776,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z340 7),(R Z4821 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6648 u52 52),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,Z3545⟩,⟨⟨(R u108 (R u74 Z587 74) 108),(R Z4976 u93 93),(R u108 (R u74 Z587 74) 108),(R u108 (R u74 Z587 74) 108)⟩,⟨(R Z1363 u28 28),(R (R Z5637 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2648,Z7024,Z2648,Z2648⟩,Z3823⟩,⟨⟨Z780,(R Z5232 u93 93),Z780,Z780⟩,⟨(R u1 Z1666 1),(R (R Z5861 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2910 104),Z7476,(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4670 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1023,(R (R Z5411 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6368,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,Z3353⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4875 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1202,(R (R Z5528 u93 93) u117 117),Z1202,Z1202⟩,⟨(R Z2448 u127 127),Z6758,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3594⟩,⟨⟨Z652,(R Z5025 u117 117),Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5692 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u84 Z2696 84),(R (R Z7250 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3862⟩,⟨⟨Z811,(R (R Z5284 u63 63) u127 127),Z811,Z811⟩,⟨Z1787,(R (R Z5992 u28 28) u92 92),Z1787,Z1787⟩,⟨(R u121 Z2954 121),(R (R (R Z7589 u28 28) u92 92) u98 98),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4385 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z5314,Z884,Z884⟩,⟨(R u108 Z1852 108),Z6100,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z3069 u127 127),(R (R Z7691 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4749,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5439 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2224 108),Z6468,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3433⟩,⟨⟨Z500,Z4934,Z500,Z500⟩,⟨Z1235,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2524 57),Z6853,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3651⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,Z5817,Z1584,Z1584⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7347,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4465 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,Z5340,Z932,Z932⟩,⟨(R u102 Z1902 102),Z6240,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z3208 126),(R (R Z7748 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4796,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z5482,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3501⟩,⟨⟨Z551,Z4957,Z551,Z551⟩,⟨(R (R (R Z1309 u10 10) u28 28) u30 30),Z5619,(R (R (R Z1309 u10 10) u28 28) u30 30),(R (R (R Z1309 u10 10) u28 28) u30 30)⟩,⟨(R (R Z2612 u98 98) u122 122),Z6965,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3763⟩,⟨⟨Z758,Z5210,Z758,Z758⟩,⟨Z1641,(R (R Z5846 u63 63) u127 127),Z1641,Z1641⟩,⟨Z2858,Z7443,Z2858,Z2858⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4624,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1003 84),(R (R Z5389 u63 63) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6312 u28 28) u92 92),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3324,(R Z7796 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z363 71),Z4831,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6672,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3550⟩,⟨⟨Z615,Z4982,Z615,Z615⟩,⟨Z1379,Z5641,Z1379,Z1379⟩,⟨Z2657,Z7185,Z2657,Z2657⟩,Z3827⟩,⟨⟨Z788,Z5239,Z788,Z788⟩,⟨(R u65 Z1698 65),(R Z5869 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2916 104),(R (R Z7502 u28 28) u92 92),(R u104 Z2916 104),(R u104 Z2916 104)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4692 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,(R (R Z5417 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6392,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,Z3372⟩,⟨⟨(R u65 Z430 65),(R Z4885 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R Z5552 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2452 u127 127),(R Z6791 u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3611⟩,⟨⟨(R u46 Z667 46),Z5033,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1541 126),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u84 Z2701 84),(R (R Z7256 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3868⟩,⟨⟨(R u1 Z825 1),(R (R Z5291 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1792,Z6020,Z1792,Z1792⟩,⟨(R u121 Z2960 121),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4341,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5299 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z6044,Z1808,Z1808⟩,⟨(R u57 Z3021 57),Z7637,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4724,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5425 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2097 57),Z6416,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3380⟩,⟨⟨(R u74 Z478 74),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u84 Z1219 84),(R Z5559 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6818,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3617⟩,⟨⟨(R u74 Z689 74),(R Z5038 u117 117),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1547 u93 93),Z5796,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u84 Z2707 84),Z7272,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4412 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z5324,Z895,Z895⟩,⟨(R u104 Z1863 104),Z6188,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z7733 u28 28) u92 92) u98 98),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4778,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1110,(R Z5450 u117 117),Z1110,Z1110⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6496 u28 28) u92 92),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3445⟩,⟨⟨Z519,Z4940,Z519,Z519⟩,⟨(R u57 Z1248 57),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2548 121),Z6873,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨(R u71 Z733 71),(R Z5194 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5826,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2825,(R (R (R Z7360 u28 28) u52 52) u92 92),Z2825,Z2825⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z5349,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6260,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R u126 Z3304 126),(R (R (R Z7757 u28 28) u52 52) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4807,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5489,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z6592,Z2295,Z2295⟩,Z3519⟩,⟨⟨(R u74 Z573 74),(R Z4962 u117 117),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u74 Z1322 74),(R Z5628 u117 117),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2635 u52 52),(R (R Z6995 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3786⟩,⟨⟨Z770,(R Z5218 u117 117),Z770,Z770⟩,⟨(R Z1654 u92 92),(R (R Z5852 u63 63) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2876 u127 127),(R (R Z7450 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨Z152,Z4644,Z152,Z152⟩,⟨(R u84 Z1015 84),Z5400,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2022 71),Z6340,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,(R Z7832 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z368 71),Z4836,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,(R Z5509 u93 93),Z1177,Z1177⟩,⟨Z2403,Z6717,Z2403,Z2403⟩,Z3569⟩,⟨⟨Z625,(R Z4987 u117 117),Z625,Z625⟩,⟨(R Z1388 u92 92),Z5650,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2662,(R (R Z7217 u28 28) u92 92),Z2662,Z2662⟩,Z3835⟩,⟨⟨Z804,(R (R Z5246 u63 63) u127 127),Z804,Z804⟩,⟨Z1728,Z5964,Z1728,Z1728⟩,⟨(R u104 Z2924 104),(R Z7540 u98 98),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4359,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5303 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,Z6060,Z1816,Z1816⟩,⟨(R u57 Z3034 57),(R (R (R Z7650 u28 28) u52 52) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z268,Z4735,Z268,Z268⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5429 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2207,Z6440,Z2207,Z2207⟩,Z3386⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4922,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1223,(R Z5566 u93 93),Z1223,Z1223⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z6839 u28 28) u92 92),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3633⟩,⟨⟨(R Z702 u110 110),(R Z5043 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1556,(R Z5807 u117 117),Z1556,Z1556⟩,⟨(R u84 Z2712 84),Z7295,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R Z5332 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1888,(R Z6204 u98 98),Z1888,Z1888⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R (R Z7739 u28 28) u52 52) u92 92),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z4784,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,Z5474,Z1119,Z1119⟩,⟨(R u108 Z2274 108),Z6524,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3470⟩,⟨⟨Z538,Z4947,Z538,Z538⟩,⟨(R u121 Z1265 121),Z5591,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6920,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3742⟩,⟨⟨(R u71 Z742 71),Z5201,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R Z5832 u117 117),Z1614,Z1614⟩,⟨Z2831,(R (R Z7413 u28 28) u92 92),Z2831,Z2831⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4592,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5358,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1993 7),Z6284,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4812 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5494,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,(R Z6628 u98 98),Z2310,Z2310⟩,Z3528⟩,⟨⟨(R u108 Z581 108),(R Z4971 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1355,Z5633,Z1355,Z1355⟩,⟨Z2645,Z7003,Z2645,Z2645⟩,Z3805⟩,⟨⟨Z776,(R Z5226 u93 93),Z776,Z776⟩,⟨(R Z1658 u92 92),(R Z5858 u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7466 u52 52) u98 98),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,Z4654,Z163,Z163⟩,⟨(R (R u84 Z1020 84) u92 92),Z5406,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6356,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,Z3341⟩,⟨⟨(R u1 Z398 1),(R Z4845 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,(R Z5519 u93 93),Z1196,Z1196⟩,⟨Z2429,Z6725,Z2429,Z2429⟩,Z3589⟩,⟨⟨(R Z649 u93 93),Z5000,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1392 u92 92),(R (R Z5679 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2693,Z7242,Z2693,Z2693⟩,Z3859⟩,⟨⟨Z808,Z5279,Z808,Z808⟩,⟨Z1771,Z5980,Z1771,Z1771⟩,⟨(R u57 Z2946 57),(R (R Z7578 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4367 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,(R (R Z5311 u63 63) u127 127),Z873,Z873⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6080,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u121 Z3058 121),(R Z7687 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z287,Z4745,Z287,Z287⟩,⟨Z1082,Z5436,Z1082,Z1082⟩,⟨(R u108 Z2220 108),(R (R Z6456 u28 28) u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3425⟩,⟨⟨(R u74 Z487 74),Z4929,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u84 Z1227 84),(R Z5575 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2512 57),(R (R Z6845 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨(R u7 Z713 7),(R (R Z5050 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u63 63),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7326,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4457,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R Z5337 u93 93),Z908,Z908⟩,⟨Z1897,(R Z6228 u52 52),Z1897,Z1897⟩,⟨(R u126 Z3199 126),(R (R (R Z7745 u28 28) u92 92) u98 98),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4792,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1126,Z5478,Z1126,Z1126⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6544 u28 28) u92 92),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3495⟩,⟨⟨Z544,(R Z4952 u93 93),Z544,Z544⟩,⟨(R u121 Z1277 121),Z5595,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2608 u122 122),(R (R Z6949 u28 28) u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3757⟩,⟨⟨(R u71 Z749 71),(R (R Z5207 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1634,(R (R Z5837 u63 63) u127 127),Z1634,Z1634⟩,⟨Z2848,(R (R Z7424 u28 28) u92 92),Z2848,Z2848⟩,Z4088⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4614,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z5384,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6300,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3321,Z7779,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),(R Z4824 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5499 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2345 u110 110),Z6652,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3546⟩,⟨⟨(R u108 Z590 108),(R Z4977 u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1364 u28 28),Z5638,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2649,(R Z7025 u52 52),Z2649,Z2649⟩,Z3824⟩,⟨⟨Z782,(R Z5233 u93 93),Z782,Z782⟩,⟨(R u1 Z1672 1),(R (R Z5862 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2911,(R Z7488 u52 52),Z2911,Z2911⟩,Z4220⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4672 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1027,(R Z5413 u117 117),Z1027,Z1027⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6372 u98 98),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,Z3355⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4882 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1203 u20 20),(R Z5529 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2449,(R (R Z6769 u28 28) u92 92),Z2449,Z2449⟩,Z3608⟩,⟨⟨Z654,(R (R Z5028 u63 63) u127 127),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5697 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2697,(R (R Z7251 u28 28) u92 92),Z2697,Z2697⟩,Z3863⟩,⟨⟨(R u1 Z814 1),Z5285,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5996,Z1788,Z1788⟩,⟨(R u121 Z2955 121),(R (R Z7590 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4390 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),Z5318,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1853 108),Z6172,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3071,(R (R Z7694 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4750 u63 63) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1103,Z5440,Z1103,Z1103⟩,⟨(R u108 Z2225 108),Z6472,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3434⟩,⟨⟨Z503,Z4935,Z503,Z503⟩,⟨(R u57 Z1239 57),(R (R Z5581 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2535 121),(R Z6854 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨(R u7 Z720 7),Z5054,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,(R Z5819 u117 117),Z1585,Z1585⟩,⟨(R u126 Z2813 126),(R (R (R Z7354 u28 28) u92 92) u98 98),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4467 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z5343,Z935,Z935⟩,⟨(R Z1923 u117 117),Z6244,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7751 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4798 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5483,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2285 108),(R (R Z6568 u28 28) u92 92),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3503⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4958,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5621 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2613,(R (R Z6972 u28 28) u92 92),Z2613,Z2613⟩,Z3776⟩,⟨⟨Z759,Z5213,Z759,Z759⟩,⟨Z1642,(R Z5848 u117 117),Z1642,Z1642⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7444 u28 28) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4628,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1006 84),Z5390,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2016 71),Z6316,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3325,(R Z7797 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4832,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1171 71),(R Z5503 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6704 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3563⟩,⟨⟨Z618,Z4983,Z618,Z618⟩,⟨Z1381,(R (R Z5642 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2658,(R (R Z7192 u28 28) u92 92),Z2658,Z2658⟩,Z3829⟩,⟨⟨Z794,Z5240,Z794,Z794⟩,⟨(R u65 Z1701 65),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2917,(R (R Z7512 u28 28) u92 92),Z2917,Z2917⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4693 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5418 u93 93),Z1044,Z1044⟩,⟨(R u104 Z2075 104),Z6400,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3373⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4887,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1210,(R Z5553 u93 93),Z1210,Z1210⟩,⟨(R Z2453 u127 127),Z6794,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3613⟩,⟨⟨(R u74 Z679 74),Z5034,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u126 Z1542 126),(R (R Z5706 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u84 Z2702 84),Z7259,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3875⟩,⟨⟨(R u65 Z840 65),Z5292,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z6024 u52 52),Z1794,Z1794⟩,⟨(R u121 Z2962 121),(R (R Z7596 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4344,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z5300,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z6048,Z1813,Z1813⟩,⟨(R u57 Z3022 57),(R (R Z7645 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4730 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5426 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2099 57),(R Z6420 u98 98),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3382⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R (R Z4902 u63 63) u127 127),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u84 Z1220 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2487 108),(R (R Z6819 u28 28) u92 92),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3619⟩,⟨⟨(R u74 Z690 74),Z5039,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1553,(R (R Z5801 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u84 Z2708 84),(R Z7276 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4416 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R (R Z5326 u63 63) u127 127),Z897,Z897⟩,⟨(R u108 Z1864 108),Z6192,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u108 Z3103 108),(R (R Z7734 u28 28) u92 92),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4780 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5451,Z1114,Z1114⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6500,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3446⟩,⟨⟨Z522,Z4944,Z522,Z522⟩,⟨(R u57 Z1250 57),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2556 u117 117),(R (R Z6907 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3706⟩,⟨⟨(R u71 Z736 71),Z5195,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1604 u127 127),(R (R Z5827 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2826,(R (R Z7361 u28 28) u92 92),Z2826,Z2826⟩,Z4061⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4506,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z945 84),Z5350,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1977,(R Z6264 u98 98),Z1977,Z1977⟩,⟨(R u126 Z3305 126),(R (R Z7758 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4808,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z5490 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2299 46),(R Z6596 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3521⟩,⟨⟨(R u74 Z574 74),Z4963,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u74 Z1331 74),Z5629,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2637 u52 52),(R (R Z6998 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3789⟩,⟨⟨Z771,Z5219,Z771,Z771⟩,⟨(R Z1655 u92 92),Z5854,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z7451 u28 28) u52 52) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4110⟩⟩,⟨⟨⟨Z156,(R (R Z4645 u63 63) u127 127),Z156,Z156⟩,⟨(R (R u84 Z1017 84) u92 92),Z5401,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2023 71),(R Z6344 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z7841,Z3335,Z3335⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4837 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1182,(R Z5513 u93 93),Z1182,Z1182⟩,⟨Z2412,Z6719,Z2412,Z2412⟩,Z3570⟩,⟨⟨Z629,Z4988,Z629,Z629⟩,⟨(R Z1389 u92 92),(R (R Z5651 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2663,(R (R Z7228 u28 28) u92 92),Z2663,Z2663⟩,Z3840⟩,⟨⟨Z805,Z5249,Z805,Z805⟩,⟨(R (R Z1734 u38 38) u42 42),Z5968,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2926,(R Z7555 u52 52),Z2926,Z2926⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4360,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R (R Z5306 u63 63) u127 127),Z859,Z859⟩,⟨Z1817,(R (R Z6064 u28 28) u92 92),Z1817,Z1817⟩,⟨(R u121 Z3046 121),(R (R Z7651 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4736,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1076,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1076,Z1076⟩,⟨(R Z2210 u44 44),(R Z6444 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3388⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R Z4923 u93 93),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨Z1224,(R Z5570 u93 93),Z1224,Z1224⟩,⟨(R u104 Z2500 104),(R (R (R Z6840 u28 28) u92 92) u98 98),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3635⟩,⟨⟨Z705,Z5045,Z705,Z705⟩,⟨Z1558,Z5808,Z1558,Z1558⟩,⟨Z2713,(R (R Z7297 u28 28) u92 92),Z2713,Z2713⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z5333 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1893 u38 38),Z6208,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7740 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4785 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1123,Z5475,Z1123,Z1123⟩,⟨(R u108 Z2275 108),(R Z6528 u52 52),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3471⟩,⟨⟨Z540,Z4949,Z540,Z540⟩,⟨(R u121 Z1270 121),Z5592,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6926,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3753⟩,⟨⟨(R u71 Z745 71),Z5203,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5833 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2832,Z7417,Z2832,Z2832⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4594,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z952 84),Z5360,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1995 7),(R Z6288 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,(R Z7773 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),(R Z4819 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5495 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2336,Z6632,Z2336,Z2336⟩,Z3530⟩,⟨⟨(R u74 Z583 74),(R Z4972 u93 93),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1358,(R Z5634 u117 117),Z1358,Z1358⟩,⟨Z2646,Z7016,Z2646,Z2646⟩,Z3806⟩,⟨⟨Z777,(R Z5227 u93 93),Z777,Z777⟩,⟨Z1659,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z7468,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,Z4193⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4666,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5407 u63 63) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u104 Z2062 104),Z6360,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3351⟩,⟨⟨(R u1 Z405 1),Z4846,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1197,Z1197⟩,⟨Z2438,(R (R Z6754 u28 28) u92 92),Z2438,Z2438⟩,Z3591⟩,⟨⟨(R Z650 u93 93),(R (R Z5001 u63 63) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1393,(R (R Z5686 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2694,(R (R Z7248 u28 28) u92 92),Z2694,Z2694⟩,Z3860⟩,⟨⟨Z809,Z5280,Z809,Z809⟩,⟨Z1773,Z5984,Z1773,Z1773⟩,⟨(R u57 Z2947 57),Z7582,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4368 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R (R Z5312 u63 63) u127 127),Z882,Z882⟩,⟨(R u104 Z1850 104),Z6092,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z3059 121),(R (R (R Z7689 u28 28) u92 92) u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u102 Z288 102),Z4746,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1088,Z5437,Z1088,Z1088⟩,⟨(R u108 Z2222 108),Z6460,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3427⟩,⟨⟨Z493,Z4930,Z493,Z493⟩,⟨Z1228,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1228,Z1228⟩,⟨(R u57 Z2515 57),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3645⟩,⟨⟨(R u7 Z714 7),(R Z5051 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1578 u63 63),(R (R Z5815 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7333 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4024⟩⟩,⟨⟨⟨Z35,Z4460,Z35,Z35⟩,⟨Z915,(R Z5338 u93 93),Z915,Z915⟩,⟨(R u102 Z1898 102),Z6232,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 Z3201 126),(R (R (R (R Z7746 u28 28) u52 52) u92 92) u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4793,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1127,Z5479,Z1127,Z1127⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6548 u28 28) u92 92),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3498⟩,⟨⟨Z545,Z4953,Z545,Z545⟩,⟨(R Z1282 u93 93),(R (R Z5597 u63 63) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2610 u98 98) u122 122),Z6953,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3760⟩,⟨⟨(R u71 Z751 71),(R Z5208 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1635,Z5841,Z1635,Z1635⟩,⟨(R Z2850 u63 63),Z7433,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4618 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),Z5385,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6304,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3322,(R Z7780 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5500,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2346 u105 105) u110 110),Z6664,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3547⟩,⟨⟨Z599,(R (R (R Z4978 u63 63) u93 93) u127 127),Z599,Z599⟩,⟨(R Z1365 u28 28),(R Z5639 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2652,(R (R Z7178 u28 28) u92 92),Z2652,Z2652⟩,Z3825⟩,⟨⟨Z785,(R (R (R Z5234 u63 63) u93 93) u127 127),Z785,Z785⟩,⟨(R u1 Z1674 1),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u104 Z2912 104),(R (R Z7491 u28 28) u92 92),(R u104 Z2912 104),(R u104 Z2912 104)⟩,Z4224⟩⟩,⟨⟨⟨Z189,Z4688,Z189,Z189⟩,⟨Z1032,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1032,Z1032⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6376,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,Z3357⟩,⟨⟨(R u65 Z424 65),Z4883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2450 u127 127),(R (R Z6783 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3609⟩,⟨⟨(R u46 Z656 46),Z5030,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5698 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u84 Z2699 84),(R (R Z7254 u28 28) u92 92),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3864⟩,⟨⟨(R u1 Z817 1),(R Z5288 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,Z6004,Z1790,Z1790⟩,⟨(R u121 Z2957 121),(R (R Z7591 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4392 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z5320,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1854,Z6176,Z1854,Z1854⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z7695 u28 28) u52 52) u92 92),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z294,Z4768,Z294,Z294⟩,⟨Z1105,(R (R Z5442 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2233,Z6484,Z2233,Z2233⟩,Z3437⟩,⟨⟨Z514,(R (R Z4936 u63 63) u127 127),Z514,Z514⟩,⟨(R u57 Z1242 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2541 121),(R Z6857 u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R u7 Z722 7),(R (R Z5055 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u93 93),Z5820,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7355 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4468 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),Z5345,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6248,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u126 Z3301 126),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4799 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5485,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2287 108),(R Z6572 u98 98),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3505⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4959,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5622,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2626,(R (R Z6982 u28 28) u92 92),Z2626,Z2626⟩,Z3780⟩,⟨⟨Z764,Z5215,Z764,Z764⟩,⟨Z1646,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1646,Z1646⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R (R Z7445 u28 28) u92 92) u98 98),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4104⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),(R Z6320 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,(R (R Z7806 u52 52) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z365 71),Z4833,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6708,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3564⟩,⟨⟨Z620,Z4984,Z620,Z620⟩,⟨Z1384,(R (R Z5646 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2659,Z7196,Z2659,Z2659⟩,Z3830⟩,⟨⟨Z796,Z5242,Z796,Z796⟩,⟨(R u65 Z1704 65),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2920 104),(R (R Z7525 u28 28) u92 92),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4253⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4709 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5422 u93 93),Z1046,Z1046⟩,⟨(R u104 Z2076 104),Z6404,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3375⟩,⟨⟨(R u74 Z472 74),(R (R Z4888 u63 63) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u84 Z1213 84),(R (R Z5555 u93 93) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,Z3614⟩,⟨⟨Z680,(R (R Z5035 u63 63) u127 127),Z680,Z680⟩,⟨(R u126 Z1544 126),(R (R Z5707 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2703,Z7262,Z2703,Z2703⟩,Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5294 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z6028,Z1799,Z1799⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u122 122),Z7612,(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R u121 (R Z2964 u105 105) 121) u122 122)⟩,Z4322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30514 ok30514)
